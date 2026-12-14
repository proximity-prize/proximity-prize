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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439973510444,172068495261,4866418816,75675420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3072137727],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,282807119152,63306463313,0],
![3365178125654,0,0,0],
![38993232636952,0,0,0],
![0,1143348970598,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1151785920000,102844678922,22322405285,518083884]
  | some i => match i.val with
    | 1 => ![448875070560,127707484785,17814081573,401976795]
    | 3 => ![414177923490,117945593758,20022957936,437366520]
    | 4 => ![414177923490,127707484785,17814081573,437366520]
    | 5 => ![1000409411010,98074706414,17933654285,600726564]
    | 7 => ![1080879674700,100361252442,18627934985,552505059]
    | 9 => ![982779510570,97573266361,18639872073,611291394]
    | 10 => ![1081006476600,100364851066,18630121085,552428371]
    | 12 => ![948615112200,97573266361,18042786485,635436036]
    | 13 => ![1112524087000,101463003874,20130705485,537029946]
    | 15 => ![2222974732870,98729670959,17814081573,586910259]
    | 16 => ![3208703251000,153874599280,37909405915,361332198]
    | 17 => ![1885606161210,99041368858,17827551873,586340559]
    | 18 => ![1762117315374,105029025424,20994644850,491107687]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127706704782,17813003154,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 140003027, 140003027, 116909744, 63859711, 63859711, 63859711, 140003027, 63859711, 63859711, 63859711, 140003027, 63859711, 52230518, 95541006, 95541011, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 2774449, 2774449, 3355424, 6311592, 6311592, 6311592, 2774449, 6311592, 6311592, 6311592, 2774449, 6311592, 7757443, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,117944813755,20021879517,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153638069, 153638069, 128295707, 62812913, 62812913, 62812913, 153638069, 62812913, 62812913, 62812913, 153638069, 62812913, 51374348, 95541006, 97995318, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2510530, 2510530, 3036614, 6419064, 6419064, 6419064, 2510530, 6419064, 6419064, 6419064, 2510530, 6419064, 7892350, 4149688, 4045932, 2943647, 2394806]⟩,
⟨67524,127706704782,17813003154,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140003027, 140003027, 116909744, 62812913, 62812913, 62812913, 140003027, 62812913, 62812913, 62812913, 140003027, 62812913, 51374348, 95541006, 95541011, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2774449, 2774449, 3355424, 6419064, 6419064, 6419064, 2774449, 6419064, 6419064, 6419064, 2774449, 6419064, 7892350, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,98073926411,17932632331,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140741131, 140741131, 117526099, 73625259, 73625259, 73625259, 140741131, 73625259, 73625259, 73625259, 140741131, 69938771, 60217708, 95673865, 95673869, 133365465, 160719764],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 2758240, 2758240, 3338166, 5446967, 5446967, 5446967, 2758240, 5446967, 5446967, 5446967, 2758240, 5740443, 6704978, 4144072, 4144071, 2920217, 2392594]⟩,
⟨53724,100360472439,18626908853,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145026814, 145026814, 121104865, 76053011, 76053011, 76053011, 145026814, 76053011, 76053011, 76053011, 145026814, 72068466, 62203353, 96445288, 96445292, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2664122, 2664122, 3237960, 5267168, 5267168, 5267168, 2664122, 5267168, 5267168, 5267168, 2664122, 5570901, 6481646, 4111460, 4111460, 2914956, 2379921]⟩,
⟨51492,97572486358,18638853089,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145100501, 145100501, 121166397, 73093374, 73093374, 73093374, 145100501, 73093374, 73093374, 73093374, 145100501, 72105083, 59782682, 95541006, 96458556, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2662503, 2662503, 3236237, 5489309, 5489309, 5489309, 2662503, 5489309, 5489309, 5489309, 2662503, 5567986, 6755135, 4149688, 4110899, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097667,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145040310, 145040310, 121116135, 76056838, 76056838, 76056838, 145040310, 76056838, 76056838, 76056838, 145040310, 72075173, 62206483, 96447717, 96447721, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2663825, 2663825, 3237644, 5266903, 5266903, 5266903, 2663825, 5266903, 5266903, 5266903, 2663825, 5570367, 6481325, 4111357, 4111357, 2914947, 2379917]⟩,
⟨51440,97572486358,18041760153,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141414787, 141414787, 118088636, 72062649, 72062649, 72062649, 141414787, 72062649, 72062649, 72062649, 141414787, 70273532, 58939657, 95541006, 95795127, 133211274, 160841022],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2743445, 2743445, 3322415, 5571364, 5571364, 5571364, 2743445, 5571364, 5571364, 5571364, 2743445, 5713793, 6852331, 4149688, 4138945, 2923603, 2390574]⟩,
⟨59598,101462223871,20129643497,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154303175, 154303175, 128851104, 77007709, 77007709, 77007709, 154303175, 77007709, 77007709, 77007709, 154303175, 76678191, 62984196, 98115033, 98115037, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2499454, 2499454, 3021063, 5201125, 5201125, 5201125, 2499454, 5201125, 5201125, 5201125, 2499454, 5223920, 6401479, 4040871, 4040871, 2912887, 2378848]⟩,
⟨49350,98728890956,17813071549,0,0,0,0,[108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 140003027, 140003027, 116909744, 74362185, 74362185, 74362185, 140003027, 74362185, 74362185, 74362185, 140003027, 69571983, 90385140, 95541006, 95541011, 137005027, 160586905],[3622897, 3622897, 3622897, 3622897, 3622897, 3622897, 3622897, 3622897, 2774449, 2774449, 3355424, 5388301, 5388301, 5388301, 2774449, 5388301, 5388301, 5388301, 2774449, 5772849, 4403170, 4149688, 4149688, 2840288, 2394806]⟩,
⟨29424,153873819277,37908481685,0,0,0,0,[202924353, 234008619, 234008619, 202924353, 234008619, 170456466, 234008619, 202924353, 202924353, 250671240, 170456466, 140248496, 140248496, 140248496, 170456466, 140248496, 140248496, 140248496, 170456466, 131214083, 114708499, 117869144, 117869149, 139939529, 165814359],[1838276, 1582285, 1582285, 1838276, 1582285, 2230441, 1582285, 1838276, 1838276, 1445062, 2230441, 2769058, 2769058, 2769058, 2230441, 2769058, 2769058, 2769058, 2230441, 2967463, 3420207, 3328561, 3328561, 2775844, 2307749]⟩,
⟨50208,99040588855,17826534527,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140086178, 140086178, 116979180, 74406351, 74406351, 74406351, 140086178, 74406351, 74406351, 74406351, 140086178, 69613304, 82060393, 95555973, 95555978, 136000685, 160601872],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 2772623, 2772623, 3353480, 5384785, 5384785, 5384785, 2772623, 5384785, 5384785, 5384785, 2772623, 5769098, 4867661, 4149055, 4149055, 2862345, 2394557]⟩,
⟨47855,105028245421,20993637045,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 159636136, 159636136, 133304402, 84790263, 84790263, 84790263, 159636136, 84790263, 84790263, 84790263, 159636136, 79328313, 79013245, 99074965, 99074970, 135633060, 162868155],[3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 2410640, 2410640, 2921558, 4705294, 4705294, 4705294, 2410640, 4705294, 4705294, 4705294, 2410640, 5040592, 5062387, 4000290, 4000290, 2870418, 2356815]⟩,
⟨60285,102843898919,22321316900,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 167832187, 167832187, 140148527, 78192221, 78192221, 78192221, 167832187, 78192221, 78192221, 78192221, 167832187, 78192221, 63953002, 100550255, 100550259, 133816111, 161625118],[3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 2274145, 2274145, 2771254, 5119184, 5119184, 5119184, 2274145, 5119184, 5119184, 5119184, 2274145, 5119184, 6302014, 3937923, 3937922, 2910320, 2377516]⟩]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg mn ≤ 101114312397165803 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 ![5000000000000,1490000000000,0,0] 101114312397165803 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_20_0 101114312397165803 ≤ 103506456021585633 := by decide +kernel
end pk2_21_20_20_0_v

namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,149453619561,3051765450,126675548],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1251872962],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10629178280,62793520,0],
![0,0,0,0],
![0,282842201259,63834064007,1804881618],
![3217770339512,0,0,0],
![38993232636952,0,0,0],
![0,1140417865148,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394262462168,113736386323,19038340725,551293278]
  | some i => match i.val with
    | 1 => ![448875075582,122297004143,19038340725,401976920]
    | 3 => ![414177910286,122297028611,19038340725,437366520]
    | 4 => ![414177910286,122297028611,19038340725,437366520]
    | 5 => ![1414063684848,110035353972,19690885725,543871206]
    | 7 => ![1541862389670,112729650366,20639717025,495969912]
    | 9 => ![1387899990858,109523881674,22462049002,554215068]
    | 10 => ![1541110221408,112713796908,20629647012,496251954]
    | 12 => ![1327238383878,109523913207,22005231396,582450696]
    | 13 => ![1561969560588,113153564028,20908874625,488433541]
    | 15 => ![1799859404202,110826391607,19546546037,529809378]
    | 16 => ![2697025273878,128243938380,33811335825,424763298]
    | 17 => ![1477100555448,111364305984,19772800125,520244178]
    | 18 => ![1425809449818,110975566922,20496930346,539468694]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122296224140,19037262306,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 136358602, 136358602, 113866461, 68306938, 68306938, 68306938, 136358602, 68306938, 68306938, 68306938, 136746216, 67953576, 55867881, 95541006, 95541011, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2854484, 2854484, 3449486, 5887680, 5887680, 5887680, 2854484, 5887680, 5887680, 5887680, 2845972, 5919755, 7239993, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,122296248608,19037262306,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 136358602, 136358602, 113866461, 67260140, 67260140, 67260140, 136358602, 67260140, 67260140, 67260140, 136746216, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2854484, 2854484, 3449486, 5982700, 5982700, 5982700, 2854484, 5982700, 5982700, 5982700, 2845972, 5982700, 7354812, 4149688, 4149688, 2943647, 2394806]⟩,
⟨67524,122296248608,19037262306,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 136358602, 136358602, 113866461, 67260140, 67260140, 67260140, 136358602, 67260140, 67260140, 67260140, 136746216, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2854484, 2854484, 3449486, 5982700, 5982700, 5982700, 2854484, 5982700, 5982700, 5982700, 2845972, 5982700, 7354812, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,110034573969,19689863771,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 140386658, 140386658, 117230095, 74565958, 74565958, 74565958, 140386658, 74565958, 74565958, 74565958, 140774272, 69955248, 67195071, 96111999, 96266061, 133768421, 161311955],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2766024, 2766024, 3346454, 5372079, 5372079, 5372079, 2766024, 5372079, 5372079, 5372079, 2757512, 5739131, 5988606, 4125549, 4119037, 2911367, 2382731]⟩,
⟨53724,112728870363,20638690893,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 146243642, 146243642, 122120980, 77676882, 77676882, 77676882, 146243642, 77676882, 77676882, 77676882, 146631257, 72865774, 70348574, 97320313, 97320318, 134148876, 161852774],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2637399, 2637399, 3209508, 5154833, 5154833, 5154833, 2637399, 5154833, 5154833, 5154833, 2628887, 5507428, 5707819, 4074468, 4074468, 2903012, 2373725]⟩,
⟨51492,109523101671,22461030018,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 157492606, 157492606, 131514444, 81366794, 81366794, 81366794, 157492606, 81366794, 81366794, 81366794, 157880220, 78455750, 66549468, 95541006, 99345131, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2446338, 2446338, 2960867, 4908914, 4908914, 4908914, 2446338, 4908914, 4908914, 4908914, 2439883, 5100953, 6047209, 4149688, 3988869, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623594,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 146181482, 146181482, 122069073, 77643865, 77643865, 77643865, 146181482, 77643865, 77643865, 77643865, 146569097, 72834885, 70330012, 97309124, 97309129, 134146637, 161851242],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2638764, 2638764, 3210962, 5157117, 5157117, 5157117, 2638764, 5157117, 5157117, 5157117, 2630252, 5509887, 5709297, 4074941, 4074941, 2903061, 2373750]⟩,
⟨51440,109523133204,22004205064,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 154672744, 154672744, 129159714, 79536659, 79536659, 79536659, 154672744, 79536659, 79536659, 79536659, 155060358, 77054469, 65052611, 95541006, 98837556, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2493299, 2493299, 3012579, 5026179, 5026179, 5026179, 2493299, 5026179, 5026179, 5026179, 2486844, 5197890, 6189120, 4149688, 4010327, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812637,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 147905108, 146945235, 123508389, 78559365, 78559365, 78559365, 147905108, 78559365, 78559365, 78559365, 148292723, 73691411, 70844726, 97619377, 97619382, 134208735, 161893725],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2606006, 2621991, 3170661, 5093786, 5093786, 5093786, 2606006, 5093786, 5093786, 5093786, 2599551, 5441700, 5668321, 4061825, 4061825, 2901698, 2373043]⟩,
⟨49350,110825611604,19545536013,0,0,0,0,[119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 119945608, 139495673, 139495673, 116486078, 74092714, 74092714, 74092714, 139495673, 74092714, 74092714, 74092714, 139883288, 69512489, 76714784, 96105679, 96105683, 134916930, 161151578],[3270419, 3270419, 3270419, 3270419, 3270419, 3270419, 3270419, 3270419, 2785591, 2785591, 3367287, 5409753, 5409753, 5409753, 2785591, 5409753, 5409753, 5409753, 2777079, 5778249, 5221388, 4125817, 4125816, 2886145, 2385402]⟩,
⟨29424,128243158377,33810411595,0,0,0,0,[170456466, 170456466, 146945235, 146945235, 170456466, 170456466, 170456466, 170456466, 227549930, 202924353, 190015921, 120862516, 120862516, 120862516, 227549930, 120862516, 120862516, 120862516, 170456466, 113269512, 98852810, 111955445, 111955450, 137587781, 164205448],[2230441, 2230441, 2621991, 2621991, 2230441, 2230441, 2230441, 2230441, 1635475, 1838276, 1994191, 3244746, 3244746, 3244746, 1635475, 3244746, 3244746, 3244746, 2230441, 3470243, 4009682, 3515935, 3515935, 2827490, 2334544]⟩,
⟨50208,111363525981,19771782779,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 140892302, 140892302, 117652335, 74834530, 74834530, 74834530, 140892302, 74834530, 74834530, 74834530, 141279917, 70206519, 68750541, 96357072, 96357077, 133956081, 161402971],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2754920, 2754920, 3334632, 5351459, 5351459, 5351459, 2754920, 5351459, 5351459, 5351459, 2746407, 5719128, 5847413, 4115189, 4115189, 2907246, 2381216]⟩,
⟨47855,110974786919,20495922541,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 145362243, 145362243, 121384966, 77208729, 77208729, 77208729, 145362243, 77208729, 77208729, 77208729, 145749857, 72427778, 67484905, 97161661, 97161666, 133803388, 161616413],[3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 2656755, 2656755, 3230117, 5187219, 5187219, 5187219, 2656755, 5187219, 5187219, 5187219, 2648243, 5542297, 5962297, 4081175, 4081175, 2910599, 2377661]⟩,
⟨47901,113735606320,19037317356,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 136358602, 136358602, 113866461, 72426467, 72426467, 72426467, 136358602, 72426467, 72426467, 72426467, 136746216, 67953576, 66706466, 95541006, 95541011, 133709473, 160586905],[3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 2854484, 2854484, 3449486, 5542401, 5542401, 5542401, 2854484, 5542401, 5542401, 5542401, 2845972, 5919755, 6032958, 4149688, 4149688, 2912662, 2394806]⟩]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg mn ≤ 102635055715995463 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 ![5000000000000,1490000000000,0,0] 102635055715995463 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_17_0 102635055715995463 ≤ 104913961573528983 := by decide +kernel
end pk2_21_21_17_0_v

namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439973510444,172312585179,5511197933,57621431],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3066321330],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,283320947008,63368390089,0],
![3365178125654,0,0,0],
![38993232636952,0,0,0],
![0,1142513461152,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983632215000,98840076803,17107375680,610780645]
  | some i => match i.val with
    | 1 => ![448875070560,130830694888,17107375680,401976795]
    | 3 => ![414177923490,120836810539,19368746359,437366520]
    | 4 => ![414177923490,130830694888,17107375680,437366520]
    | 5 => ![1000409411010,98074706426,17241107192,605126845]
    | 7 => ![1080879674700,100361252442,18627934680,552504510]
    | 9 => ![982779510570,97573290035,18639872280,611291394]
    | 10 => ![1081006476600,100364851066,18630121292,552428526]
    | 12 => ![948615112200,96815348587,18042786239,635436036]
    | 13 => ![1112524087000,105992921269,19173296043,537219314]
    | 15 => ![1399542375750,97921877281,17268988292,603948745]
    | 16 => ![2132193661290,122217286798,27613957292,375084978]
    | 17 => ![1096371172080,99041368858,17827552080,580335445]
    | 18 => ![1075570995094,100053974866,18441601892,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130829914885,17106297261,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139620763, 139620763, 116590534, 63859711, 63859711, 63859711, 139620763, 63859711, 63859711, 63859711, 139620763, 63859711, 52230518, 95541006, 95541011, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 2782844, 2782844, 3364362, 6311592, 6311592, 6311592, 2782844, 6311592, 6311592, 6311592, 2782844, 6311592, 7757443, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,120836030536,19367667940,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153579844, 153579844, 128247086, 62812913, 62812913, 62812913, 153579844, 62812913, 62812913, 62812913, 153579844, 62812913, 51374348, 95541006, 98053645, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2511500, 2511500, 3037976, 6419064, 6419064, 6419064, 2511500, 6419064, 6419064, 6419064, 2511500, 6419064, 7892350, 4149688, 4043467, 2943647, 2394806]⟩,
⟨67524,130829914885,17106297261,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139620763, 139620763, 116590534, 62812913, 62812913, 62812913, 139620763, 62812913, 62812913, 62812913, 139620763, 62812913, 51374348, 95541006, 95541011, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2782844, 2782844, 3364362, 6419064, 6419064, 6419064, 2782844, 6419064, 6419064, 6419064, 2782844, 6419064, 7892350, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,98073926423,17240085238,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140446268, 140446268, 117279873, 73625259, 73625259, 73625259, 140446268, 73625259, 73625259, 73625259, 140446268, 69792244, 60217708, 95689597, 95689601, 133365465, 160735496],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 2764715, 2764715, 3345061, 5446967, 5446967, 5446967, 2764715, 5446967, 5446967, 5446967, 2764715, 5752855, 6704978, 4143406, 4143406, 2920217, 2392332]⟩,
⟨53724,100360472439,18626908548,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 149006932, 149006932, 124428469, 76053011, 76053011, 76053011, 149006932, 76053011, 76053011, 76053011, 149006932, 74046316, 62203353, 97230516, 97230521, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2587656, 2587656, 3144898, 5267168, 5267168, 5267168, 2587656, 5267168, 5267168, 5267168, 2587656, 5413447, 6481646, 4078264, 4078264, 2914956, 2379921]⟩,
⟨51492,97572510032,18638853296,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 149080619, 149080619, 124490001, 73093374, 73093374, 73093374, 149080619, 73093374, 73093374, 73093374, 149080619, 73093374, 59782682, 96387144, 97243785, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2586429, 2586429, 3143175, 5489309, 5489309, 5489309, 2586429, 5489309, 5489309, 5489309, 2586429, 5489309, 6755135, 4113918, 4077703, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097874,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 149020428, 149020428, 124439739, 76056838, 76056838, 76056838, 149020428, 76056838, 76056838, 76056838, 149020428, 74053023, 62206483, 97232946, 97232950, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2587432, 2587432, 3144583, 5266903, 5266903, 5266903, 2587432, 5266903, 5266903, 5266903, 2587432, 5412913, 6481325, 4078162, 4078161, 2914947, 2379917]⟩,
⟨51440,96814568584,18041759907,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 145394905, 145394905, 121412240, 72062649, 72062649, 72062649, 145394905, 72062649, 72062649, 72062649, 145394905, 72062649, 58939657, 95541006, 96580356, 133211274, 161211328],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2656038, 2656038, 3229353, 5571364, 5571364, 5571364, 2656038, 5571364, 5571364, 5571364, 2656038, 5571364, 6852331, 4149688, 4105750, 2923603, 2384407]⟩,
⟨59598,105992141266,19172234055,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 152373360, 152373360, 127239610, 77007709, 77007709, 77007709, 152373360, 77007709, 77007709, 77007709, 152373360, 75719204, 62984196, 97836473, 97836478, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2531593, 2531593, 3066185, 5201125, 5201125, 5201125, 2531593, 5201125, 5201125, 5201125, 2531593, 5290260, 6401479, 4052647, 4052647, 2912887, 2378848]⟩,
⟨49350,97921097278,17267978268,0,0,0,0,[105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 105854607, 140618373, 140618373, 117423589, 74689025, 74689025, 74689025, 140618373, 74689025, 74689025, 74689025, 140618373, 69877768, 70066517, 95720576, 95720580, 134553679, 160766475],[3728071, 3728071, 3728071, 3728071, 3728071, 3728071, 3728071, 3728071, 2760935, 2760935, 3341037, 5362282, 5362282, 5362282, 2760935, 5362282, 5362282, 5362282, 2760935, 5745299, 5730273, 4142097, 4142097, 2894122, 2391816]⟩,
⟨29424,122216506795,27613033062,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 107770683, 107770683, 107770683, 170456466, 107770683, 107770683, 107770683, 204476206, 101610802, 88145068, 107214986, 107214990, 136734773, 163621875],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 1838276, 2230441, 3661446, 3661446, 3661446, 2230441, 3661446, 3661446, 3661446, 1825496, 3893088, 4516317, 3680768, 3680768, 2846223, 2344263]⟩,
⟨50208,99040588855,17826534734,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 144066296, 144066296, 120302783, 76520381, 76520381, 76520381, 144066296, 76520381, 76520381, 76520381, 144066296, 71591154, 62585612, 96341202, 96341207, 133651142, 161387101],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 2685216, 2685216, 3260418, 5234837, 5234837, 5234837, 2685216, 5234837, 5234837, 5234837, 2685216, 5608899, 6442401, 4115860, 4115860, 2913943, 2381480]⟩,
⟨47855,100053194863,18440594087,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 147856728, 147856728, 123467989, 75892852, 75892852, 75892852, 147856728, 75892852, 75892852, 75892852, 147856728, 73474743, 62072360, 97023480, 97023484, 133589220, 161469894],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 2606812, 2606812, 3171792, 5278247, 5278247, 5278247, 2606812, 5278247, 5278247, 5278247, 2606812, 5458949, 6495095, 4087017, 4087017, 2915303, 2380101]⟩,
⟨47901,98839296800,17106352311,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 139620763, 139620763, 116590534, 73119100, 73119100, 73119100, 139620763, 73119100, 73119100, 73119100, 139620763, 69382024, 59803723, 95541006, 95541011, 133315519, 160586905],[3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 2782844, 2782844, 3364362, 5487261, 5487261, 5487261, 2782844, 5487261, 5487261, 5487261, 2782844, 5790092, 6752709, 4149688, 4149688, 2921313, 2394806]⟩]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg mn ≤ 97280280568513267 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 ![5000000000000,1490000000000,0,0] 97280280568513267 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_21_0 97280280568513267 ≤ 99559186426046787 := by decide +kernel
end pk2_21_21_21_0_v

namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439973510444,172030604705,4874671818,75444334],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2921966200],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330347394411,66998007951,0],
![4695440404596,0,0,0],
![39362061586350,0,0,0],
![0,1070895451947,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010318,558899784]
  | some i => match i.val with
    | 1 => ![448875070560,127875651539,17776029190,401976795]
    | 3 => ![414177923490,118101269017,19987732408,437366520]
    | 4 => ![414177923490,127875651539,17776029190,437366520]
    | 5 => ![1000409411010,98074676937,17933654271,600726564]
    | 7 => ![1080879674700,100361252442,18627934971,552504510]
    | 9 => ![982779510570,97573301350,18639871942,611291394]
    | 10 => ![1081006476600,100364851066,18630121114,552428403]
    | 12 => ![948615112200,97573301350,18042786471,635436036]
    | 13 => ![1112524087000,101463003874,20130705471,537029946]
    | 15 => ![1619859698370,98938106882,17776029253,582513772]
    | 16 => ![2421644107742,131247898192,30658860652,361332198]
    | 17 => ![1333279425510,99041368858,17827551774,580335772]
    | 18 => ![1296001477350,100053974866,18441601671,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127874871536,17774950771,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139819083, 139819083, 116756141, 63859711, 63859711, 63859711, 139819083, 63859711, 63859711, 63859711, 139819083, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 2778489, 2778489, 3359725, 6311592, 6311592, 6311592, 2778489, 6311592, 6311592, 6311592, 2778489, 6311592, 7757443, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,118100489014,19986653989,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153471572, 129133695, 128156673, 62812913, 62812913, 62812913, 153471572, 62812913, 62812913, 62812913, 153471572, 62812913, 51374348, 99609600, 102067048, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2513303, 3013150, 3040507, 6419064, 6419064, 6419064, 2513303, 6419064, 6419064, 6419064, 2513303, 6419064, 7892350, 3977689, 3873800, 2832564, 2311258]⟩,
⟨67524,127874871536,17774950771,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139819083, 139819083, 116756141, 62812913, 62812913, 62812913, 139819083, 62812913, 62812913, 62812913, 139819083, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2778489, 2778489, 3359725, 6419064, 6419064, 6419064, 2778489, 6419064, 6419064, 6419064, 2778489, 6419064, 7892350, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,98073896934,17932632317,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140792075, 140792075, 117568640, 73625259, 73625259, 73625259, 140792075, 73625259, 73625259, 73625259, 140792075, 69964087, 60217708, 99784739, 99784739, 138423639, 165778799],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 2757121, 2757121, 3336975, 5446967, 5446967, 5446967, 2757121, 5446967, 5446967, 5446967, 2757121, 5738428, 6704978, 3970285, 3970285, 2809134, 2308342]⟩,
⟨53724,100360472439,18626908839,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145077759, 145077759, 121147407, 76053011, 76053011, 76053011, 145077759, 76053011, 76053011, 76053011, 145077759, 72093782, 62203353, 100556162, 100556162, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2663003, 2663003, 3236769, 5267168, 5267168, 5267168, 2663003, 5267168, 5267168, 5267168, 2663003, 5568885, 6481646, 3937673, 3937673, 2803873, 2296373]⟩,
⟨51492,97572521347,18638852958,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145151445, 145151445, 121208939, 73093374, 73093374, 73093374, 145151445, 73093374, 73093374, 73093374, 145151445, 72130399, 59782682, 99609600, 99609600, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2661385, 2661385, 3235046, 5489309, 5489309, 5489309, 2661385, 5489309, 5489309, 5489309, 2661385, 5565970, 6755135, 3977689, 3977689, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097696,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145091255, 145091255, 121158677, 76056838, 76056838, 76056838, 145091255, 76056838, 76056838, 76056838, 145091255, 72100489, 62206483, 100558591, 100558591, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2662707, 2662707, 3236453, 5266903, 5266903, 5266903, 2662707, 5266903, 5266903, 5266903, 2662707, 5568352, 6481325, 3937570, 3937570, 2803865, 2296369]⟩,
⟨51440,97572521347,18041760139,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141465731, 141465731, 118131177, 72062649, 72062649, 72062649, 141465731, 72062649, 72062649, 72062649, 141465731, 70298848, 58939657, 99609600, 99609600, 138269448, 165900057],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2742327, 2742327, 3321224, 5571364, 5571364, 5571364, 2742327, 5571364, 5571364, 5571364, 2742327, 5711778, 6852331, 3977689, 3977689, 2812520, 2306322]⟩,
⟨59598,101462223871,20129643483,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154354119, 154354119, 128893646, 77007709, 77007709, 77007709, 154354119, 77007709, 77007709, 77007709, 154354119, 76703507, 62984196, 102225907, 102225907, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2498606, 2498606, 3019872, 5201125, 5201125, 5201125, 2498606, 5201125, 5201125, 5201125, 2498606, 5222168, 6401479, 3867085, 3867085, 2801804, 2295300]⟩,
⟨49350,98937326879,17775019229,0,0,0,0,[109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 109659886, 139819083, 139819083, 116756141, 74264484, 74264484, 74264484, 139819083, 74264484, 74264484, 74264484, 139819083, 69480575, 75502962, 99609600, 99609600, 140267735, 165603660],[3595755, 3595755, 3595755, 3595755, 3595755, 3595755, 3595755, 3595755, 2778489, 2778489, 3359725, 5396079, 5396079, 5396079, 2778489, 5396079, 5396079, 5396079, 2778489, 5781146, 5305219, 3977689, 3977689, 2768636, 2311258]⟩,
⟨29424,131247118189,30657936422,0,0,0,0,[170456466, 189252167, 189252167, 189252167, 170456466, 189252167, 189252167, 189252167, 202924353, 202924353, 170456466, 116503275, 116503275, 116503275, 170456466, 116503275, 116503275, 116503275, 219342734, 108998463, 95287410, 113923857, 113923857, 142654637, 169228142],[2230441, 2003416, 2003416, 2003416, 2230441, 2003416, 2003416, 2003416, 1838276, 1838276, 2230441, 3366806, 3366806, 3366806, 2230441, 3366806, 3366806, 3366806, 1703064, 3618754, 4160409, 3447490, 3447490, 2716217, 2250897]⟩,
⟨50208,99040588855,17826534428,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140137123, 140137123, 117021721, 74433410, 74433410, 74433410, 140137123, 74433410, 74433410, 74433410, 140137123, 69638620, 68431447, 99666847, 99666847, 139414589, 165660907],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 2771504, 2771504, 3352289, 5382631, 5382631, 5382631, 2771504, 5382631, 5382631, 5382631, 2771504, 5766800, 5876378, 3975269, 3975269, 2787372, 2310305]⟩,
⟨47855,100053194863,18440593866,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 143927555, 143927555, 120186927, 76446688, 76446688, 76446688, 143927555, 76446688, 76446688, 76446688, 143927555, 71522208, 67511594, 100349125, 100349125, 139303613, 166343185],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 2688263, 2688263, 3263662, 5239934, 5239934, 5239934, 2688263, 5239934, 5239934, 5239934, 2688263, 5614388, 5959875, 3946425, 3946425, 2789809, 2298943]⟩,
⟨54277,100698391146,18442953475,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 143942423, 143942423, 120199343, 75731036, 75731036, 75731036, 143942423, 75731036, 75731036, 75731036, 143942423, 71529597, 61940012, 100351801, 100351801, 138631427, 166345861],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 2687936, 2687936, 3263315, 5289441, 5289441, 5289441, 2687936, 5289441, 5289441, 5289441, 2687936, 5613799, 6508683, 3946312, 3946312, 2804571, 2298898]⟩]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg mn ≤ 100355238510861924 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 ![5000000000000,1490000000000,0,0] 100355238510861924 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_21_4_0 100355238510861924 ≤ 102680155603320000 := by decide +kernel
end pk2_21_21_4_0_v

namespace pk2_21_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,152190422163,2187657624,153465393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1216980194],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7794617165,623765319,0],
![0,0,0,0],
![0,384280385985,71627170905,1501360825],
![6284412674982,0,0,0],
![39101504130282,0,0,0],
![0,994462627830,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951592,509515542]
  | some i => match i.val with
    | 1 => ![448875075582,119560201541,19657611764,401976920]
    | 3 => ![414177910286,119560226009,19657611764,437366520]
    | 4 => ![414177910286,119560226009,19657611764,437366520]
    | 5 => ![1414063684848,110035766342,20015314427,543871206]
    | 7 => ![1541862389670,112729650366,20639716935,495969912]
    | 9 => ![1387899990858,109523873623,22462049039,554215068]
    | 10 => ![1541110221408,112713796908,20629647049,496251954]
    | 12 => ![1327238383878,108655803312,22005231433,582450696]
    | 13 => ![1561969560588,113153564028,20908874525,488433510]
    | 15 => ![2075892713718,111364485642,19772799984,520244063]
    | 16 => ![3026050762908,142783882428,37703043684,361332198]
    | 17 => ![1735605847377,111364485642,19772799984,520244063]
    | 18 => ![1698669142818,112507892136,20498912057,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119559421538,19656533345,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134847266, 134847266, 112604418, 68306938, 68306938, 68306938, 134847266, 68306938, 68306938, 68306938, 138697669, 68306938, 55867881, 104551248, 104551248, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2887675, 2887675, 3493369, 5887680, 5887680, 5887680, 2887675, 5887680, 5887680, 5887680, 2803116, 5887680, 7239993, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,119559446006,19656533345,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134847266, 134847266, 112604418, 67260140, 67260140, 67260140, 134847266, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2887675, 2887675, 3493369, 5982700, 5982700, 5982700, 2887675, 5982700, 5982700, 5982700, 2803116, 5982700, 7354812, 3773391, 3773391, 2736079, 2238701]⟩,
⟨67524,119559446006,19656533345,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134847266, 134847266, 112604418, 67260140, 67260140, 67260140, 134847266, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2887675, 2887675, 3493369, 5982700, 5982700, 5982700, 2887675, 5982700, 5982700, 5982700, 2803116, 5982700, 7354812, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,110034986339,20014292473,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137055307, 137055307, 114448246, 72796520, 72796520, 72796520, 137055307, 72796520, 72796520, 72796520, 140905710, 70020564, 67195071, 104948695, 104948695, 143220101, 170357952],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2839184, 2839184, 3429257, 5512942, 5512942, 5512942, 2839184, 5512942, 5512942, 5512942, 2754625, 5733931, 5988606, 3759571, 3759571, 2703799, 2232082]⟩,
⟨53724,112728870363,20638690803,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 140909643, 140909643, 117666815, 74843741, 74843741, 74843741, 140909643, 74843741, 74843741, 74843741, 144760047, 71935909, 70348574, 105642476, 105642476, 143600556, 171051733],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2754539, 2754539, 3334226, 5350822, 5350822, 5350822, 2754539, 5350822, 5350822, 5350822, 2669980, 5581454, 5707819, 3735447, 3735447, 2695444, 2223251]⟩,
⟨51492,109523093620,22461030055,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152158607, 152158607, 127060280, 80818600, 80818600, 80818600, 152158607, 80818600, 80818600, 80818600, 156009010, 77525885, 66549468, 106380915, 106380915, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2535169, 2535169, 3071207, 4941520, 4941520, 4941520, 2535169, 4941520, 4941520, 4941520, 2471045, 5165279, 6047209, 3709770, 3709770, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623631,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 140847483, 140847483, 117614909, 74810725, 74810725, 74810725, 140847483, 74810725, 74810725, 74810725, 144697887, 71905020, 70330012, 105631287, 105631287, 143598317, 171040544],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2755904, 2755904, 3335680, 5353106, 5353106, 5353106, 2755904, 5353106, 5353106, 5353106, 2671345, 5583913, 5709297, 3735836, 3735836, 2695493, 2223386]⟩,
⟨51440,108655023309,22004205101,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 149338745, 149338745, 124705550, 79320838, 79320838, 79320838, 149338745, 79320838, 79320838, 79320838, 153189148, 76124604, 65052611, 104551248, 104551248, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2582130, 2582130, 3137140, 5041109, 5041109, 5041109, 2582130, 5041109, 5041109, 5041109, 2518007, 5262215, 6189120, 3773391, 3773391, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812537,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 142571109, 142571109, 119054225, 75726225, 75726225, 75726225, 142571109, 75726225, 75726225, 75726225, 146421513, 72761546, 70844726, 105941540, 105941540, 143660415, 171267325],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2718051, 2718051, 3295378, 5289774, 5289774, 5289774, 2718051, 5289774, 5289774, 5289774, 2633493, 5515726, 5668321, 3725048, 3725048, 2694129, 2220647]⟩,
⟨49350,111363705639,19771789960,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 135558303, 135558303, 113198171, 72001390, 72001390, 72001390, 135558303, 72001390, 72001390, 72001390, 139408707, 69276654, 83526048, 104679235, 104679235, 145190358, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2872060, 2872060, 3472724, 5576241, 5576241, 5576241, 2872060, 5576241, 5576241, 5576241, 2787501, 5799657, 4780487, 3768940, 3768940, 2660530, 2236569]⟩,
⟨29424,142783102425,37702119454,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 246238820, 170456466, 202924353, 130789074, 130789074, 130789074, 202924353, 130789074, 130789074, 130789074, 202924353, 124277401, 106971688, 124601728, 124601728, 148018967, 174249161],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1481565, 2230441, 1838276, 2976797, 2976797, 2976797, 1838276, 2976797, 2976797, 2976797, 1838276, 3149128, 3689228, 3140047, 3140047, 2604110, 2184631]⟩,
⟨50208,111363705639,19771782638,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 135558303, 135558303, 113198171, 72001390, 72001390, 72001390, 135558303, 72001390, 72001390, 72001390, 139408707, 69276654, 75129294, 104679235, 104679235, 144177328, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2872060, 2872060, 3472724, 5576241, 5576241, 5576241, 2872060, 5576241, 5576241, 5576241, 2787501, 5799657, 5331068, 3768940, 3768940, 2682777, 2236569]⟩,
⟨47855,112507112133,20497904252,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140040477, 140040477, 116941017, 74382086, 74382086, 74382086, 140040477, 74382086, 74382086, 74382086, 143890881, 71503992, 74217860, 105486026, 105486026, 144067368, 170895283],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 2773627, 2773627, 3354549, 5386717, 5386717, 5386717, 2773627, 5386717, 5386717, 5386717, 2689068, 5615838, 5399791, 3740887, 3740887, 2685192, 2225141]⟩,
⟨54277,111966972729,20154894749,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 137923437, 137923437, 115173180, 73257625, 73257625, 73257625, 137923437, 73257625, 73257625, 73257625, 141773841, 70451966, 69456824, 105104959, 105104959, 143492971, 170514216],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 2820119, 2820119, 3404049, 5476234, 5476234, 5476234, 2820119, 5476234, 5476234, 5476234, 2735560, 5699588, 5783302, 3754137, 3754137, 2697806, 2229743]⟩]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg mn ≤ 107792435588287268 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 ![5000000000000,1490000000000,0,0] 107792435588287268 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_0_0 107792435588287268 ≤ 110117352680745344 := by decide +kernel
end pk2_21_5_0_0_v

namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439973510444,172066068072,5032030752,71038241],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2738388908],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,384039747835,71417614393,0],
![6431820461124,0,0,0],
![39101504130282,0,0,0],
![0,995874865812,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010238,558899957]
  | some i => match i.val with
    | 1 => ![448875070560,128447824796,17646560412,401976795]
    | 3 => ![414177923490,118630941010,19867880987,437366520]
    | 4 => ![414177923490,128447824796,17646560412,437366520]
    | 5 => ![1000409411010,98074588166,17768570698,600726564]
    | 7 => ![1080879674700,100361252442,18627934787,552504557]
    | 9 => ![982779510570,97573249946,18639872016,611291394]
    | 10 => ![1081006476600,100364851066,18630121030,552428957]
    | 12 => ![948615112200,96815389199,18042786287,635436036]
    | 13 => ![1112524087000,101463003874,20130705287,537029946]
    | 15 => ![1623737107500,98743351251,17646560448,586628957]
    | 16 => ![2428840586000,130977595108,30567721787,361332198]
    | 17 => ![1333279425510,99041368858,17827551736,580335257]
    | 18 => ![1296001477350,100053974866,18441601750,558983657]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128447044793,17645481993,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139991244, 139991244, 116899905, 63859711, 63859711, 63859711, 139991244, 63859711, 63859711, 63859711, 139991244, 63859711, 52230518, 104551248, 104551248, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 2774708, 2774708, 3355700, 6311592, 6311592, 6311592, 2774708, 6311592, 6311592, 6311592, 2774708, 6311592, 7757443, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,118630161007,19866802568,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153703097, 153703097, 128350009, 62812913, 62812913, 62812913, 153703097, 62812913, 62812913, 62812913, 153703097, 62812913, 51374348, 104551248, 107019382, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2509448, 2509448, 3035094, 6419064, 6419064, 6419064, 2509448, 6419064, 6419064, 6419064, 2509448, 6419064, 7892350, 3773391, 3687570, 2736079, 2238701]⟩,
⟨67524,128447044793,17645481993,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139991244, 139991244, 116899905, 62812913, 62812913, 62812913, 139991244, 62812913, 62812913, 62812913, 139991244, 62812913, 51374348, 104551248, 104551248, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2774708, 2774708, 3355700, 6419064, 6419064, 6419064, 2774708, 6419064, 6419064, 6419064, 2774708, 6419064, 7892350, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,98073808163,17767548744,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140744394, 140744394, 117528824, 73625259, 73625259, 73625259, 140744394, 73625259, 73625259, 73625259, 140744394, 69940392, 60217708, 104686815, 104686815, 142817145, 170096072],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 2758168, 2758168, 3338090, 5446967, 5446967, 5446967, 2758168, 5446967, 5446967, 5446967, 2758168, 5740314, 6704978, 3768677, 3768677, 2712648, 2236443]⟩,
⟨53724,100360472439,18626908655,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 146049110, 146049110, 121958535, 76053011, 76053011, 76053011, 146049110, 76053011, 76053011, 76053011, 146049110, 72576478, 62203353, 105641664, 105641664, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2641671, 2641671, 3214057, 5267168, 5267168, 5267168, 2641671, 5267168, 5267168, 5267168, 2641671, 5530459, 6481646, 3735475, 3735475, 2707387, 2225636]⟩,
⟨51492,97572469943,18638853032,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 146122797, 146122797, 122020067, 73093374, 73093374, 73093374, 146122797, 73093374, 73093374, 73093374, 146122797, 72613096, 59782682, 104551248, 105654927, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2640053, 2640053, 3212334, 5489309, 5489309, 5489309, 2640053, 5489309, 5489309, 5489309, 2640053, 5527544, 6755135, 3773391, 3735014, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097612,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 146062606, 146062606, 121969805, 76056838, 76056838, 76056838, 146062606, 76056838, 76056838, 76056838, 146062606, 72583185, 62206483, 105644093, 105644093, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2641375, 2641375, 3213741, 5266903, 5266903, 5266903, 2641375, 5266903, 5266903, 5266903, 2641375, 5529925, 6481325, 3735391, 3735391, 2707379, 2225633]⟩,
⟨51440,96814609196,18041759955,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 142437083, 142437083, 118942306, 72062649, 72062649, 72062649, 142437083, 72062649, 72062649, 72062649, 142437083, 70781544, 58939657, 104551248, 104551248, 142662954, 170400756],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2720995, 2720995, 3298512, 5571364, 5571364, 5571364, 2720995, 5571364, 5571364, 5571364, 2720995, 5673351, 6852331, 3773391, 3773391, 2716034, 2231369]⟩,
⟨59598,101462223871,20129643299,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 155325471, 155325471, 129704774, 77007709, 77007709, 77007709, 155325471, 77007709, 77007709, 77007709, 155325471, 77007709, 62984196, 107311409, 107311409, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2482429, 2482429, 3000609, 5201125, 5201125, 5201125, 2482429, 5201125, 5201125, 5201125, 2482429, 5201125, 6401479, 3677416, 3677416, 2705318, 2224857]⟩,
⟨49350,98742571248,17645550424,0,0,0,0,[108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 139991244, 139991244, 116899905, 74355927, 74355927, 74355927, 139991244, 74355927, 74355927, 74355927, 139991244, 69566128, 75598639, 104551248, 104551248, 144672784, 169960505],[3621158, 3621158, 3621158, 3621158, 3621158, 3621158, 3621158, 3621158, 2774708, 2774708, 3355700, 5388799, 5388799, 5388799, 2774708, 5388799, 5388799, 5388799, 2774708, 5773380, 5298600, 3773391, 3773391, 2671897, 2238701]⟩,
⟨29424,130976815105,30566797557,0,0,0,0,[188689581, 170456466, 188689581, 170456466, 188689581, 170456466, 170456466, 188689581, 219751499, 202924353, 183503829, 116720390, 116720390, 116720390, 170456466, 116720390, 116720390, 116720390, 202924353, 109201592, 95464986, 118908094, 118908094, 147069567, 173599644],[2010211, 2230441, 2010211, 2230441, 2010211, 2230441, 2230441, 2010211, 1699698, 1838276, 2072848, 3360726, 3360726, 3360726, 2230441, 3360726, 3360726, 3360726, 1838276, 3611691, 4152902, 3299470, 3299470, 2619921, 2192476]⟩,
⟨50208,99040588855,17826534390,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 141108474, 141108474, 117832849, 74949341, 74949341, 74949341, 141108474, 74949341, 74949341, 74949341, 141108474, 70121316, 68431447, 104752349, 104752349, 143808095, 170161606],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 2750172, 2750172, 3329577, 5343517, 5343517, 5343517, 2750172, 5343517, 5343517, 5343517, 2750172, 5725911, 5876378, 3766398, 3766398, 2690886, 2235351]⟩,
⟨47855,100053194863,18440593945,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 144898906, 144898906, 120998055, 76962619, 76962619, 76962619, 144898906, 76962619, 76962619, 76962619, 144898906, 72004905, 67511594, 105434627, 105434627, 143697119, 170843884],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 2666931, 2666931, 3240951, 5204244, 5204244, 5204244, 2666931, 5204244, 5204244, 5204244, 2666931, 5575961, 5959875, 3742674, 3742674, 2693323, 2225762]⟩,
⟨54277,100698391146,18442953395,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 144913774, 144913774, 121010471, 75731036, 75731036, 75731036, 144913774, 75731036, 75731036, 75731036, 144913774, 72012293, 61940012, 105437303, 105437303, 143024933, 170832570],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 2666604, 2666604, 3240603, 5289441, 5289441, 5289441, 2666604, 5289441, 5289441, 5289441, 2666604, 5575373, 6508683, 3742581, 3742581, 2708085, 2225898]⟩]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg mn ≤ 102087460538111957 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 ![5000000000000,1490000000000,0,0] 102087460538111957 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_5_4_0 102087460538111957 ≤ 104412377630570033 := by decide +kernel
end pk2_21_5_4_0_v

namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,274544896],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![212518056228,95311428812,4916566358,80334591],
![0,0,0,0],
![0,0,0,0],
![0,0,0,956795367],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8928178917,0,248363712],
![0,0,0,0],
![0,362239286348,60228546747,1966479684],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1073556851384,67095656014,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3007890493508,140407672950,27052996390,370674554]
  | some i => match i.val with
    | 1 => ![448875069630,131827707654,16881879718,401976973]
    | 3 => ![414177910152,132175812484,16803016860,437366520]
    | 4 => ![414177910152,132175812484,16803016860,437366520]
    | 5 => ![2515094967228,133062034734,22620791335,450773046]
    | 7 => ![2784077963508,136754109870,25040025535,404198046]
    | 9 => ![2702424248298,135421181405,28587280182,416428398]
    | 10 => ![2779977622508,136687175202,25003147510,404812188]
    | 12 => ![2595580346868,133948731540,27359236363,434875662]
    | 13 => ![2746833649508,136146113154,24705050935,409776612]
    | 15 => ![3311930950508,133079787522,22635285835,450454716]
    | 16 => ![4622150570118,164793439055,50652268735,361332198]
    | 17 => ![3978782603372,134916500790,24027580435,421059070]
    | 18 => ![3311930950508,137117743236,25240378135,400861342]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826927651,16880801299,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 106715987, 106715987, 106715987, 71470227, 71470227, 71470227, 106715987, 71470227, 71470227, 71470227, 106715987, 66866316, 47430497, 91141026, 91141026, 137460021, 165674326],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 3698119, 3698119, 3698119, 5618526, 5618526, 5618526, 3698119, 5618526, 5618526, 5618526, 3698119, 6018448, 8563181, 4364990, 4364990, 2830296, 2310082]⟩,
⟨67524,132175032481,16801938441,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66624406, 46574327, 90631074, 91053401, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 3765101, 3765101, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6040407, 8725351, 4390748, 4369416, 2832564, 2311258]⟩,
⟨67524,132175032481,16801938441,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66624406, 46574327, 90631074, 91053401, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 3765101, 3765101, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6040407, 8725351, 4390748, 4369416, 2832564, 2311258]⟩,
⟨52162,133061254731,22619769381,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 151433093, 151433093, 141945047, 90286329, 90286329, 90286329, 151433093, 90286329, 90286329, 90286329, 151433093, 84470339, 67305257, 97517595, 97517595, 139857820, 167314743],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2547252, 2547252, 2731800, 4408161, 4408161, 4408161, 2547252, 4408161, 4408161, 4408161, 2547252, 4724323, 5978604, 4066128, 4066128, 2777638, 2282762]⟩,
⟨53724,136753329867,25038999403,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 166366637, 166366637, 154415326, 98218245, 98218245, 98218245, 166366637, 98218245, 98218245, 98218245, 166366637, 91891302, 73942551, 100205633, 100205633, 140658579, 167862570],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2298552, 2298552, 2497586, 4036508, 4036508, 4036508, 2298552, 4036508, 4036508, 4036508, 2298552, 4327094, 5421708, 3952491, 3952491, 2760053, 2273639]⟩,
⟨51492,135420401402,28586261198,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 146945235, 161833343, 161833343, 109848589, 109848589, 109848589, 146945235, 109848589, 109848589, 109848589, 161833343, 102772453, 71927704, 104032336, 104032336, 140415497, 167696269],[2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2621991, 2374048, 2374048, 3589194, 3589194, 3589194, 2621991, 3589194, 3589194, 3589194, 2374048, 3843979, 5582107, 3791434, 3791434, 2765391, 2276409]⟩,
⟨54930,136686395199,25002124092,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 166138997, 166138997, 154225235, 98097334, 98097334, 98097334, 166138997, 98097334, 98097334, 98097334, 166138997, 91778181, 73841376, 100164657, 100164657, 140646372, 167854219],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2302343, 2302343, 2500752, 4041620, 4041620, 4041620, 2302343, 4041620, 4041620, 4041620, 2302343, 4332807, 5429762, 3954224, 3954224, 2760321, 2273778]⟩,
⟨51440,133947951537,27358210031,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 155901528, 155901528, 155901528, 105822216, 105822216, 105822216, 155901528, 105822216, 105822216, 105822216, 155901528, 99005447, 69291277, 100718443, 100718443, 140097424, 167478664],[2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2472835, 2472835, 2472835, 3729197, 3729197, 3729197, 2472835, 3729197, 3729197, 3729197, 2472835, 4003229, 5798329, 3930812, 3930812, 2772376, 2280033]⟩,
⟨59598,136145333151,24703988947,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 164298893, 164298893, 152688653, 97119968, 97119968, 97119968, 164298893, 97119968, 97119968, 97119968, 164298893, 90863773, 73023531, 99833439, 99833439, 140547703, 167786716],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2332988, 2332988, 2526342, 4082938, 4082938, 4082938, 2332988, 4082938, 4082938, 4082938, 2332988, 4378994, 5494869, 3968226, 3968226, 2762487, 2274902]⟩,
⟨49350,133079007519,22634275811,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 170073047, 170073047, 142019761, 90333852, 90333852, 90333852, 170073047, 90333852, 90333852, 90333852, 170073047, 84514800, 86967597, 97533700, 97533700, 142229991, 168937627],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2236826, 2236826, 2730160, 4405761, 4405761, 4405761, 2236826, 4405761, 4405761, 4405761, 2236826, 4721678, 4575791, 4065447, 4065447, 2725543, 2255735]⟩,
⟨29424,164792659052,50651344505,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 227932677, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 182192813, 182192813, 182192813, 202924353, 182192813, 182192813, 182192813, 202924353, 170456466, 119297944, 128663681, 128663681, 146130499, 171606098],[1838276, 1838276, 2230441, 2230441, 1632323, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 2088683, 2088683, 2088683, 1838276, 2088683, 2088683, 2088683, 1838276, 2230441, 3288554, 3026311, 3026311, 2639884, 2216555]⟩,
⟨50208,134915720787,24026563089,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 178667459, 146945235, 149196538, 94898753, 94898753, 94898753, 178667459, 94898753, 94898753, 94898753, 170456466, 88785643, 103422509, 99080694, 99080694, 144215200, 170295777],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2131264, 2621991, 2584499, 4176839, 4176839, 4176839, 2131264, 4176839, 4176839, 4176839, 2230441, 4483961, 3816498, 4000048, 4000048, 2681946, 2233117]⟩,
⟨47855,137116963233,25239370330,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 170456466, 170456466, 155448072, 98875139, 98875139, 98875139, 186153864, 98875139, 98875139, 98875139, 186153864, 92505881, 86967597, 100428247, 100428247, 142229991, 168937627],[2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2230441, 2230441, 2480387, 4008738, 4008738, 4008738, 2040839, 4008738, 4008738, 4008738, 2040839, 4296051, 4575791, 3943080, 3943080, 2725543, 2255735]⟩,
⟨67749,140406892947,27051868819,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 178792385, 178792385, 164791466, 104818150, 104818150, 104818150, 178792385, 104818150, 104818150, 104818150, 178792385, 98066061, 79465242, 102442267, 102442267, 141324866, 168318400],[2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2129755, 2129755, 2324785, 3764110, 3764110, 3764110, 2129755, 3764110, 3764110, 3764110, 2129755, 4042942, 5031120, 3857938, 3857938, 2745420, 2266048]⟩]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg mn ≤ 124418464983533434 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 ![5000000000000,1490000000000,0,0] 124418464983533434 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_16_0_0 124418464983533434 ≤ 126894127055783246 := by decide +kernel
end pk2_24_16_0_0_v

namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,289395358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43811301417,3113995775,118783397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061633072],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![0,412256039727,58275030658,1974461291],
![4207625037110,0,0,0],
![40256920647772,0,0,0],
![0,1072982023407,70851742686,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3007890493508,140407672950,27052996707,370674414]
  | some i => match i.val with
    | 1 => ![448875080662,131827707654,16881879807,401977012]
    | 3 => ![414177906062,132175812484,16803016804,437366520]
    | 4 => ![414177906062,132175812484,16803016804,437366520]
    | 5 => ![2515094967228,133062034734,22620791007,450773046]
    | 7 => ![2784077963508,136754109870,25040025229,404198046]
    | 9 => ![2479742455188,139670120021,32013877707,457755732]
    | 10 => ![2779977622508,136687175202,25003147707,404812188]
    | 12 => ![2344707642918,139670120021,32013877707,484427412]
    | 13 => ![2746833649508,136146113154,24705050697,409776666]
    | 15 => ![3524449007508,133079787522,22635285507,450454716]
    | 16 => ![4128348761898,180142057261,48875243614,361332198]
    | 17 => ![3524449007508,134916500790,24027580317,421059006]
    | 18 => ![3965896796508,137117743236,25240377905,400861332]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826927651,16880801388,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 6137008, 6137008, 6137008, 4176056, 6137008, 6137008, 6137008, 4176056, 6575931, 9649426, 4575791, 4575791, 2830296, 2310082]⟩,
⟨67524,132175032481,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨67524,132175032481,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨52162,133061254731,22619769053,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2935853, 4729916, 4729916, 4729916, 2782545, 4729916, 4729916, 4729916, 2782545, 5067385, 6496234, 4253709, 4253709, 2777638, 2282762]⟩,
⟨53724,136753329867,25038999097,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2661993, 4306036, 4306036, 4306036, 2495045, 4306036, 4306036, 4306036, 2495045, 4611813, 5852131, 4128923, 4128923, 2760053, 2273639]⟩,
⟨51492,139669340018,32012858723,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 3404045, 3404045, 3404045, 2825648, 3404045, 3404045, 3404045, 2825648, 3662021, 6593001, 4033651, 3801346, 2779949, 2283962]⟩,
⟨54930,136686395199,25002124289,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2666168, 4312143, 4312143, 4312143, 2498836, 4312143, 4312143, 4312143, 2498836, 4618541, 5861315, 4130655, 4130655, 2760321, 2273778]⟩,
⟨51440,139669340018,32012851375,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 96301182, 103780928, 139350579, 166967722],[2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 3404045, 3404045, 3404045, 2990288, 3404045, 3404045, 3404045, 2990288, 3662021, 6984101, 4117552, 3801346, 2788778, 2288542]⟩,
⟨59598,136145333151,24703988709,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2724532, 4361510, 4361510, 4361510, 2529480, 4361510, 4361510, 4361510, 2529480, 4672928, 5935553, 4144657, 4144657, 2762487, 2274902]⟩,
⟨49350,133079007519,22634275483,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 86967597, 93360270, 93360270, 142862654, 169370454],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2422132, 2422132, 2934212, 4727090, 4727090, 4727090, 2422132, 4727090, 4727090, 4727090, 2422132, 5064309, 4575791, 4252896, 4252896, 2711649, 2248527]⟩,
⟨29424,180141277258,48874319384,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 229199901, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 101869136, 122515779, 122515779, 144660457, 170600392],[2230441, 1838276, 2230441, 2230441, 2230441, 1621887, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3882167, 3198454, 3198454, 2672167, 2228703]⟩,
⟨50208,134915720787,24026562971,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 86967597, 94907264, 94907264, 142862654, 169370454],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2279003, 2279003, 2776603, 4473704, 4473704, 4473704, 2279003, 4473704, 4473704, 4473704, 2279003, 4796530, 4575791, 4176480, 4176480, 2711649, 2248527]⟩,
⟨47855,137116963233,25239370100,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 175026885, 146945235, 146156471, 92965103, 92965103, 92965103, 175026885, 92965103, 92965103, 92965103, 175026885, 86976551, 97860548, 96254817, 96254817, 144176839, 170269533],[2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2175237, 2621991, 2639313, 4272856, 4272856, 4272856, 2175237, 4272856, 4272856, 4272856, 2175237, 4575339, 4051630, 4119512, 4119512, 2682788, 2233554]⟩,
⟨67749,140406892947,27051869136,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 155499865, 98908114, 98908114, 98908114, 129133695, 98908114, 98908114, 98908114, 166993692, 92536730, 74221250, 98268838, 98268838, 141324866, 168318400],[2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2479525, 4007344, 4007344, 4007344, 3013150, 4007344, 4007344, 4007344, 2288109, 4294493, 5399521, 4034369, 4034369, 2745420, 2266048]⟩]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg mn ≤ 122301523542096787 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 ![5000000000000,1490000000000,0,0] 122301523542096787 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_24_8_0 122301523542096787 ≤ 124777185614346599 := by decide +kernel
end pk2_24_24_8_0_v

namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,318190808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,70819117432,4425204470,89987947],
![0,0,0,0],
![0,0,0,0],
![0,0,0,942612366],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254628856],
![0,0,0,0],
![0,447813341388,59509185450,1982252920],
![5602598383956,0,0,0],
![40337769901386,0,0,0],
![0,992527137992,72227539699,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3007890493508,140407672950,27052996424,370674414]
  | some i => match i.val with
    | 1 => ![448875101376,131827628180,16881880012,401977309]
    | 3 => ![414177906062,132176224010,16803016894,437366520]
    | 4 => ![414177906062,132176224010,16803016894,437366520]
    | 5 => ![2515094967228,133062034734,22620791212,450773046]
    | 7 => ![2784077963508,136754109870,25040025412,404198046]
    | 9 => ![2646777733608,134512772076,29572594118,424763298]
    | 10 => ![2779977622508,136687175202,25003147558,404812188]
    | 12 => ![2595580346868,133948731540,29013903785,434875662]
    | 13 => ![2746833649508,136146113154,24705050812,409776516]
    | 15 => ![3258452787682,133079787522,22635285712,450454716]
    | 16 => ![4515090607508,164362281240,47564040112,297801468]
    | 17 => ![3524449007508,134916500790,24027580312,421059006]
    | 18 => ![3298371494508,137117743236,25240378012,400861332]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826848177,16880801593,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 69859219, 69859219, 69859219, 94917294, 69859219, 69859219, 69859219, 94917294, 65359085, 42186504, 89795764, 89795764, 141853527, 170031171],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 5746776, 5746776, 5746776, 4176056, 5746776, 5746776, 5746776, 4176056, 6157655, 9649426, 4432940, 4432940, 2733810, 2237524]⟩,
⟨67524,132175444007,16801938475,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 89369676, 89708138, 141750234, 169960505],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 5770247, 5770247, 5770247, 4271550, 5770247, 5770247, 5770247, 4271550, 6182491, 9857192, 4454462, 4437366, 2736079, 2238701]⟩,
⟨67524,132175444007,16801938475,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 89369676, 89708138, 141750234, 169960505],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 5770247, 5770247, 5770247, 4271550, 5770247, 5770247, 5770247, 4271550, 6182491, 9857192, 4454462, 4437366, 2736079, 2238701]⟩,
⟨52162,133061254731,22619769258,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139412254, 88675322, 88675322, 88675322, 139634400, 88675322, 88675322, 88675322, 139634400, 82963108, 62061264, 96172332, 96172332, 144251326, 171671588],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2787423, 4489534, 4489534, 4489534, 2782545, 4489534, 4489534, 4489534, 2782545, 4813969, 6496234, 4122999, 4122999, 2681152, 2215764]⟩,
⟨53724,136753329867,25038999280,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 151882533, 96607237, 96607237, 96607237, 154567944, 96607237, 96607237, 96607237, 154567944, 90384071, 68698559, 98860370, 98860370, 145052085, 172219415],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2539767, 4104613, 4104613, 4104613, 2495045, 4104613, 4104613, 4104613, 2495045, 4403224, 5852131, 4009362, 4009362, 2663567, 2209147]⟩,
⟨51492,134511992073,29571575134,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 111468119, 111468119, 111468119, 146945235, 111468119, 111468119, 111468119, 146945235, 104287657, 65310604, 101303860, 103896557, 144643344, 171939781],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 3532880, 3532880, 3532880, 2621991, 3532880, 3532880, 3532880, 2621991, 3782556, 6162632, 3906064, 3796458, 2672543, 2212525]⟩,
⟨54930,136686395199,25002124140,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 151692442, 96486327, 96486327, 96486327, 154340304, 96486327, 96486327, 96486327, 154340304, 90270950, 68597383, 98819394, 98819394, 145039878, 172211064],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2542932, 4109725, 4109725, 4109725, 2498836, 4109725, 4109725, 4109725, 2498836, 4408938, 5861315, 4011095, 4011095, 2663835, 2209248]⟩,
⟨51440,133947951537,29012877453,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 109636347, 109636347, 109636347, 144102835, 109636347, 109636347, 109636347, 144102835, 102573883, 64047284, 100675147, 103275790, 144490930, 171835509],[2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 3596574, 3596574, 3596574, 2684413, 3596574, 3596574, 3596574, 2684413, 3852374, 6292334, 3932643, 3822701, 2675890, 2213784]⟩,
⟨59598,136145333151,24703988824,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 149700765, 95508960, 95508960, 95508960, 152500200, 95508960, 95508960, 95508960, 152500200, 89356542, 67779539, 98488176, 98488176, 144941209, 172143561],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2576101, 4151043, 4151043, 4151043, 2529480, 4151043, 4151043, 4151043, 2529480, 4455125, 5935553, 4025097, 4025097, 2666002, 2210063]⟩,
⟨49350,133079007519,22634275688,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 167039949, 167039949, 139486968, 88722845, 88722845, 88722845, 167039949, 88722845, 88722845, 88722845, 146945235, 83007569, 80404006, 96188437, 96188437, 146464293, 173185555],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2287339, 2287339, 2785782, 4487133, 4487133, 4487133, 2287339, 4487133, 4487133, 4487133, 2621991, 4811325, 4966179, 4122318, 4122318, 2632553, 2197478]⟩,
⟨29424,164361501237,47563115882,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 226965281, 202924353, 226965281, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 111412188, 123887053, 123887053, 150205288, 175744899],[1838276, 1838276, 1838276, 1838276, 1838276, 1640290, 1838276, 1640290, 2230441, 1445062, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 3534825, 3160058, 3160058, 2567699, 2166564]⟩,
⟨50208,134915720787,24026562966,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 175634361, 170456466, 146663745, 93287745, 93287745, 93287745, 175634361, 93287745, 93287745, 93287745, 170456466, 87278412, 86967597, 97735431, 97735431, 147256160, 173727299],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2167900, 2230441, 2628173, 4256559, 4256559, 4256559, 2167900, 4256559, 4256559, 4256559, 2230441, 4560092, 4575791, 4056919, 4056919, 2616813, 2190934]⟩,
⟨47855,137116963233,25239370207,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 183120766, 183120766, 152915279, 97264131, 97264131, 97264131, 170456466, 97264131, 97264131, 97264131, 170456466, 90998650, 81389015, 99082984, 99082984, 146583130, 173266856],[2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2077475, 2077475, 2522568, 4076843, 4076843, 4076843, 2230441, 4076843, 4076843, 4076843, 2230441, 4372182, 4907593, 3999951, 3999951, 2629943, 2196496]⟩,
⟨67749,140406892947,27051868853,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 162258673, 103207142, 103207142, 103207142, 146945235, 103207142, 103207142, 103207142, 166993692, 96558830, 74221250, 101097004, 101097004, 145718372, 172675245],[2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2366965, 3825603, 3825603, 3825603, 2621991, 3825603, 3825603, 3825603, 2288109, 4106660, 5399521, 3914809, 3914809, 2648934, 2203641]⟩]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg mn ≤ 124975047006897358 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 ![5000000000000,1490000000000,0,0] 124975047006897358 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_0_0 124975047006897358 ≤ 127450709079147170 := by decide +kernel
end pk2_24_8_0_0_v

namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,289395358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43811301417,3113995775,118783397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061633072],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![0,467266092362,65232450690,1623040706],
![6001801260103,0,0,0],
![39938567025239,0,0,0],
![0,996484034271,67815483154,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3007890493508,140407672950,27052996278,370674414]
  | some i => match i.val with
    | 1 => ![448875097349,131827628180,16881879967,401977138]
    | 3 => ![414177906062,132176224010,16803016804,437366520]
    | 4 => ![414177906062,132176224010,16803016804,437366520]
    | 5 => ![2515094967228,133062034734,22620791167,450773046]
    | 7 => ![2784077963508,136754109870,25040025367,404198046]
    | 9 => ![2564887914258,137619944341,30769445654,440938026]
    | 10 => ![2779977622508,136687175202,25003147867,404812188]
    | 12 => ![2593748803860,134024016089,29035804955,435237408]
    | 13 => ![2746833649508,136146113154,24705050767,409776516]
    | 15 => ![3258452787682,133079787522,22635285667,450454716]
    | 16 => ![3655073665508,180142057261,48875243767,361332198]
    | 17 => ![3978782620468,134916500790,24027580317,421059006]
    | 18 => ![3965896796508,137117743236,25240377967,400861332]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826848177,16880801548,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 94698049, 94698049, 141853527, 170031171],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 6137008, 6137008, 6137008, 4176056, 6137008, 6137008, 6137008, 4176056, 6575931, 9649426, 4185324, 4185324, 2733810, 2237524]⟩,
⟨67524,132175444007,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 94271961, 94610423, 141750234, 169960505],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4206846, 4189750, 2736079, 2238701]⟩,
⟨67524,132175444007,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 94271961, 94610423, 141750234, 169960505],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4206846, 4189750, 2736079, 2238701]⟩,
⟨52162,133061254731,22619769213,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 101074617, 101074617, 144251326, 171671588],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2935853, 4729916, 4729916, 4729916, 2782545, 4729916, 4729916, 4729916, 2782545, 5067385, 6496234, 3915755, 3915755, 2681152, 2215764]⟩,
⟨53724,136753329867,25038999235,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 103762655, 103762655, 145052085, 172219415],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2661993, 4306036, 4306036, 4306036, 2495045, 4306036, 4306036, 4306036, 2495045, 4611813, 5852131, 3802119, 3802119, 2663567, 2209147]⟩,
⟨51492,137619164338,30768426670,0,0,0,0,[142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 142398830, 111093194, 111093194, 111093194, 142398830, 111093194, 111093194, 111093194, 142398830, 103936881, 63289930, 105200522, 110128677, 144399559, 171772999],[2721835, 2721835, 2721835, 2721835, 2721835, 2721835, 2721835, 2721835, 2721835, 2721835, 2721835, 3545917, 3545917, 3545917, 2721835, 3545917, 3545917, 3545917, 2721835, 3794753, 6370090, 3750814, 3579455, 2677897, 2214539]⟩,
⟨54930,136686395199,25002124449,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 103721680, 103721680, 145039878, 172211064],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2666168, 4312143, 4312143, 4312143, 2498836, 4312143, 4312143, 4312143, 2498836, 4618541, 5861315, 3803851, 3803851, 2663835, 2209248]⟩,
⟨51440,134023236086,29034778623,0,0,0,0,[144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 144001154, 103936881, 103936881, 103936881, 144001154, 103936881, 103936881, 103936881, 144001154, 98618965, 64002091, 105554941, 108202410, 144485477, 171831779],[2686646, 2686646, 2686646, 2686646, 2686646, 2686646, 2686646, 2686646, 2686646, 2686646, 2686646, 3794753, 3794753, 3794753, 2686646, 3794753, 3794753, 3794753, 2686646, 4019568, 6296974, 3738491, 3646434, 2676010, 2213829]⟩,
⟨59598,136145333151,24703988779,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 103390461, 103390461, 144941209, 172143561],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2699913, 4361510, 4361510, 4361510, 2529480, 4361510, 4361510, 4361510, 2529480, 4672928, 5935553, 3817853, 3817853, 2666002, 2210063]⟩,
⟨49350,133079007519,22634275643,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 146945235, 78985470, 80404006, 101090722, 101090722, 146464293, 173185555],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2422132, 2422132, 2934212, 4727090, 4727090, 4727090, 2422132, 4727090, 4727090, 4727090, 2621991, 5064309, 4966179, 3915074, 3915074, 2632553, 2197478]⟩,
⟨29424,180141277258,48874319537,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 90190826, 118588204, 130246231, 147645028, 173993337],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 4412985, 3308427, 2988718, 2610337, 2187721]⟩,
⟨50208,134915720787,24026562971,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 98178517, 102637716, 102637716, 148608706, 174652622],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2279003, 2279003, 2776603, 4473704, 4473704, 4473704, 2279003, 4473704, 4473704, 4473704, 2279003, 4796530, 4038188, 3849675, 3849675, 2594288, 2179757]⟩,
⟨47855,137116963233,25239370162,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 170456466, 170456466, 146156471, 92965103, 92965103, 92965103, 170456466, 92965103, 92965103, 92965103, 175026885, 86976551, 97860548, 103985269, 103985269, 148570345, 174626378],[2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2474448, 2230441, 2230441, 2639313, 4272856, 4272856, 4272856, 2230441, 4272856, 4272856, 4272856, 2175237, 4575339, 4051630, 3793071, 3793071, 2594927, 2180074]⟩,
⟨67749,140406892947,27051868707,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 155499865, 98908114, 98908114, 98908114, 166993692, 98908114, 98908114, 98908114, 166993692, 92536730, 74221250, 105999289, 105999289, 145718372, 172675245],[2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2288109, 2479525, 4007344, 4007344, 4007344, 2288109, 4007344, 4007344, 4007344, 2288109, 4294493, 5399521, 3723040, 3723040, 2648934, 2203641]⟩]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg mn ≤ 123840150994180558 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 ![5000000000000,1490000000000,0,0] 123840150994180558 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_24_8_8_0 123840150994180558 ≤ 126315813066430370 := by decide +kernel
end pk2_24_8_8_0_v

namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,274544896],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![212518056228,95311428812,4933066200,80059807],
![0,0,0,0],
![0,0,0,0],
![0,0,0,951662659],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8891513223,0,247605420],
![0,0,0,0],
![0,313235816620,56404523072,2162366472],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1147566868168,66388100347,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2813689682508,137237495322,25306353342,399762648]
  | some i => match i.val with
    | 1 => ![448875069630,131600033317,16933305942,401977096]
    | 3 => ![414177910152,132175788246,16803016930,437366520]
    | 4 => ![414177910152,132175788246,16803016930,437366520]
    | 5 => ![2515094967228,133062051991,22620791018,452348848]
    | 7 => ![2784077963508,136754109870,25040025342,404198046]
    | 9 => ![2702424248298,135421177225,28759298394,416428398]
    | 10 => ![2779977622508,136687175202,25003147842,404812232]
    | 12 => ![2595580346868,133948766315,29013903785,434875662]
    | 13 => ![2746833649508,136146113154,24705050742,409776516]
    | 15 => ![3864778995858,133079815883,22635285534,450455248]
    | 16 => ![5020754322508,181268974421,55217247394,361332198]
    | 17 => ![3297809790508,134916500790,24027580630,421059006]
    | 18 => ![3281974549508,136493758518,24896587416,406586750]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131599253314,16932227523,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 106715987, 106715987, 106715987, 71692935, 71692935, 71692935, 106715987, 71692935, 71692935, 71692935, 106715987, 67074678, 47430497, 86967597, 86967601, 132401847, 160657571],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 3698119, 3698119, 3698119, 5600796, 5600796, 5600796, 3698119, 5600796, 5600796, 5600796, 3698119, 5999535, 8563181, 4575791, 4575791, 2941379, 2393629]⟩,
⟨67524,132175008243,16801938511,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66675019, 46574327, 86562480, 86822836, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 3765101, 3765101, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6035812, 8725351, 4599887, 4584401, 2943647, 2394806]⟩,
⟨67524,132175008243,16801938511,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 104789651, 104789651, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66675019, 46574327, 86562480, 86822836, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 3765101, 3765101, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6035812, 8725351, 4599887, 4584401, 2943647, 2394806]⟩,
⟨52162,133061271988,22619769064,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 151433093, 151433093, 142030098, 90340427, 90340427, 90340427, 151433093, 90340427, 90340427, 90340427, 151433093, 84520952, 67305257, 91898900, 93287029, 134799646, 162297988],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2547252, 2547252, 2729933, 4405429, 4405429, 4405429, 2547252, 4405429, 4405429, 4405429, 2547252, 4721312, 5978604, 4326710, 4256595, 2888721, 2366310]⟩,
⟨53724,136753329867,25038999210,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 166366637, 166366637, 154500377, 98272342, 98272342, 98272342, 166366637, 98272342, 98272342, 98272342, 166366637, 91941915, 73942551, 95975063, 95975067, 135600405, 162845815],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2298552, 2298552, 2496170, 4034221, 4034221, 4034221, 2298552, 4034221, 4034221, 4034221, 2298552, 4324537, 5421708, 4131338, 4131338, 2871135, 2357187]⟩,
⟨51492,135420397222,28758279410,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 161833343, 161833343, 161833343, 109848589, 109848589, 109848589, 161833343, 109848589, 109848589, 109848589, 161833343, 103350729, 71927704, 95999907, 100107593, 135357323, 162679514],[2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2570541, 2374048, 2374048, 2374048, 3589194, 3589194, 3589194, 2374048, 3589194, 3589194, 3589194, 2374048, 3819533, 5582107, 4130288, 3956636, 2876473, 2359956]⟩,
⟨54930,136686395199,25002124424,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 166138997, 166138997, 154310286, 98151432, 98151432, 98151432, 146945235, 98151432, 98151432, 98151432, 166138997, 91828794, 73841376, 95934088, 95934092, 135588198, 162837464],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2302343, 2302343, 2499336, 4039333, 4039333, 4039333, 2621991, 4039333, 4039333, 4039333, 2302343, 4330251, 5429762, 4133071, 4133070, 2871403, 2357326]⟩,
⟨51440,133947986312,29012877453,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 155901528, 155901528, 155901528, 105822216, 105822216, 105822216, 155901528, 105822216, 105822216, 105822216, 155901528, 104131727, 69291277, 93979369, 100390488, 135039250, 162461909],[2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2472835, 2472835, 2472835, 3729197, 3729197, 3729197, 2472835, 3729197, 3729197, 3729197, 2472835, 3787978, 5798329, 4221625, 3944677, 2883459, 2363580]⟩,
⟨59598,136145333151,24703988754,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 164298893, 164298893, 152773704, 97174065, 97174065, 97174065, 164298893, 97174065, 97174065, 97174065, 164298893, 90914386, 73023531, 95602869, 95602873, 135489529, 162769961],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2332988, 2332988, 2524925, 4080651, 4080651, 4080651, 2332988, 4080651, 4080651, 4080651, 2332988, 4376438, 5494869, 4147073, 4147073, 2873570, 2358450]⟩,
⟨49350,133079035880,22634275510,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 170174898, 170174898, 142104812, 90387950, 90387950, 90387950, 170174898, 90387950, 90387950, 90387950, 170174898, 84565413, 100609411, 91940558, 93303134, 138817639, 165046835],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2235130, 2235130, 2728292, 4403028, 4403028, 4403028, 2235130, 4403028, 4403028, 4403028, 2235130, 4718668, 3935422, 4324606, 4255782, 2800481, 2320532]⟩,
⟨29424,181268194418,55216323164,0,0,0,0,[250671240, 170456466, 202924353, 170456466, 202924353, 250671240, 170456466, 202924353, 250671240, 170456466, 250671240, 197214054, 197214054, 197214054, 202924353, 197214054, 146945235, 197214054, 202924353, 184510082, 129133695, 129133695, 129505314, 142258963, 167401164],[1445062, 2230441, 1838276, 2230441, 1838276, 1445062, 2230441, 1838276, 1445062, 2230441, 1445062, 1907248, 1907248, 1907248, 1838276, 1907248, 2621991, 1907248, 1838276, 2060694, 3013150, 3013150, 3004989, 2724907, 2281323]⟩,
⟨50208,134915720787,24026563284,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 178769310, 146945235, 149281589, 94952851, 94952851, 94952851, 146945235, 94952851, 94952851, 94952851, 178769310, 88836256, 86619150, 94850124, 94850129, 137129778, 163892112],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2130034, 2621991, 2583082, 4174552, 4174552, 4174552, 2621991, 4174552, 4174552, 4174552, 2130034, 4481405, 4596516, 4178895, 4178895, 2837549, 2339762]⟩,
⟨47855,136492978515,24895579611,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 184133552, 170456466, 153761007, 97802055, 97802055, 97802055, 184133552, 97802055, 97802055, 97802055, 170456466, 91501922, 86228407, 95815687, 95815692, 137082637, 163859861],[2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2065242, 2230441, 2508483, 4054102, 4054102, 4054102, 2065242, 4054102, 4054102, 4054102, 2230441, 4346761, 4619757, 4138076, 4138076, 2838584, 2340299]⟩,
⟨60285,137236715319,25305264957,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 168010637, 168010637, 155873202, 99145549, 99145549, 99145549, 168010637, 99145549, 99145549, 99145549, 168010637, 92758873, 74673236, 96270983, 96270987, 135688558, 162906124],[2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2271173, 2271173, 2473307, 3997306, 3997306, 3997306, 2271173, 3997306, 3997306, 3997306, 2271173, 4283272, 5363539, 4118828, 4118828, 2869199, 2356183]⟩]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg mn ≤ 119155922422760820 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 ![5000000000000,1490000000000,0,0] 119155922422760820 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_16_16_0 119155922422760820 ≤ 121548066047180650 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,318190808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,70819117432,4425204470,89987947],
![0,0,0,0],
![0,0,0,0],
![0,0,0,942612366],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254628856],
![0,0,0,0],
![0,388846392474,56963821963,2110819277],
![4207625037110,0,0,0],
![40256920647772,0,0,0],
![0,1072982023407,70851742686,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2813689682508,137237495322,25306353243,399762648]
  | some i => match i.val with
    | 1 => ![448875080662,131827707654,16881879807,401977021]
    | 3 => ![414177906062,132175812484,16803016894,437366520]
    | 4 => ![414177906062,132175812484,16803016894,437366520]
    | 5 => ![2515094967228,133062034734,22620791052,450773046]
    | 7 => ![2784077963508,136754109870,25040025207,404198046]
    | 9 => ![2657367557508,134685647598,29417819984,423177156]
    | 10 => ![2779977622508,136687175202,25003147707,404812236]
    | 12 => ![2595580346868,133948731540,29013904107,434875662]
    | 13 => ![2746833649508,136146113154,24705050623,409776516]
    | 15 => ![3258452787682,133079787522,22635285548,450454716]
    | 16 => ![4029221720898,164362281240,47564039953,361332198]
    | 17 => ![3163526225748,134916500790,24027580266,421059006]
    | 18 => ![3260146855534,136493758518,24896587707,406586736]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826927651,16880801388,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 69859219, 69859219, 69859219, 94917294, 69859219, 69859219, 69859219, 94917294, 65359085, 42186504, 86967597, 86967597, 137460021, 165674326],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 5746776, 5746776, 5746776, 4176056, 5746776, 5746776, 5746776, 4176056, 6157655, 9649426, 4575791, 4575791, 2830296, 2310082]⟩,
⟨67524,132175032481,16801938475,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 5770247, 5770247, 5770247, 4271550, 5770247, 5770247, 5770247, 4271550, 6182491, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨67524,132175032481,16801938475,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 69600652, 69600652, 69600652, 92990958, 69600652, 69600652, 69600652, 92990958, 65117175, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 5770247, 5770247, 5770247, 4271550, 5770247, 5770247, 5770247, 4271550, 6182491, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨52162,133061254731,22619769098,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139412254, 88675322, 88675322, 88675322, 139634400, 88675322, 88675322, 88675322, 139634400, 82963108, 62061264, 93344165, 93344165, 139857820, 165603660],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2787423, 4489534, 4489534, 4489534, 2782545, 4489534, 4489534, 4489534, 2782545, 4813969, 6496234, 4253709, 4253709, 2777638, 2311258]⟩,
⟨53724,136753329867,25038999075,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 151882533, 96607237, 96607237, 96607237, 154567944, 96607237, 96607237, 96607237, 154567944, 90384071, 68698559, 96032203, 96032203, 140658579, 167862570],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2539767, 4104613, 4104613, 4104613, 2495045, 4104613, 4104613, 4104613, 2495045, 4403224, 5852131, 4128923, 4128923, 2760053, 2273639]⟩,
⟨51492,134684867595,29416801000,0,0,0,0,[147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 147533166, 110960662, 110960662, 110960662, 147533166, 110960662, 110960662, 110960662, 147533166, 103812890, 65571913, 100896419, 100896419, 140281363, 167604504],[2612200, 2612200, 2612200, 2612200, 2612200, 2612200, 2612200, 2612200, 2612200, 2612200, 2612200, 3550525, 3550525, 3550525, 2612200, 3550525, 3550525, 3550525, 2612200, 3799995, 6135944, 3923289, 3923289, 2768337, 2277937]⟩,
⟨54930,136686395199,25002124289,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 151237347, 96486327, 96486327, 96486327, 154340304, 96486327, 96486327, 96486327, 154340304, 90270950, 68597383, 95991228, 95991228, 140646372, 167854219],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2550512, 4109725, 4109725, 4109725, 2498836, 4109725, 4109725, 4109725, 2498836, 4408938, 5861315, 4130655, 4130655, 2760321, 2273778]⟩,
⟨51440,133947951537,29012877775,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 109636347, 109636347, 109636347, 144102835, 109636347, 109636347, 109636347, 144102835, 102573883, 64047284, 99988319, 100447624, 140097424, 167478664],[2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 2684413, 3596574, 3596574, 3596574, 2684413, 3596574, 3596574, 3596574, 2684413, 3852374, 6292334, 3961678, 3942261, 2772376, 2280033]⟩,
⟨59598,136145333151,24703988635,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 149700765, 95508960, 95508960, 95508960, 152500200, 95508960, 95508960, 95508960, 152500200, 89356542, 67779539, 95660009, 95660009, 140547703, 167786716],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2576101, 4151043, 4151043, 4151043, 2529480, 4151043, 4151043, 4151043, 2529480, 4455125, 5935553, 4144657, 4144657, 2762487, 2274902]⟩,
⟨49350,133079007519,22634275524,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 146945235, 167039949, 139486968, 88722845, 88722845, 88722845, 167039949, 88722845, 88722845, 88722845, 146945235, 83007569, 80404006, 93360270, 93360270, 142070787, 168828710],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2621991, 2287339, 2785782, 4487133, 4487133, 4487133, 2287339, 4487133, 4487133, 4487133, 2621991, 4811325, 4966179, 4252896, 4252896, 2729039, 2257549]⟩,
⟨29424,164361501237,47563115723,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 223696514, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 99423126, 121058886, 121058886, 144365357, 170398504],[2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1667209, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3985572, 3239247, 3239247, 2678648, 2231406]⟩,
⟨50208,134915720787,24026562920,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 175634361, 175634361, 146663745, 93287745, 93287745, 93287745, 175634361, 93287745, 93287745, 93287745, 175634361, 87278412, 78061642, 94907264, 94907264, 141788192, 168635377],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2167900, 2167900, 2628173, 4256559, 4256559, 4256559, 2167900, 4256559, 4256559, 4256559, 2167900, 4560092, 5128217, 4176480, 4176480, 2735245, 2260769]⟩,
⟨47855,136492978515,24895579902,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 170456466, 180998603, 151143163, 96136949, 96136949, 96136949, 180998603, 96136949, 96136949, 96136949, 180998603, 89944078, 80445808, 95872828, 95872828, 142075830, 168832160],[2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2230441, 2103107, 2552080, 4124495, 4124495, 4124495, 2103107, 4124495, 4124495, 4124495, 2103107, 4425449, 4963692, 4135660, 4135660, 2728928, 2257492]⟩,
⟨60285,137236715319,25305264858,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 153255358, 97480444, 97480444, 97480444, 146945235, 97480444, 97480444, 97480444, 156211944, 91201028, 69429243, 96328123, 96328123, 140746732, 167922879],[2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2516904, 4067699, 4067699, 4067699, 2621991, 4067699, 4067699, 4067699, 2467666, 4361960, 5785806, 4116413, 4116413, 2758117, 2272635]⟩]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg mn ≤ 120004965977400789 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 ![5000000000000,1490000000000,0,0] 120004965977400789 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_0_0 120004965977400789 ≤ 122397109601820619 := by decide +kernel
end pk2_25_24_0_0_v

namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,289395358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43811301417,3113995775,118783397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061633072],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![0,362329796424,52395290033,2324174014],
![2878290742794,0,0,0],
![39887163713748,0,0,0],
![0,1147650875842,72216403811,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2813689682508,137237495322,25306353494,399762648]
  | some i => match i.val with
    | 1 => ![448875069630,131827305547,16881880094,401977130]
    | 3 => ![414177922056,132175901377,16803016804,437366930]
    | 4 => ![414177922056,132175901377,16803016804,437366930]
    | 5 => ![2515094967228,133062034734,22620791294,450773046]
    | 7 => ![2784077963508,136754109870,25040025494,404198046]
    | 9 => ![2479742455188,139670120021,32013877514,457755732]
    | 10 => ![2779977622508,136687175202,25003147606,404812188]
    | 12 => ![2344707642918,139670120021,32013877514,484427412]
    | 13 => ![2746833649508,136146113154,24705050894,409776666]
    | 15 => ![3258452787682,133079787522,22635285794,450454716]
    | 16 => ![4212146214138,180142057261,48875243894,361332198]
    | 17 => ![3297809790508,134916500790,24027580394,421059006]
    | 18 => ![3146348796078,134512772076,25184296006,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826525544,16880801675,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 80434564, 80434569, 132401847, 160657571],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 6137008, 6137008, 6137008, 4176056, 6137008, 6137008, 6137008, 4176056, 6575931, 9649426, 4964361, 4964361, 2941379, 2393629]⟩,
⟨67524,132175121374,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 5003683, 4970126, 2943647, 2394806]⟩,
⟨67524,132175121374,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 5003683, 4970126, 2943647, 2394806]⟩,
⟨52162,133061254731,22619769340,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 86811132, 86811137, 134799646, 162297988],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2935853, 4729916, 4729916, 4729916, 2782545, 4729916, 4729916, 4729916, 2782545, 5067385, 6496234, 4585098, 4585097, 2888721, 2366310]⟩,
⟨53724,136753329867,25038999362,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 89499170, 89499175, 135600405, 162845815],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2661993, 4306036, 4306036, 4306036, 2495045, 4306036, 4306036, 4306036, 2495045, 4611813, 5852131, 4447921, 4447921, 2871135, 2357187]⟩,
⟨51492,139669340018,32012858530,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 93977498, 97247899, 134694402, 162225987],[2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 3404045, 3404045, 3404045, 2825648, 3404045, 3404045, 3404045, 2825648, 3662021, 6593001, 4221719, 4077529, 2891032, 2367509]⟩,
⟨54930,136686395199,25002124188,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 89458195, 89458199, 135588198, 162837464],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2666168, 4312143, 4312143, 4312143, 2498836, 4312143, 4312143, 4312143, 2498836, 4618541, 5861315, 4449991, 4449990, 2871403, 2357326]⟩,
⟨51440,139669340018,32012851182,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 91609046, 97247899, 134292405, 161950967],[2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 3404045, 3404045, 3404045, 2990288, 3404045, 3404045, 3404045, 2990288, 3662021, 6984101, 4341350, 4077529, 2899860, 2372089]⟩,
⟨59598,136145333151,24703988906,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 89126976, 89126981, 135489529, 162769961],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2724532, 4361510, 4361510, 4361510, 2529480, 4361510, 4361510, 4361510, 2529480, 4672928, 5935553, 4466721, 4466720, 2873570, 2358450]⟩,
⟨49350,133079007519,22634275770,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 80404006, 86827237, 86827242, 137012613, 163811955],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2422132, 2422132, 2934212, 4727090, 4727090, 4727090, 2422132, 4727090, 4727090, 4727090, 2422132, 5064309, 4966179, 4584140, 4584139, 2840122, 2341097]⟩,
⟨29424,180141277258,48874319664,0,0,0,0,[202924353, 233852213, 233852213, 170456466, 233852213, 202924353, 170456466, 233852213, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 115982746, 115982751, 139851747, 165754304],[1838276, 1583573, 1583573, 2230441, 1583573, 1838276, 2230441, 1583573, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3381381, 3381380, 2777771, 2308750]⟩,
⟨50208,134915720787,24026563048,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 81375157, 88374231, 88374236, 137129778, 163892112],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2279003, 2279003, 2776603, 4473704, 4473704, 4473704, 2279003, 4473704, 4473704, 4473704, 2279003, 4796530, 4908417, 4504742, 4504742, 2837549, 2339762]⟩,
⟨47855,134511992073,25183288201,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 170456466, 174680700, 145867389, 92781227, 92781227, 92781227, 174680700, 92781227, 92781227, 92781227, 174680700, 86804520, 77637782, 89659471, 89659475, 136678881, 163583637],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2230441, 2179418, 2645662, 4282143, 4282143, 4282143, 2179418, 4282143, 4282143, 4282143, 2179418, 4585491, 5157538, 4439824, 4439824, 2847451, 2344899]⟩,
⟨60285,137236715319,25305265109,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 146496550, 93181415, 93181415, 93181415, 156211944, 93181415, 93181415, 93181415, 156211944, 87178929, 69429243, 89795090, 89795095, 135688558, 162906124],[2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2631845, 4261930, 4261930, 4261930, 2467666, 4261930, 4261930, 4261930, 2467666, 4565117, 5785806, 4432974, 4432974, 2869199, 2356183]⟩]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg mn ≤ 117132874571265421 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 ![5000000000000,1490000000000,0,0] 117132874571265421 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_24_0 117132874571265421 ≤ 119525018195685251 := by decide +kernel
end pk2_25_24_24_0_v

namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,289395358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43811301417,3113995775,118783397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061633072],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![0,412256039727,58275030658,1974461291],
![4207625037110,0,0,0],
![40256920647772,0,0,0],
![0,1072982023407,70851742686,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2813689682508,137237495322,25306353207,399762648]
  | some i => match i.val with
    | 1 => ![448875080662,131827707654,16881879807,401977012]
    | 3 => ![414177906062,132175812484,16803016804,437366520]
    | 4 => ![414177906062,132175812484,16803016804,437366520]
    | 5 => ![2515094967228,133062034734,22620791007,450773046]
    | 7 => ![2784077963508,136754109870,25040025229,404198046]
    | 9 => ![2479742455188,139670120021,32013877707,457755732]
    | 10 => ![2779977622508,136687175202,25003147707,404812188]
    | 12 => ![2344707642918,139670120021,32013877707,484427412]
    | 13 => ![2746833649508,136146113154,24705050697,409776666]
    | 15 => ![3524449007508,133079787522,22635285507,450454716]
    | 16 => ![3837733202208,180142057261,48875243614,361332198]
    | 17 => ![3297809790508,134916500790,24027580317,421059006]
    | 18 => ![3114359915508,136493758518,24896587707,406586736]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826927651,16880801388,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 6137008, 6137008, 6137008, 4176056, 6137008, 6137008, 6137008, 4176056, 6575931, 9649426, 4575791, 4575791, 2830296, 2310082]⟩,
⟨67524,132175032481,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨67524,132175032481,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨52162,133061254731,22619769053,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2935853, 4729916, 4729916, 4729916, 2782545, 4729916, 4729916, 4729916, 2782545, 5067385, 6496234, 4253709, 4253709, 2777638, 2282762]⟩,
⟨53724,136753329867,25038999097,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2661993, 4306036, 4306036, 4306036, 2495045, 4306036, 4306036, 4306036, 2495045, 4611813, 5852131, 4128923, 4128923, 2760053, 2273639]⟩,
⟨51492,139669340018,32012858723,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 3404045, 3404045, 3404045, 2825648, 3404045, 3404045, 3404045, 2825648, 3662021, 6593001, 4033651, 3801346, 2779949, 2283962]⟩,
⟨54930,136686395199,25002124289,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2666168, 4312143, 4312143, 4312143, 2498836, 4312143, 4312143, 4312143, 2498836, 4618541, 5861315, 4130655, 4130655, 2760321, 2273778]⟩,
⟨51440,139669340018,32012851375,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 96301182, 103780928, 139350579, 165603660],[2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 3404045, 3404045, 3404045, 2990288, 3404045, 3404045, 3404045, 2990288, 3662021, 6984101, 4117552, 3801346, 2788778, 2311258]⟩,
⟨59598,136145333151,24703988709,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 142276038, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2724532, 4361510, 4361510, 4361510, 2529480, 4361510, 4361510, 4361510, 2529480, 4672928, 5935553, 4144657, 4144657, 2762487, 2274902]⟩,
⟨49350,133079007519,22634275483,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 86967597, 93360270, 93360270, 142862654, 169370454],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2422132, 2422132, 2934212, 4727090, 4727090, 4727090, 2422132, 4727090, 4727090, 4727090, 2422132, 5064309, 4575791, 4252896, 4252896, 2711649, 2248527]⟩,
⟨29424,180141277258,48874319384,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 213065353, 202924353, 202924353, 170456466, 202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 118244535, 122515779, 143795298, 170008507],[2230441, 2230441, 2230441, 2230441, 2230441, 1754761, 1838276, 1838276, 2230441, 1838276, 1838276, 2621991, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4185324, 3318050, 3198454, 2691167, 2237901]⟩,
⟨50208,134915720787,24026562971,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 167540480, 167540480, 139904937, 88988717, 88988717, 88988717, 167540480, 88988717, 88988717, 88988717, 167540480, 83256313, 81375157, 94907264, 94907264, 142187952, 168908867],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2279003, 2279003, 2776603, 4473704, 4473704, 4473704, 2279003, 4473704, 4473704, 4473704, 2279003, 4796530, 4908417, 4176480, 4176480, 2726466, 2256214]⟩,
⟨47855,136492978515,24895579902,0,0,0,0,[153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 153682526, 172904722, 146945235, 144384355, 91837921, 91837921, 91837921, 172904722, 91837921, 91837921, 91837921, 172904722, 85921979, 76848439, 95872828, 95872828, 141641824, 168535242],[2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2509790, 2200870, 2621991, 2678231, 4329790, 4329790, 4329790, 2200870, 4329790, 4329790, 4329790, 2200870, 4637982, 5212143, 4135660, 4135660, 2738459, 2262437]⟩,
⟨60285,137236715319,25305264822,0,0,0,0,[156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 156211944, 146496550, 93181415, 93181415, 93181415, 146945235, 93181415, 93181415, 93181415, 156211944, 87178929, 69429243, 96328123, 96328123, 140746732, 167922879],[2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2467666, 2631845, 4261930, 4261930, 4261930, 2621991, 4261930, 4261930, 4261930, 2467666, 4565117, 5785806, 4116413, 4116413, 2758117, 2272635]⟩]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg mn ≤ 118930508927285679 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 ![5000000000000,1490000000000,0,0] 118930508927285679 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_24_8_0 118930508927285679 ≤ 121322652551705509 := by decide +kernel
end pk2_25_24_8_0_v

namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,289395358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43811301417,3113995775,118783397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061633072],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![0,362329796424,52395290033,2324174014],
![2878290742794,0,0,0],
![39887163713748,0,0,0],
![0,1147650875842,72216403811,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2657371485508,134685707418,23900427106,423176508]
  | some i => match i.val with
    | 1 => ![448875069630,131827305547,16881880094,401977130]
    | 3 => ![414177922056,132175901377,16803016804,437366930]
    | 4 => ![414177922056,132175901377,16803016804,437366930]
    | 5 => ![2515094967228,133062034734,22620791294,450773046]
    | 7 => ![2784077963508,136754109870,25040025494,404198046]
    | 9 => ![2479742455188,139670120021,32013877514,457755732]
    | 10 => ![2779977622508,136687175202,25003147606,404812188]
    | 12 => ![2344707642918,139670120021,32013877514,484427412]
    | 13 => ![2746833649508,136146113154,24705050894,409776516]
    | 15 => ![3305580549288,133079787522,22635285794,450454716]
    | 16 => ![3734349607800,180142057261,48875243894,361332198]
    | 17 => ![2786667497508,134916500790,24027580394,421059006]
    | 18 => ![2656892340992,134677888116,25160315506,423248274]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826525544,16880801675,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 80434564, 80434569, 132401847, 160657571],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 6137008, 6137008, 6137008, 4176056, 6137008, 6137008, 6137008, 4176056, 6575931, 9649426, 4964361, 4964361, 2941379, 2393629]⟩,
⟨67524,132175121374,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 5003683, 4970126, 2943647, 2394806]⟩,
⟨67524,132175121374,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 79861856, 80346943, 132298554, 160586905],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 5003683, 4970126, 2943647, 2394806]⟩,
⟨52162,133061254731,22619769340,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 86811132, 86811137, 134799646, 162297988],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2935853, 4729916, 4729916, 4729916, 2782545, 4729916, 4729916, 4729916, 2782545, 5067385, 6496234, 4585098, 4585097, 2888721, 2366310]⟩,
⟨53724,136753329867,25038999362,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 89499170, 89499175, 135600405, 162845815],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2661993, 4306036, 4306036, 4306036, 2495045, 4306036, 4306036, 4306036, 2495045, 4611813, 5852131, 4447921, 4447921, 2871135, 2357187]⟩,
⟨51492,139669340018,32012858530,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 93977498, 97247899, 134694402, 162225987],[2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 3404045, 3404045, 3404045, 2825648, 3404045, 3404045, 3404045, 2825648, 3662021, 6593001, 4221719, 4077529, 2891032, 2367509]⟩,
⟨54930,136686395199,25002124188,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 89458195, 89458199, 135588198, 162837464],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2666168, 4312143, 4312143, 4312143, 2498836, 4312143, 4312143, 4312143, 2498836, 4618541, 5861315, 4449991, 4449990, 2871403, 2357326]⟩,
⟨51440,139669340018,32012851182,0,0,0,0,[130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 130174742, 115173298, 115173298, 115173298, 130174742, 115173298, 115173298, 115173298, 130174742, 107754157, 57856868, 91609046, 97247899, 134292405, 161950967],[2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 2990288, 3404045, 3404045, 3404045, 2990288, 3404045, 3404045, 3404045, 2990288, 3662021, 6984101, 4341350, 4077529, 2899860, 2372089]⟩,
⟨59598,136145333151,24703988906,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 89126976, 89126981, 135489529, 162769961],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2699913, 4361510, 4361510, 4361510, 2529480, 4361510, 4361510, 4361510, 2529480, 4672928, 5935553, 4466721, 4466720, 2873570, 2358450]⟩,
⟨49350,133079007519,22634275770,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 81566907, 86827237, 86827242, 137152912, 163907938],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2422132, 2422132, 2934212, 4727090, 4727090, 4727090, 2422132, 4727090, 4727090, 4727090, 2422132, 5064309, 4897012, 4584140, 4584139, 2837040, 2339499]⟩,
⟨29424,180141277258,48874319664,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 207325649, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 207325649, 159476139, 92147006, 115982746, 115982751, 138429352, 164781195],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1802030, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1802030, 2413305, 4314178, 3381381, 3381380, 2809009, 2324956]⟩,
⟨50208,134915720787,24026563048,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 154711708, 154711708, 139904937, 88988717, 88988717, 88988717, 154711708, 88988717, 88988717, 88988717, 154711708, 83256313, 68762455, 88374231, 88374236, 135608114, 162851089],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2492650, 2492650, 2776603, 4473704, 4473704, 4473704, 2492650, 4473704, 4473704, 4473704, 2492650, 4796530, 5846331, 4504742, 4504742, 2870966, 2357099]⟩,
⟨47855,134677108113,25159307701,0,0,0,0,[147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 146945235, 147506791, 145743777, 92702602, 92702602, 92702602, 147506791, 92702602, 92702602, 92702602, 147506791, 86730960, 65560191, 89632826, 89632830, 135221775, 162586781],[2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2621991, 2612639, 2648377, 4286115, 4286115, 4286115, 2612639, 4286115, 4286115, 4286115, 2612639, 4589866, 6137008, 4441170, 4441170, 2879450, 2361501]⟩,
⟨54277,134684927415,23899370263,0,0,0,0,[147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 139249508, 88571821, 88571821, 88571821, 147533388, 88571821, 88571821, 88571821, 147533388, 82866272, 65572012, 88232950, 88232954, 135223201, 162587757],[2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2790997, 4494762, 4494762, 4494762, 2612196, 4494762, 4494762, 4494762, 2612196, 4819729, 6135935, 4511878, 4511878, 2879419, 2361485]⟩]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg mn ≤ 114597152924896065 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 ![5000000000000,1490000000000,0,0] 114597152924896065 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_24_0 114597152924896065 ≤ 116922070017354141 := by decide +kernel
end pk2_25_25_24_0_v

namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1260775250148,0,0,289395358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,43811301417,3113995775,118783397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1061633072],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![0,412256039727,58275030658,1974461291],
![4207625037110,0,0,0],
![40256920647772,0,0,0],
![0,1072982023407,70851742686,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2657371485508,134685707418,23900427207,423176508]
  | some i => match i.val with
    | 1 => ![448875080662,131827707654,16881879807,401977012]
    | 3 => ![414177906062,132175812484,16803016804,437366520]
    | 4 => ![414177906062,132175812484,16803016804,437366520]
    | 5 => ![2515094967228,133062034734,22620791007,450773046]
    | 7 => ![2784077963508,136754109870,25040025229,404198046]
    | 9 => ![2479742455188,139670120021,32013877707,457755732]
    | 10 => ![2779977622508,136687175202,25003147707,404812188]
    | 12 => ![2365726323508,139256044807,31762534069,480275838]
    | 13 => ![2746833649508,136146113154,24705050697,409776516]
    | 15 => ![3258452787682,133079787522,22635285507,450454716]
    | 16 => ![4667513210508,180142057261,48875243614,361332198]
    | 17 => ![2786667497508,134916500790,24027580317,421059006]
    | 18 => ![2656892340992,134677888116,25160315607,423248274]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131826927651,16880801388,140361184,2766584,103142248,3828346,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 65560191, 65560191, 65560191, 94917294, 65560191, 65560191, 65560191, 94917294, 61336986, 42186504, 86967597, 86967597, 137460021, 165674326],[4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 4176056, 6137008, 6137008, 6137008, 4176056, 6137008, 6137008, 6137008, 4176056, 6575931, 9649426, 4575791, 4575791, 2830296, 2310082]⟩,
⟨67524,132175032481,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨67524,132175032481,16801938385,129511539,3004853,95169554,4165391,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 65301624, 65301624, 65301624, 92990958, 65301624, 65301624, 65301624, 92990958, 61095075, 41330334, 86457644, 86879971, 137356728, 165603660],[4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 4271550, 6163554, 6163554, 6163554, 4271550, 6163554, 6163554, 6163554, 4271550, 6603822, 9857192, 4606122, 4581003, 2832564, 2311258]⟩,
⟨52162,133061254731,22619769053,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 132653446, 84376293, 84376293, 84376293, 139634400, 84376293, 84376293, 84376293, 139634400, 78941008, 62061264, 93344165, 93344165, 139857820, 167314743],[2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2782545, 2935853, 4729916, 4729916, 4729916, 2782545, 4729916, 4729916, 4729916, 2782545, 5067385, 6496234, 4253709, 4253709, 2777638, 2282762]⟩,
⟨53724,136753329867,25038999097,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 145123725, 92308209, 92308209, 92308209, 154567944, 92308209, 92308209, 92308209, 154567944, 86361972, 68698559, 96032203, 96032203, 140658579, 167862570],[2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2495045, 2661993, 4306036, 4306036, 4306036, 2495045, 4306036, 4306036, 4306036, 2495045, 4611813, 5852131, 4128923, 4128923, 2760053, 2273639]⟩,
⟨51492,139669340018,32012858723,0,0,0,0,[137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 137671685, 115173298, 115173298, 115173298, 137671685, 115173298, 115173298, 115173298, 137671685, 107754157, 61188925, 98285823, 103780928, 139752576, 167242742],[2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 2825648, 3404045, 3404045, 3404045, 2825648, 3404045, 3404045, 3404045, 2825648, 3662021, 6593001, 4033651, 3801346, 2779949, 2283962]⟩,
⟨54930,136686395199,25002124289,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 144933634, 92187298, 92187298, 92187298, 154340304, 92187298, 92187298, 92187298, 154340304, 86248850, 68597383, 95991228, 95991228, 140646372, 167854219],[2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2498836, 2666168, 4312143, 4312143, 4312143, 2498836, 4312143, 4312143, 4312143, 2498836, 4618541, 5861315, 4130655, 4130655, 2760321, 2273778]⟩,
⟨51440,139255264804,31761507737,0,0,0,0,[131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 131341665, 114349221, 114349221, 114349221, 131341665, 114349221, 114349221, 114349221, 131341665, 106983165, 58375513, 96610098, 103501657, 139413151, 167010530],[2964661, 2964661, 2964661, 2964661, 2964661, 2964661, 2964661, 2964661, 2964661, 2964661, 2964661, 3432700, 3432700, 3432700, 2964661, 3432700, 3432700, 3432700, 2964661, 3688829, 6917374, 4104492, 3813152, 2787403, 2287829]⟩,
⟨59598,136145333151,24703988709,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 143397052, 91209931, 91209931, 91209931, 152500200, 91209931, 91209931, 91209931, 152500200, 85334443, 67779539, 95660009, 95660009, 140547703, 167786716],[2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2529480, 2699913, 4361510, 4361510, 4361510, 2529480, 4361510, 4361510, 4361510, 2529480, 4672928, 5935553, 4144657, 4144657, 2762487, 2274902]⟩,
⟨49350,133079007519,22634275483,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 158946068, 158946068, 132728160, 84423816, 84423816, 84423816, 158946068, 84423816, 84423816, 84423816, 158946068, 78985470, 80404006, 93360270, 93360270, 142070787, 168828710],[2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2780580, 2422132, 2422132, 2934212, 4727090, 4727090, 4727090, 2422132, 4727090, 4727090, 4727090, 2422132, 5064309, 4966179, 4252896, 4252896, 2729039, 2257549]⟩,
⟨29424,180141277258,48874319384,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 115173298, 122515779, 122515779, 146265543, 171698487],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1445062, 1445062, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3404045, 3198454, 3198454, 2636918, 2215439]⟩,
⟨50208,134915720787,24026562971,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 154711708, 154711708, 139904937, 88988717, 88988717, 88988717, 154711708, 88988717, 88988717, 88988717, 154711708, 83256313, 68762455, 94907264, 94907264, 140666288, 167867844],[2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2599125, 2492650, 2492650, 2776603, 4473704, 4473704, 4473704, 2492650, 4473704, 4473704, 4473704, 2492650, 4796530, 5846331, 4176480, 4176480, 2759883, 2273551]⟩,
⟨47855,134677108113,25159307802,0,0,0,0,[147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 147506791, 145743777, 92702602, 92702602, 92702602, 147506791, 92702602, 92702602, 92702602, 147506791, 86730960, 65560191, 96165859, 96165859, 140279949, 167603536],[2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2612639, 2648377, 4286115, 4286115, 4286115, 2612639, 4286115, 4286115, 4286115, 2612639, 4589866, 6137008, 4123273, 4123273, 2768368, 2277953]⟩,
⟨54277,134684927415,23899370364,0,0,0,0,[147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 147533388, 139249508, 88571821, 88571821, 88571821, 147533388, 88571821, 88571821, 88571821, 147533388, 82866272, 65572012, 94765983, 94765983, 140281375, 167604512],[2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2612196, 2790997, 4494762, 4494762, 4494762, 2612196, 4494762, 4494762, 4494762, 2612196, 4819729, 6135935, 4182452, 4182452, 2768336, 2277937]⟩]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg mn ≤ 116394787306651435 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 ![5000000000000,1490000000000,0,0] 116394787306651435 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_25_25_8_0 116394787306651435 ≤ 118719704399109511 := by decide +kernel
end pk2_25_25_8_0_v

namespace pk2_28_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,110793512758,1275895400,167281394],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1018312659],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,232758220],
![0,0,0,0],
![0,413442846786,69650321232,1541906121],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,993545364170,63180968585,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504747352,127553187128,24831654421,407668086]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007178,401977638]
    | 3 => ![414177910492,123960617939,18662007178,437366520]
    | 4 => ![414177910492,123960617939,18662007178,437366520]
    | 5 => ![1829428115042,119847224912,20430687512,539177112]
    | 7 => ![2008419219042,122981401440,22429622360,454971163]
    | 9 => ![1822894511130,121185323829,25785619169,503865954]
    | 10 => ![2006541144042,122945750136,22408647906,455559012]
    | 12 => ![1703874014042,120107394579,25924650632,541083834]
    | 13 => ![2010515848512,123021217344,22453038478,454456926]
    | 15 => ![3306189580062,119729063193,20328747792,543486312]
    | 16 => ![4135969578012,169860786526,52371685622,361332198]
    | 17 => ![2992905163030,121406823404,21503509184,493823412]
    | 18 => ![2992905163030,125320071630,23822787530,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928759,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 99759884, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4130335, 3971335, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928759,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 99759884, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3971335, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928759,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 99759884, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3971335, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665558,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 101725084, 101725084, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2906476, 2906476, 3518227, 5642503, 5642503, 5642503, 2906476, 5642503, 5642503, 5642503, 2879939, 5989520, 6932468, 3888257, 3888257, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596228,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 103946123, 103946123, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2635497, 2635497, 3207483, 5151648, 5151648, 5151648, 2635497, 5151648, 5151648, 5151648, 2612109, 5471531, 6433234, 3794432, 3794432, 2683430, 2216621]⟩,
⟨51492,121184543826,25784600185,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 162307884, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 107675008, 143595304, 171222781],[3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 2366145, 2366145, 2785666, 4486964, 4486964, 4486964, 2366145, 4486964, 4486964, 4486964, 2366145, 4775424, 6953209, 3826594, 3664773, 2695559, 2221185]⟩,
⟨54930,122944970133,22407624488,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 103922818, 103922818, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2638340, 2638340, 3210510, 5156406, 5156406, 5156406, 2638340, 5156406, 5156406, 5156406, 2614265, 5476652, 6437992, 3795348, 3795348, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105402705, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2769927, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4750058, 7333633, 3888383, 3743784, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976490,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 103972141, 103972141, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2632322, 2632322, 3204103, 5146337, 5146337, 5146337, 2632322, 5146337, 5146337, 5146337, 2609702, 5465812, 6427922, 3793527, 3793527, 2683293, 2216570]⟩,
⟨49350,119728283190,20327737768,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 94698049, 101611818, 101611818, 148011056, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2920295, 2920295, 3536498, 5669111, 5669111, 5669111, 2920295, 5669111, 5669111, 5669111, 2893758, 6017905, 4185324, 3893045, 3893045, 2604241, 2214063]⟩,
⟨29424,169860006523,52370761392,0,0,0,0,[170456466, 202924353, 170456466, 250671240, 202924353, 202924353, 202924353, 250671240, 202924353, 202924353, 170456466, 175893620, 175893620, 175893620, 202924353, 175893620, 175893620, 175893620, 202924353, 165163522, 115173298, 131588693, 137215082, 150481301, 175933728],[2230441, 1838276, 2230441, 1445062, 1838276, 1838276, 1838276, 1445062, 1838276, 1838276, 2230441, 2164768, 2164768, 2164768, 1838276, 2164768, 2164768, 2164768, 1838276, 2318588, 3404045, 2959236, 2835675, 2563103, 2164284]⟩,
⟨50208,121406043401,21502491838,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 86967597, 102917108, 102917108, 147078412, 173117729],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2761042, 2761042, 3341150, 5362484, 5362484, 5362484, 2761042, 5362484, 5362484, 5362484, 2734505, 5697686, 4575791, 3837864, 3837864, 2619773, 2198297]⟩,
⟨47855,125319291627,23821779725,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 154930051, 154930051, 129374578, 82290675, 82290675, 82290675, 154930051, 82290675, 82290675, 82290675, 156138409, 77590215, 86967597, 105494084, 105494084, 147078412, 173605695],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2489014, 2489014, 3007860, 4853964, 4853964, 4853964, 2489014, 4853964, 4853964, 4853964, 2468890, 5160829, 4575791, 3740607, 3740607, 2619773, 2192403]⟩,
⟨67749,127552407125,24830526850,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 146945235, 161157624, 134574923, 85598436, 85598436, 85598436, 161157624, 85598436, 85598436, 85598436, 162365982, 80684899, 67982244, 106615047, 106615047, 144787916, 172038688],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2621991, 2385302, 2893656, 4657226, 4657226, 4657226, 2385302, 4657226, 4657226, 4657226, 2365178, 4949472, 5917153, 3701629, 3701629, 2669368, 2211330]⟩]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg mn ≤ 117021426115090517 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 ![5000000000000,1490000000000,0,0] 117021426115090517 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_0_0_0 117021426115090517 ≤ 119497088187340329 := by decide +kernel
end pk2_28_0_0_0_v

namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,97069901069,0,223663533],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1138483776],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8223871583,0,275253648],
![0,0,0,0],
![291506255276,440208982193,66664212176,1545752939],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,993225298298,66845924513,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741231963008,118010609730,24692160256,435669624]
  | some i => match i.val with
    | 1 => ![448875101376,120456462879,19454810056,401976920]
    | 3 => ![414177904920,120456480839,19454810056,437366520]
    | 4 => ![414177904920,120456480839,19454810056,437366520]
    | 5 => ![1414063684848,110457386022,19735529611,555681610]
    | 7 => ![1541862389670,112729650366,20639716943,495970210]
    | 9 => ![1387899990858,109523866098,22462049356,567906310]
    | 10 => ![1541110221408,112713796908,20629647063,496322110]
    | 12 => ![1327238383878,108655803312,22005231396,598705210]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![3291089127468,110457386022,19735529611,536371119]
    | 16 => ![3406038602878,142783882428,51989244423,361332198]
    | 17 => ![2845351001598,111364305984,19772799906,532545310]
    | 18 => ![2707606831938,118945588740,23769990606,425535228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120455682876,19453731637,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100282461, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 89795764, 95687711, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3949244, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4432940, 4143486, 2733810, 2238701]⟩,
⟨67524,120455700836,19453731637,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100282461, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95687711, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3949244, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4454462, 4143486, 2736079, 2238701]⟩,
⟨67524,120455700836,19453731637,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100282461, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95687711, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3949244, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4454462, 4143486, 2736079, 2238701]⟩,
⟨52162,110456606019,19734507657,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 121824180, 121824180, 101729469, 64706581, 64706581, 64706581, 121824180, 64706581, 64706581, 64706581, 121824180, 60538365, 50523811, 95432930, 95999621, 143220101, 170272416],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3217819, 3217819, 3888071, 6224646, 6224646, 6224646, 3217819, 6224646, 6224646, 6224646, 3217819, 6668008, 8026369, 4154257, 4130300, 2703799, 2233506]⟩,
⟨53724,112728870363,20638690811,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 97002323, 97004274, 143600556, 171226374],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945393, 5945393, 5945393, 3061538, 5945393, 5945393, 5945393, 3061538, 6367830, 7545293, 4087911, 4087829, 2695444, 2221142]⟩,
⟨51492,109523086095,22461030372,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 95111635, 99029088, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2804063, 2804063, 3386954, 5445316, 5445316, 5445316, 2804063, 5445316, 5445316, 5445316, 2804063, 5833672, 8132080, 4167840, 4002230, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623645,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 96993085, 96993085, 143598317, 171224842],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948390, 5948390, 5948390, 3063279, 5948390, 5948390, 5948390, 3063279, 6371001, 7547942, 4088302, 4088302, 2695493, 2221160]⟩,
⟨51440,108655023309,22004205064,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 94366698, 98521512, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2865990, 2865990, 3464699, 5564551, 5564551, 5564551, 2865990, 5564551, 5564551, 5564551, 2865990, 5960869, 8391225, 4202061, 4023688, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 97249242, 97303338, 143660415, 171267325],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865289, 5865289, 5865289, 3015017, 5865289, 5865289, 5865289, 3015017, 6283063, 7474469, 4077473, 4075186, 2694129, 2220647]⟩,
⟨49350,110456606019,19734519587,0,0,0,0,[118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 118498905, 121824180, 121824180, 101729469, 64706581, 64706581, 64706581, 121824180, 64706581, 64706581, 64706581, 121824180, 60538365, 96840385, 95999621, 95999621, 148807983, 170272416],[3310927, 3310927, 3310927, 3310927, 3310927, 3310927, 3310927, 3310927, 3217819, 3217819, 3888071, 6224646, 6224646, 6224646, 3217819, 6224646, 6224646, 6224646, 3217819, 6668008, 4094757, 4130300, 4130300, 2590970, 2233506]⟩,
⟨29424,142783102425,51988320193,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 170456466, 170456466, 170456466, 250671240, 159476141, 99676825, 119894751, 131837082, 149150186, 175023067],[1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1445062, 2230441, 1838276, 2230441, 2230441, 2621991, 2230441, 2230441, 2230441, 2230441, 1445062, 2413305, 3974847, 3271843, 2953781, 2585271, 2175283]⟩,
⟨50208,111363525981,19771782560,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 85841569, 96041033, 96041033, 147481026, 170313827],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212100, 6212100, 6212100, 3211377, 6212100, 6212100, 6212100, 3211377, 6654827, 4642765, 4128550, 4128550, 2613068, 2232816]⟩,
⟨47855,118944808737,23768982801,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934322, 77934322, 77934322, 146728261, 77934322, 77934322, 77934322, 146728261, 72914013, 82442661, 100482356, 100482356, 147070963, 173600599],[2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 3198177, 5137024, 5137024, 5137024, 2626756, 5137024, 5137024, 5137024, 2626756, 5503588, 4844924, 3940793, 3940793, 2619897, 2192464]⟩,
⟨67749,118009829727,24691032685,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 152420664, 152420664, 127279111, 80957828, 80957828, 80957828, 152420664, 80957828, 80957828, 80957828, 152420664, 75742753, 58596861, 99450618, 101506989, 144194077, 171632422],[2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2530805, 2530805, 3065079, 4933239, 4933239, 4933239, 2530805, 4933239, 4933239, 4933239, 2530805, 5288631, 6891854, 3984410, 3897477, 2682409, 2216237]⟩]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg mn ≤ 110810035593595809 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 ![5000000000000,1490000000000,0,0] 110810035593595809 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_0_0 110810035593595809 ≤ 113285697665845621 := by decide +kernel
end pk2_28_12_0_0_v

namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,461944266913,66848281039,1312866152],
![5811716591799,0,0,0],
![40342852998569,0,0,0],
![0,992729227035,68785862664,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134322700,107735629565,26694994310,473265450]
  | some i => match i.val with
    | 1 => ![448875089306,129843281685,17330802893,401976891]
    | 3 => ![414177933671,119922742792,19575577493,437366799]
    | 4 => ![414177933671,129843281685,17330802893,437366799]
    | 5 => ![1000409411010,98385433008,17553644497,600726564]
    | 7 => ![1080879674700,100361252442,18627935093,552504510]
    | 9 => ![982779510570,97573249946,18639871970,611291394]
    | 10 => ![1081006504319,100364851066,18630121193,552428698]
    | 12 => ![948615112200,96815409153,18042786593,635436036]
    | 13 => ![1112524087000,101463003874,20130705178,537702898]
    | 15 => ![3019004794950,98385433008,17553644497,594170698]
    | 16 => ![3019004794950,140419341326,51989239493,297801468]
    | 17 => ![2661524334300,99041368858,17827551712,580335074]
    | 18 => ![2366695698000,111932185584,25870467862,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129842501682,17329724474,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 46970332, 36900977, 89733342, 93532224, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4456264, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8650342, 11063389, 4436093, 4244210, 2733810, 2238701]⟩,
⟨67524,119921962789,19574499074,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4457615, 4129167, 2736079, 2238701]⟩,
⟨67524,129842501682,17329724474,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4457615, 4244210, 2736079, 2238701]⟩,
⟨52162,98384653005,17552622543,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4235317, 4231704, 2712648, 2234577]⟩,
⟨53724,100360472439,18626908961,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4185403, 4173680, 2707387, 2225636]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4246252, 4173119, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097775,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4185324, 4173577, 2707379, 2225633]⟩,
⟨51440,96814629150,18041760261,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4267443, 4204252, 2716034, 2228889]⟩,
⟨59598,101462223871,20129643190,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95085090, 96643226, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4168962, 4103092, 2705318, 2224857]⟩,
⟨49350,98384653005,17552634473,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 94698049, 93779825, 93779825, 148826479, 170208107],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 4185324, 4231704, 4231704, 2590662, 2234577]⟩,
⟨29424,140418561323,51988315263,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 207962177, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 118497024, 132041598, 148826479, 174801607],[1838276, 1838276, 1838276, 1838276, 1796788, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4185324, 3310980, 2949290, 2590662, 2177958]⟩,
⟨50208,99040588855,17826534366,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 85877036, 94084167, 94084167, 147762264, 170512448],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 4640655, 4216331, 4216331, 2608385, 2229765]⟩,
⟨47855,111931405581,25869460057,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159694186, 159694186, 133352877, 84821149, 84821149, 84821149, 159694186, 84821149, 84821149, 84821149, 159694186, 79357208, 78601985, 103020740, 103020740, 146884562, 173473076],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2409673, 2409673, 2920493, 4703457, 4703457, 4703457, 2409673, 4703457, 4703457, 4703457, 2409673, 5038593, 5090837, 3833483, 3833483, 2623324, 2194005]⟩,
⟨67749,107734849562,26693866739,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 137603014, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 96811810, 103936881, 143569504, 171205130],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2529234, 2529234, 2827156, 4718953, 4718953, 4718953, 2529234, 4718953, 4718953, 4718953, 2529234, 4938538, 7931753, 4095965, 3794753, 2696126, 2221398]⟩]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg mn ≤ 105304130766145045 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 ![5000000000000,1490000000000,0,0] 105304130766145045 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_12_12_0 105304130766145045 ≤ 107779792838394857 := by decide +kernel
end pk2_28_12_12_0_v

namespace pk2_28_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,109616585692,1542205147,159824649],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1004568860],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,229785270],
![0,0,0,0],
![0,359513862062,63161605825,1829130706],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1068962285396,65748523492,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504747352,127553187128,24831654393,407668086]
  | some i => match i.val with
    | 1 => ![448875073000,125137133478,18395697346,401976846]
    | 3 => ![414177910492,125137133478,18395697346,437366520]
    | 4 => ![414177910492,125137133478,18395697346,437366520]
    | 5 => ![1829428115042,119847224912,20430687509,539177121]
    | 7 => ![2008419219042,122981401440,22429622446,454971130]
    | 9 => ![1833094412042,121368159757,25636544629,500676498]
    | 10 => ![2006541144042,122945750136,22408647946,455559021]
    | 12 => ![1703874014042,120107474118,25724613410,541083834]
    | 13 => ![2010515848512,123021217344,22453038199,454456926]
    | 15 => ![2726909090052,119729059189,20328747946,543486321]
    | 16 => ![3991689178902,152458547167,50447043824,361332198]
    | 17 => ![2992905163030,121406823404,21503509167,493823421]
    | 18 => ![2726909090052,125320071630,23822787513,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136353475,18394618927,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4364990, 4293812, 2830296, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665555,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2870374, 2870374, 3470495, 5572993, 5572993, 5572993, 2870374, 5572993, 5572993, 5572993, 2843837, 5915369, 6932468, 4180536, 4180536, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596314,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2604856, 2604856, 3169046, 5091247, 5091247, 5091247, 2604856, 5091247, 5091247, 5091247, 2584732, 5406498, 6433234, 4086642, 4086642, 2779916, 2283944]⟩,
⟨51492,121367379754,25635525645,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 2354435, 2354435, 2772395, 4467549, 4467549, 4467549, 2354435, 4467549, 4467549, 4467549, 2354435, 4754035, 6920828, 4024032, 4024032, 2791378, 2289891]⟩,
⟨54930,122944970133,22407624528,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2607012, 2607012, 3172073, 5096004, 5096004, 5096004, 2607012, 5096004, 5096004, 5096004, 2586888, 5411620, 6437992, 4087627, 4087627, 2780039, 2284008]⟩,
⟨51440,120106694115,25723587078,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2762425, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4737967, 7333633, 4148122, 4148122, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976211,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2602449, 2602449, 3165667, 5085936, 5085936, 5085936, 2602449, 5085936, 5085936, 5085936, 2582325, 5400780, 6427922, 4085542, 4085542, 2779779, 2283873]⟩,
⟨49350,119728279186,20327737922,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 80404006, 94698049, 94698049, 141893039, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2884193, 2884193, 3488766, 5599601, 5599601, 5599601, 2884193, 5599601, 5599601, 5599601, 2857657, 5943753, 4966179, 4185324, 4185324, 2732943, 2275489]⟩,
⟨29424,152457767164,50446119594,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 213999208, 202924353, 213999208, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160076614, 111613107, 128162822, 128162822, 145658274, 171283033],[2230441, 2230441, 1838276, 1838276, 2230441, 1747070, 1838276, 1747070, 2230441, 1445062, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2403305, 3527839, 3040335, 3040335, 2650254, 2220457]⟩,
⟨50208,121406043401,21502491821,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 86967597, 96003339, 96003339, 142684906, 169056784],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2724941, 2724941, 3302713, 5301299, 5301299, 5301299, 2724941, 5301299, 5301299, 5301299, 2698404, 5632653, 4575791, 4130143, 4130143, 2715552, 2253751]⟩,
⟨47855,125319291627,23821779708,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156573938, 156573938, 130747309, 83163822, 83163822, 83163822, 156573938, 83163822, 83163822, 83163822, 157782297, 78407116, 80404006, 98580315, 98580315, 141893039, 168707106],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2461637, 2461637, 2977714, 4802031, 4802031, 4802031, 2461637, 4802031, 4802031, 4802031, 2441514, 5104318, 4966179, 4021202, 4021202, 2732943, 2259574]⟩,
⟨67749,127552407125,24830526822,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 162801511, 162801511, 135947653, 86471582, 86471582, 86471582, 146945235, 86471582, 86471582, 86471582, 164009870, 81501800, 67982244, 99701278, 99701278, 140394410, 167681843],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2357925, 2357925, 2863509, 4605293, 4605293, 4605293, 2621991, 4605293, 4605293, 4605293, 2337801, 4900884, 5917153, 3973813, 3973813, 2765854, 2276649]⟩]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg mn ≤ 115374186370198387 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 ![5000000000000,1490000000000,0,0] 115374186370198387 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_16_0_0 115374186370198387 ≤ 117849848442448199 := by decide +kernel
end pk2_28_16_0_0_v

namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,2858917077,137672708],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3385124821],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9644218844,0,0],
![0,0,0,0],
![126087144490,308221995872,57633655289,0],
![3297263475020,0,0,0],
![39505134318316,0,0,0],
![0,1145475456126,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134322700,113104534643,25648468248,473265450]
  | some i => match i.val with
    | 1 => ![448875089306,129476848491,17413717936,401976795]
    | 3 => ![414177904920,119583528405,19652333836,437366520]
    | 4 => ![414177904920,129476848491,17413717936,437366520]
    | 5 => ![1000409411010,98180444877,17726631736,600726564]
    | 7 => ![1080879674700,100361252442,18627934936,552504777]
    | 9 => ![982779510570,97573249946,18639872148,611291394]
    | 10 => ![1081006480536,100364851066,18630121139,552428439]
    | 12 => ![948615112200,96815450422,18042786436,635436036]
    | 13 => ![1112524087000,101463003874,20130705436,537029946]
    | 15 => ![2262466307968,98180444877,17726631736,598493877]
    | 16 => ![3801047279160,137816908373,50828126836,297801468]
    | 17 => ![2528462396834,99041368858,17827551948,592932777]
    | 18 => ![2262466307968,111932185584,25982735448,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129476068488,17412639517,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125139661, 125139661, 104498067, 58283834, 58283834, 58283834, 125139661, 58283834, 58283834, 58283834, 125139661, 58283834, 41274909, 86562480, 86562485, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3124984, 3124984, 3775240, 6929169, 6929169, 6929169, 3124984, 6929169, 6929169, 6929169, 3124984, 6929169, 9870641, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,119582748402,19651255417,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 138958277, 138958277, 116037324, 56976283, 56976283, 56976283, 138958277, 56976283, 56976283, 56976283, 138958277, 56976283, 40418738, 86562480, 89049836, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2797393, 2797393, 3379852, 7097392, 7097392, 7097392, 2797393, 7097392, 7097392, 7097392, 2797393, 7097392, 10081600, 4599887, 4470617, 2943647, 2394806]⟩,
⟨67524,129476068488,17412639517,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125139661, 125139661, 104498067, 56976283, 56976283, 56976283, 125139661, 56976283, 56976283, 56976283, 125139661, 56976283, 40418738, 86562480, 86562485, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3124984, 3124984, 3775240, 7097392, 7097392, 7097392, 3124984, 7097392, 7097392, 7097392, 3124984, 7097392, 10081600, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,98179664874,17725609782,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127071228, 127071228, 106111025, 67493514, 67493514, 67493514, 127071228, 67493514, 67493514, 67493514, 127071228, 63145772, 49262099, 86910162, 86910167, 133365465, 160934587],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3070900, 3070900, 3719155, 5961516, 5961516, 5961516, 3070900, 5961516, 5961516, 5961516, 3070900, 6384890, 8238745, 4579208, 4579207, 2920217, 2389016]⟩,
⟨53724,100360472439,18626908804,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 87911610, 87911615, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2936262, 2936262, 3557610, 5699856, 5699856, 5699856, 2936262, 5699856, 5699856, 5699856, 2936262, 6105209, 7912299, 4528109, 4528109, 2914956, 2379921]⟩,
⟨51492,97572469943,18638853164,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 87924874, 87924878, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2934644, 2934644, 3555470, 5750557, 5750557, 5750557, 2934644, 5750557, 5750557, 5750557, 2934644, 6101885, 8314059, 4527439, 4527439, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097721,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 87914039, 87914044, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2935966, 2935966, 3557218, 5699285, 5699285, 5699285, 2935966, 5699285, 5699285, 5699285, 2935966, 6104600, 7911806, 4527986, 4527986, 2914947, 2379917]⟩,
⟨51440,96814670419,18041760104,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 86967597, 87261450, 133211274, 161211328],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3016256, 3016256, 3662489, 5867424, 5867424, 5867424, 3016256, 5867424, 5867424, 5867424, 3016256, 6285323, 8460008, 4575791, 4560949, 2923603, 2384407]⟩,
⟨59598,101462223871,20129643448,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 89581355, 89581360, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2732544, 2732544, 3310808, 5360856, 5360856, 5360856, 2732544, 5360856, 5360856, 5360856, 2732544, 5694154, 7789262, 4443770, 4443769, 2912887, 2378848]⟩,
⟨49350,98179664874,17725621712,0,0,0,0,[106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 106823042, 127071228, 127071228, 106111025, 67493514, 67493514, 67493514, 127071228, 67493514, 67493514, 67493514, 127071228, 63145772, 80404006, 86910162, 86910167, 137122593, 160934587],[3694397, 3694397, 3694397, 3694397, 3694397, 3694397, 3694397, 3694397, 3070900, 3070900, 3719155, 5961516, 5961516, 5961516, 3070900, 5961516, 5961516, 5961516, 3070900, 6384890, 4966179, 4579208, 4579207, 2837706, 2389016]⟩,
⟨29424,137816128370,50827202606,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 170456466, 176023006, 176023006, 250671240, 170456466, 176023006, 176023006, 202924353, 164684101, 118369284, 123689601, 123689606, 141702930, 167020762],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1445062, 2230441, 2163205, 2163205, 1445062, 2230441, 2163205, 2163205, 1838276, 2326573, 3314557, 3165587, 3165586, 2737118, 2287658]⟩,
⟨50208,99040588855,17826534602,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 86967597, 87022296, 87022300, 137914460, 161046721],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3053457, 3053457, 3701066, 5931481, 5931481, 5931481, 3053457, 5931481, 5931481, 5931481, 3053457, 6353107, 4575791, 4573029, 4573028, 2820316, 2387149]⟩,
⟨47855,111931405581,25981727643,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 178034831, 178034831, 148668261, 94562706, 94562706, 94562706, 178034831, 94562706, 94562706, 94562706, 178034831, 88471243, 80404006, 96083611, 96083615, 137122593, 163887196],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2138905, 2138905, 2593296, 4192160, 4192160, 4192160, 2138905, 4192160, 4192160, 4192160, 2138905, 4499842, 4966179, 4126750, 4126749, 2837706, 2339844]⟩,
⟨67749,113103754640,25647340677,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 170456466, 170456466, 146945235, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 170456466, 80005789, 55498217, 95712203, 95712207, 134117824, 161831530],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2230441, 2230441, 2621991, 4993726, 4993726, 4993726, 2230441, 4993726, 4993726, 4993726, 2230441, 4993726, 7287552, 4142451, 4142451, 2903694, 2374079]⟩]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg mn ≤ 103890541486955389 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 ![5000000000000,1490000000000,0,0] 103890541486955389 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_20_0 103890541486955389 ≤ 106366203559205201 := by decide +kernel
end pk2_28_20_20_0_v

namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,2858917077,137672708],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3037256728],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9474503906,0,0],
![0,0,0,0],
![126087144490,357833858866,64672548624,0],
![4528528526286,0,0,0],
![39972960495390,0,0,0],
![0,1071290698938,64071035350,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134326720,106648461434,26906909467,473265450]
  | some i => match i.val with
    | 1 => ![448875089306,129355017789,17441285139,401976795]
    | 3 => ![414177903360,119470747337,19677853057,437366520]
    | 4 => ![414177904920,129355017789,17441285139,437366520]
    | 5 => ![1000409411010,98494522604,17696847339,600726564]
    | 7 => ![1080879674700,100361252442,18627934741,552504870]
    | 9 => ![982779510570,97573249946,18639871915,611291394]
    | 10 => ![1081006480536,100364851066,18630121239,552428439]
    | 12 => ![948615112200,96815361529,18042786299,635436036]
    | 13 => ![1112524087000,101463003874,20130705103,537029946]
    | 15 => ![2262466307968,98494522604,17696847339,591866370]
    | 16 => ![3979745688690,139346046485,52882053199,297801468]
    | 17 => ![2528462396834,99041368858,17827551764,586341270]
    | 18 => ![2262466307968,111932185584,25847734251,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129354237786,17440206720,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125309829, 125309829, 104640167, 58283834, 58283834, 58283834, 125309829, 58283834, 58283834, 58283834, 125309829, 58283834, 41274909, 91141026, 94414091, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3120220, 3120220, 3770299, 6929169, 6929169, 6929169, 3120220, 6929169, 6929169, 6929169, 3120220, 6929169, 9870641, 4364990, 4199667, 2830296, 2311258]⟩,
⟨67524,119469967334,19676774638,129133695,3013150,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139115806, 139115806, 116168868, 56976283, 56976283, 56976283, 139115806, 56976283, 56976283, 56976283, 139115806, 56976283, 40418738, 90631074, 96899166, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2793933, 2793933, 3376169, 7097392, 7097392, 7097392, 2793933, 7097392, 7097392, 7097392, 2793933, 7097392, 10081600, 4390748, 4092272, 2832564, 2311258]⟩,
⟨67524,129354237786,17440206720,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125309829, 125309829, 104640167, 56976283, 56976283, 56976283, 125309829, 56976283, 56976283, 56976283, 125309829, 56976283, 40418738, 90631074, 94414091, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3120220, 3120220, 3770299, 7097392, 7097392, 7097392, 3120220, 7097392, 7097392, 7097392, 3120220, 7097392, 10081600, 4390748, 4199667, 2832564, 2311258]⟩,
⟨52162,98493742601,17695825385,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 49262099, 94698049, 94698049, 138423639, 165887618],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3076048, 3076048, 3724493, 5970380, 5970380, 5970380, 3076048, 5970380, 5970380, 5970380, 3076048, 6394270, 8238745, 4185324, 4185324, 2809134, 2306529]⟩,
⟨53724,100360472439,18626908609,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 95732590, 95732590, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2936262, 2936262, 3557610, 5699856, 5699856, 5699856, 2936262, 5699856, 5699856, 5699856, 2936262, 6105209, 7912299, 4141589, 4141589, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852931,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 95639248, 95745854, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2934644, 2934644, 3555470, 5750557, 5750557, 5750557, 2934644, 5750557, 5750557, 5750557, 2934644, 6101885, 8314059, 4145535, 4141028, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097821,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 95735020, 95735020, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2935966, 2935966, 3557218, 5699285, 5699285, 5699285, 2935966, 5699285, 5699285, 5699285, 2935966, 6104600, 7911806, 4141486, 4141486, 2803865, 2296369]⟩,
⟨51440,96814581526,18041759967,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 94698049, 94698049, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3016256, 3016256, 3662489, 5867424, 5867424, 5867424, 3016256, 5867424, 5867424, 5867424, 3016256, 6285323, 8460008, 4185324, 4185324, 2812520, 2300859]⟩,
⟨59598,101462223871,20129643115,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 97402335, 97402335, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2732544, 2732544, 3310808, 5360856, 5360856, 5360856, 2732544, 5360856, 5360856, 5360856, 2732544, 5694154, 7789262, 4071001, 4071001, 2801804, 2295300]⟩,
⟨49350,98493742601,17695837315,0,0,0,0,[107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 80404006, 94698049, 94698049, 142180767, 165887618],[3653490, 3653490, 3653490, 3653490, 3653490, 3653490, 3653490, 3653490, 3076048, 3076048, 3724493, 5970380, 5970380, 5970380, 3076048, 5970380, 5970380, 5970380, 3076048, 6394270, 4966179, 4185324, 4185324, 2726624, 2306529]⟩,
⟨29424,139345266482,52881128969,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 182757191, 182757191, 182757191, 250671240, 182757191, 182757191, 170456466, 250671240, 170984489, 122778758, 133792722, 133792722, 147293087, 172401465],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2081866, 2081866, 2081866, 1445062, 2081866, 2081866, 2230441, 1445062, 2224063, 3191090, 2910834, 2910834, 2616198, 2206948]⟩,
⟨50208,99040588855,17826534418,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 86967597, 94843276, 94843276, 142972634, 166032845],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3053457, 3053457, 3701066, 5931481, 5931481, 5931481, 3053457, 5931481, 5931481, 5931481, 3053457, 6353107, 4575791, 4179185, 4179185, 2709234, 2304111]⟩,
⟨47855,111931405581,25846726446,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 177201492, 146945235, 147972380, 94120080, 94120080, 94120080, 177201492, 94120080, 94120080, 94120080, 170456466, 88057130, 80404006, 103754590, 103754590, 142180767, 168903951],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2148971, 2621991, 2604885, 4214517, 4214517, 4214517, 2148971, 4214517, 4214517, 4214517, 2230441, 4520759, 4966179, 3802460, 3802460, 2726624, 2256296]⟩,
⟨67749,106647681431,26905781896,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 183739611, 183739611, 153432046, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 183739611, 80005789, 55498217, 99612717, 104931451, 139175998, 166848285],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2070000, 2070000, 2513962, 4993726, 4993726, 4993726, 2230441, 4993726, 4993726, 4993726, 2070000, 4993726, 7287552, 3977557, 3760170, 2792611, 2290531]⟩]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg mn ≤ 105776650030717952 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 ![5000000000000,1490000000000,0,0] 105776650030717952 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_20_4_0 105776650030717952 ≤ 108252312102967764 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,86409607026,317355979,194247426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1058031020],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7283490774,304604264,238121650],
![0,0,0,0],
![204728986164,385176766200,59060699438,1979414684],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1068204560467,70965428905,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504731862,127553187128,24831654559,407668086]
  | some i => match i.val with
    | 1 => ![448875089306,124789028648,18474560359,401977002]
    | 3 => ![414177904920,125137133478,18395697314,437366520]
    | 4 => ![414177904920,125137133478,18395697314,437366520]
    | 5 => ![1829428115042,119847224912,20430687859,555339526]
    | 7 => ![2008419219042,122981401440,22429622434,454971114]
    | 9 => ![1836294856722,119936147732,25589768027,499675662]
    | 10 => ![2006541144042,122945750136,22408647965,455432326]
    | 12 => ![1703874014042,120107474118,25924650632,541083834]
    | 13 => ![2010515848512,123021217344,22453038259,454456926]
    | 15 => ![3487065022302,119729059728,20328747914,560488426]
    | 16 => ![3877032649042,169860786526,51671888444,361332198]
    | 17 => ![3209849248422,121406823404,21503509459,501150526]
    | 18 => ![3141821524042,125320071630,23822787859,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,124788248645,18473481940,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61612767, 61612767, 61612767, 95391791, 61612767, 61612767, 61612767, 95391791, 58578215, 39196622, 84937980, 86841279, 137460021, 165674326],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6544135, 6544135, 6544135, 4155996, 6544135, 6544135, 6544135, 4155996, 6894004, 10401654, 4696508, 4583305, 2830296, 2310082]⟩,
⟨67524,125136353475,18394618895,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58336304, 38340451, 84428028, 86753653, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6922419, 10640934, 4726839, 4588516, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618895,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58336304, 38340451, 84428028, 86753653, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6922419, 10640934, 4726839, 4588516, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665905,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 129954525, 64578605, 53795003, 89014754, 89014754, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3042815, 3042815, 3690031, 5913154, 5913154, 5913154, 3042815, 5913154, 5913154, 5913154, 2995124, 6237785, 7528493, 4472389, 4472389, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596302,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142293629, 70710307, 58211699, 91235792, 91235792, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2765438, 2765438, 3345830, 5370947, 5370947, 5370947, 2765438, 5370947, 5370947, 5370947, 2724145, 5679022, 6938450, 4360204, 4360204, 2779916, 2283944]⟩,
⟨51492,119935367729,25588749043,0,0,0,0,[126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 126588640, 136649257, 136649257, 133541800, 84941317, 84941317, 84941317, 136649257, 84941317, 84941317, 84941317, 136649257, 80404006, 53964445, 93733995, 94747065, 139241691, 166893228],[3084413, 3084413, 3084413, 3084413, 3084413, 3084413, 3084413, 3084413, 2848101, 2848101, 2916344, 4696310, 4696310, 4696310, 2848101, 4696310, 4696310, 4696310, 2848101, 4966179, 7504306, 4234019, 4183252, 2791169, 2289782]⟩,
⟨54930,122944970133,22407624547,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142164157, 70645969, 58165356, 91212487, 91212487, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2768281, 2768281, 3348857, 5376421, 5376421, 5376421, 2768281, 5376421, 5376421, 5376421, 2726989, 5684144, 6944412, 4361381, 4361381, 2780039, 2284008]⟩,
⟨51440,120106694115,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81431253, 50696888, 91787772, 95119157, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4905080, 7999098, 4332323, 4167522, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976271,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142438171, 70782135, 58263437, 91261810, 91261810, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2762264, 2762264, 3342451, 5364835, 5364835, 5364835, 2762264, 5364835, 5364835, 5364835, 2720971, 5673304, 6931793, 4358889, 4358889, 2779779, 2283873]⟩,
⟨49350,119728279725,20327737890,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129325267, 64265907, 94698049, 88901487, 88901487, 144156014, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3060435, 3060435, 3708302, 5943493, 5943493, 5943493, 3060435, 5943493, 5943493, 5943493, 3008943, 6269889, 4185324, 4478110, 4478110, 2683245, 2275489]⟩,
⟨29424,169860006523,51670964214,0,0,0,0,[250671240, 170456466, 250671240, 170456466, 250671240, 250671240, 202924353, 202924353, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 146945235, 170456466, 160410510, 104320701, 123727199, 123727199, 145316942, 171049517],[1445062, 2230441, 1445062, 2230441, 1445062, 1445062, 1838276, 1838276, 2230441, 1445062, 1838276, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2621991, 2230441, 2397744, 3781407, 3164534, 3164534, 2657750, 2223278]⟩,
⟨50208,121406043401,21502492113,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136576881, 67869469, 87857606, 90206778, 90206778, 143330746, 169056784],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2890983, 2890983, 3497744, 5612673, 5612673, 5612673, 2890983, 5612673, 5612673, 5612673, 2849691, 5927390, 4530837, 4412179, 4412179, 2701369, 2253751]⟩,
⟨47855,125319291627,23821780054,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 149013141, 149013141, 124433653, 79147938, 79147938, 79147938, 149013141, 79147938, 79147938, 79147938, 150893414, 74983820, 86178989, 92783754, 92783754, 143128228, 169552142],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2587553, 2587553, 3144753, 5053070, 5053070, 5053070, 2587553, 5053070, 5053070, 5053070, 2556239, 5341131, 4622696, 4282016, 4282016, 2705817, 2245501]⟩,
⟨67749,127552407125,24830526988,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 146945235, 155240714, 129633998, 82455698, 82455698, 82455698, 155240714, 82455698, 82455698, 82455698, 157120987, 78078504, 63519049, 93904717, 93904717, 140394410, 167681843],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2621991, 2483840, 3002163, 4844149, 4844149, 4844149, 2483840, 4844149, 4844149, 4844149, 2452527, 5127050, 6346567, 4225396, 4225396, 2765854, 2276649]⟩]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg mn ≤ 114297256415460333 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 ![5000000000000,1490000000000,0,0] 114297256415460333 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_0_0 114297256415460333 ≤ 116772918487710145 := by decide +kernel
end pk2_28_24_0_0_v

namespace pk2_28_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55293898141,0,203133479],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1024729653],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11643598208,0,273851516],
![0,0,0,0],
![257634986440,362162972807,52034915234,2388710552],
![2928075804153,0,0,0],
![40051579957415,0,0,0],
![0,1145394768508,73492081918,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504731862,127553187128,24831654568,407668086]
  | some i => match i.val with
    | 1 => ![448875089306,122459018306,19001709268,401976932]
    | 3 => ![414177904920,122459018306,19001709268,437366832]
    | 4 => ![414177904920,122459018306,19001709268,437366832]
    | 5 => ![1829428115042,119847261570,20430687868,604456875]
    | 7 => ![2008419219042,122981401440,22429622580,454971114]
    | 9 => ![1794370715042,119393292868,26202507180,512785350]
    | 10 => ![2006541144042,122945750136,22408648080,455432406]
    | 12 => ![1703874014042,119401215876,25924650692,541083834]
    | 13 => ![2010515848512,123021217344,22453038268,454456926]
    | 15 => ![3739425135732,119856907492,20328748080,613710274]
    | 16 => ![3954511095968,169860790639,52402222168,361332198]
    | 17 => ![3209849248422,121406823404,21503509468,509267706]
    | 18 => ![2772154498042,125320071630,23822787868,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122458238303,19000630849,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62300629, 62300629, 62300629, 85331174, 62300629, 62300629, 62300629, 85331174, 58287396, 36900977, 77586641, 78929523, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6471659, 6471659, 6471659, 4673122, 6471659, 6471659, 6471659, 4673122, 6928711, 11063389, 5161076, 5068179, 2941379, 2394806]⟩,
⟨67524,122458238303,19000630849,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62300629, 62300629, 62300629, 82939256, 62300629, 62300629, 62300629, 82939256, 58287396, 36044806, 76978068, 78929523, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6471659, 6471659, 6471659, 4815388, 6471659, 6471659, 6471659, 4815388, 6928711, 11330475, 5203175, 5068179, 2943647, 2394806]⟩,
⟨67524,122458238303,19000630849,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62300629, 62300629, 62300629, 82939256, 62300629, 62300629, 62300629, 82939256, 58287396, 36044806, 76978068, 78929523, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6471659, 6471659, 6471659, 4815388, 6471659, 6471659, 6471659, 4815388, 6928711, 11330475, 5203175, 5068179, 2943647, 2394806]⟩,
⟨52162,119846481567,20429665914,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80517272, 80517277, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4959442, 4959442, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596448,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82738311, 82738315, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4827340, 4827339, 2890998, 2367492]⟩,
⟨51492,119392512865,26201488196,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 86930405, 86930409, 134058709, 161791088],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4578003, 4578003, 2904992, 2374752]⟩,
⟨54930,122944970133,22407624662,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82715006, 82715010, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4828726, 4828725, 2891121, 2367556]⟩,
⟨51440,119400435873,25923624360,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85761121, 86621680, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4647550, 4596366, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976280,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82764328, 82764333, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4825792, 4825792, 2890861, 2367421]⟩,
⟨49350,119856127489,20327738056,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62131449, 98629521, 80404006, 80404010, 139849113, 162061392],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6489029, 4019121, 4966179, 4966178, 2777829, 2370250]⟩,
⟨29424,169860010636,52401297938,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 250671240, 250671240, 250671240, 170456466, 250671240, 250671240, 171810507, 171810507, 171810507, 170456466, 171810507, 171810507, 171810507, 202924353, 160742957, 103936881, 116041199, 116041204, 140489421, 166190559],[1838276, 2230441, 1838276, 2230441, 2230441, 1445062, 1445062, 1445062, 2230441, 1445062, 1445062, 2214086, 2214086, 2214086, 2230441, 2214086, 2214086, 2214086, 1838276, 2392207, 3794753, 3379744, 3379744, 2763767, 2301484]⟩,
⟨50208,121406043401,21502492122,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 81709296, 81709301, 138272572, 163366683],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 4659395, 4888543, 4888543, 2812452, 2348512]⟩,
⟨47855,125319291627,23821780063,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 74761620, 84286272, 84286277, 136969560, 163782501],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2620177, 2620177, 3190557, 5125048, 5125048, 5125048, 2620177, 5125048, 5125048, 5125048, 2620177, 5490694, 5356503, 4735270, 4735270, 2841067, 2341588]⟩,
⟨67749,127552407125,24830526997,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 85407235, 85407240, 135336236, 162665088],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 3044946, 4906035, 4906035, 4906035, 2516465, 4906035, 4906035, 4906035, 2516465, 5259029, 6589026, 4668598, 4668598, 2876936, 2360197]⟩]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg mn ≤ 111402118356227861 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 ![5000000000000,1490000000000,0,0] 111402118356227861 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_24_0 111402118356227861 ≤ 113877780428477673 := by decide +kernel
end pk2_28_24_24_0_v

namespace pk2_28_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55284418462,0,203133479],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1032846398],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11649248533,0,266266712],
![0,0,0,0],
![257634986440,411929308972,58814394306,2011424522],
![4227987003282,0,0,0],
![40450759986626,0,0,0],
![0,1070871379969,71231816986,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504731862,127553187128,24831654280,407668086]
  | some i => match i.val with
    | 1 => ![448875089306,122477202009,18997574934,401977621]
    | 3 => ![414177925316,122477202009,18997574934,437366520]
    | 4 => ![414177925316,122477202009,18997574934,437366520]
    | 5 => ![1829428115042,119847242343,20430687479,598683453]
    | 7 => ![2008419219042,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119393292868,26202507012,512785350]
    | 10 => ![2006541144042,122945750136,22408647859,455432095]
    | 12 => ![1703874014042,119465730255,25924650834,541083834]
    | 13 => ![2010515848512,123021217344,22453038534,454456926]
    | 15 => ![3266813890108,119866337290,20328747834,605593291]
    | 16 => ![3599803738042,168668940216,51989239434,361332198]
    | 17 => ![3209849248422,121406823404,21503509408,501151195]
    | 18 => ![3000817829982,125320071630,23822787534,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122476422006,18996496515,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62287073, 62287073, 62287073, 85331174, 62287073, 62287073, 62287073, 85331174, 58274713, 36900977, 84118694, 86457667, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6473051, 6473051, 6473051, 4673122, 6473051, 6473051, 6473051, 4673122, 6930343, 11063389, 4745238, 4606121, 2830296, 2311258]⟩,
⟨67524,122476422006,18996496515,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62287073, 62287073, 62287073, 82939256, 62287073, 62287073, 62287073, 82939256, 58274713, 36044806, 83608742, 86457667, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6473051, 6473051, 6473051, 4815388, 6473051, 6473051, 6473051, 4815388, 6930343, 11330475, 4775568, 4606121, 2832564, 2311258]⟩,
⟨67524,122476422006,18996496515,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62287073, 62287073, 62287073, 82939256, 62287073, 62287073, 62287073, 82939256, 58274713, 36044806, 83608742, 86457667, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6473051, 6473051, 6473051, 4815388, 6473051, 6473051, 6473051, 4815388, 6930343, 11330475, 4775568, 4606121, 2832564, 2311258]⟩,
⟨52162,119846462340,20429665525,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88050014, 88050014, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4521118, 4521118, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90271053, 90271053, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4408933, 4408933, 2779916, 2283944]⟩,
⟨51492,119392512865,26201488028,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 92298538, 94463147, 139116883, 166807843],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4306524, 4197189, 2793910, 2291204]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90247748, 90247748, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4410110, 4410110, 2780039, 2284008]⟩,
⟨51440,119464950252,25923624502,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90968486, 94154418, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4373705, 4212783, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976546,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90297071, 90297071, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4407619, 4407619, 2779779, 2283873]⟩,
⟨49350,119865557287,20327737810,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 86967597, 87936748, 87936748, 143500329, 167082741],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 4575791, 4526839, 4526839, 2697645, 2286626]⟩,
⟨29424,168668160213,51988315204,0,0,0,0,[202924353, 248159630, 248159630, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95184290, 118833415, 123115072, 144491635, 170484896],[1838276, 1465746, 1465746, 2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 2621991, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4164768, 3301561, 3181674, 2675875, 2230098]⟩,
⟨50208,121406043401,21502492062,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 89242038, 89242038, 143330746, 168388032],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 4659395, 4460909, 4460909, 2701369, 2264888]⟩,
⟨47855,125319291627,23821779729,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 80404006, 91819014, 91819014, 142708462, 169264965],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2620177, 2620177, 3190557, 5125048, 5125048, 5125048, 2620177, 5125048, 5125048, 5125048, 2620177, 5490694, 4966179, 4330745, 4330745, 2715035, 2250284]⟩,
⟨67749,127552407125,24830526709,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 92939977, 92939977, 140394410, 167681843],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 3044946, 4906035, 4906035, 4906035, 2516465, 4906035, 4906035, 4906035, 2516465, 5259029, 6589026, 4274125, 4274125, 2765854, 2276649]⟩]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg mn ≤ 113197457685253061 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 ![5000000000000,1490000000000,0,0] 113197457685253061 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_24_8_0 113197457685253061 ≤ 115673119757502873 := by decide +kernel
end pk2_28_24_8_0_v

namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,406353814211,60717261915,1622544993],
![4080029354470,0,0,0],
![40598717635438,0,0,0],
![0,1069519035336,71048382093,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134322728,106648461434,26906909625,473265450]
  | some i => match i.val with
    | 1 => ![448875101488,130076010406,17278141966,401976795]
    | 3 => ![414177907548,120138184328,19526828625,437366799]
    | 4 => ![414177907548,130076010408,17278141892,437366799]
    | 5 => ![1000409411010,98385242534,17553644492,608417157]
    | 7 => ![1080879674700,100361252442,18627934828,552504657]
    | 9 => ![982779510570,97573249946,18639871970,622287057]
    | 10 => ![1081006480536,100364851066,18630121018,552428370]
    | 12 => ![948615112200,96815361529,18042786344,649165557]
    | 13 => ![1112524087000,101463003874,20130705225,537029946]
    | 15 => ![3019004794950,98385242534,17553644492,594170184]
    | 16 => ![3393417572728,162482299954,55503132799,297801468]
    | 17 => ![2679136443794,99041368858,17827551712,580335357]
    | 18 => ![2385616258050,111932185584,25847734252,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130075230403,17277063547,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4469975, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4874576, 4593998, 2830296, 2311258]⟩,
⟨67524,120137404325,19525750206,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4465051, 2832564, 2311258]⟩,
⟨67524,130075230405,17277063473,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4593998, 2832564, 2311258]⟩,
⟨52162,98384462531,17552622538,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4591621, 4575791, 2809134, 2306160]⟩,
⟨53724,100360472439,18626908696,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4529496, 4515499, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4607032, 4514830, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097600,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4529402, 4515377, 2803865, 2296369]⟩,
⟨51440,96814581526,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4636897, 4548340, 2812520, 2300859]⟩,
⟨59598,101462223871,20129643237,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4506005, 4431160, 2801804, 2295300]⟩,
⟨49350,98384462531,17552634468,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 94698049, 86967597, 86967597, 144432973, 165909774],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 4185324, 4575791, 4575791, 2677163, 2306160]⟩,
⟨29424,162481519951,55502208569,0,0,0,0,[202924353, 202924353, 250671240, 250671240, 202924353, 250671240, 202924353, 202924353, 202924353, 202924353, 202924353, 181977428, 181977428, 181977428, 202924353, 181977428, 170456466, 181977428, 202924353, 170254953, 103936881, 121872066, 129133695, 145547595, 171207314],[1838276, 1838276, 1445062, 1445062, 1838276, 1445062, 1838276, 1838276, 1838276, 1838276, 1838276, 2091284, 2091284, 2091284, 1838276, 2091284, 2230441, 2091284, 1838276, 2233797, 3794753, 3216478, 3013150, 2652685, 2221372]⟩,
⟨50208,99040588855,17826534366,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 86311625, 87271938, 87271938, 143421189, 166214115],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 4614807, 4560419, 4560419, 2699383, 2301092]⟩,
⟨47855,111931405581,25846726447,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159553856, 159553856, 133235694, 84746613, 84746613, 84746613, 159553856, 84746613, 84746613, 84746613, 159553856, 79287473, 79068859, 96183252, 96183252, 142547383, 169154765],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2412010, 2412010, 2923066, 4707890, 4707890, 4707890, 2412010, 4707890, 4707890, 4707890, 2412010, 5043417, 5058540, 4122537, 4122537, 2718573, 2252119]⟩,
⟨67749,106647681431,26905782054,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 138695360, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 90415816, 97360114, 139175998, 166848285],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2529234, 2529234, 2803167, 4718953, 4718953, 4718953, 2529234, 4718953, 4718953, 4718953, 2529234, 4938538, 7931753, 4401621, 4072786, 2792611, 2290531]⟩]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg mn ≤ 103765581830936981 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 ![5000000000000,1490000000000,0,0] 103765581830936981 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_12_0 103765581830936981 ≤ 106241243903186793 := by decide +kernel
end pk2_28_28_12_0_v

namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![18778660995,64748652746,0,228322120],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1141980244],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11129167601,0,274783038],
![0,0,0,0],
![521652526609,364270584720,52590863082,2300090254],
![2819172067092,0,0,0],
![40160483694476,0,0,0],
![0,1144062601674,72416653685,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741231963008,118010609730,24692160120,435669624]
  | some i => match i.val with
    | 1 => ![448875089306,120163104010,19521189633,401976920]
    | 3 => ![414177918044,120163118013,19521189633,437367014]
    | 4 => ![414177918044,120163118013,19521189633,437367014]
    | 5 => ![1414063684848,111364348144,19772800232,543871206]
    | 7 => ![1541862389670,112729650366,20639717132,495969912]
    | 9 => ![1387899990858,109523866098,22462049220,554215068]
    | 10 => ![1541110221408,112713796908,20629647032,496251954]
    | 12 => ![1327238383878,108655770714,22005231720,582450696]
    | 13 => ![1561969560588,113153564028,20908874732,488433510]
    | 15 => ![3289972898538,111364348144,19772800232,524389650]
    | 16 => ![3671714894804,166386857478,51989239389,361332198]
    | 17 => ![2845351001598,111364348144,19772800232,524389650]
    | 18 => ![2707606831938,118945588740,23769990932,425535228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120162324007,19520111214,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80465747, 80465747, 80465747, 57437565, 57437565, 57437565, 80465747, 57437565, 57437565, 57437565, 80465747, 54929855, 36900977, 75676518, 80124443, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 4962506, 4962506, 4962506, 7038046, 7038046, 7038046, 4962506, 7038046, 7038046, 7038046, 4962506, 7366497, 11063389, 5293213, 4985518, 2941379, 2394806]⟩,
⟨67524,120162338010,19520111214,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77598687, 77598687, 77598687, 55391017, 55391017, 55391017, 77598687, 55391017, 55391017, 55391017, 77598687, 52972659, 36044806, 75067946, 80124443, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5160243, 5160243, 5160243, 7301344, 7301344, 7301344, 5160243, 7301344, 7301344, 7301344, 5160243, 7645880, 11330475, 5335312, 4985518, 2943647, 2394806]⟩,
⟨67524,120162338010,19520111214,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77598687, 77598687, 77598687, 55391017, 55391017, 55391017, 77598687, 55391017, 55391017, 55391017, 77598687, 52972659, 36044806, 75067946, 80124443, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5160243, 5160243, 5160243, 7301344, 7301344, 7301344, 5160243, 7301344, 7301344, 7301344, 5160243, 7645880, 11330475, 5335312, 4985518, 2943647, 2394806]⟩,
⟨52162,111363568141,19771778278,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118397139, 118397139, 101921585, 64828795, 64828795, 64828795, 118397139, 64828795, 64828795, 64828795, 118397139, 60652705, 48228166, 80404006, 80404010, 133768421, 160866472],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3313777, 3313777, 3879950, 6212098, 6212098, 6212098, 3313777, 6212098, 6212098, 6212098, 3313777, 6654825, 8417745, 4966179, 4966178, 2911367, 2390150]⟩,
⟨53724,112728870363,20638691000,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 81367247, 81367251, 134148876, 161829713],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4908887, 4908887, 2903012, 2374109]⟩,
⟨51492,109523086095,22461030236,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116235207, 116235207, 115783694, 73646005, 73646005, 73646005, 116235207, 73646005, 73646005, 73646005, 116235207, 68901935, 47582564, 83269075, 83392065, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3374312, 3374312, 3386954, 5445315, 5445315, 5445315, 3374312, 5445315, 5445315, 5445315, 3374312, 5833671, 8534377, 4795771, 4788456, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623614,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 81356058, 81356062, 134146637, 161818524],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4909553, 4909553, 2903061, 2374295]⟩,
⟨51440,108654990711,22004205388,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111222675, 111222675, 111222675, 72148243, 72148243, 72148243, 111222675, 72148243, 72148243, 72148243, 111222675, 67500654, 46085706, 82205096, 82884490, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3541415, 3541415, 3541415, 5564550, 5564550, 5564550, 3541415, 5564550, 5564550, 5564550, 3541415, 5960868, 8817902, 4859054, 4818645, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812744,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 81666311, 81666315, 134208735, 161893725],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4891100, 4891099, 2901698, 2373043]⟩,
⟨49350,111363568141,19771790208,0,0,0,0,[121140423, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 94517198, 80404006, 80404010, 139352980, 160866472],[3236964, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212098, 6212098, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 4194459, 4966179, 4966178, 2788725, 2390150]⟩,
⟨29424,166386077475,51988315159,0,0,0,0,[202924353, 250671240, 250671240, 170456466, 250671240, 170456466, 250671240, 250671240, 250671240, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 159476139, 103936881, 116200049, 116200054, 140489421, 166190559],[1838276, 1445062, 1445062, 2230441, 1445062, 2230441, 1445062, 1445062, 1445062, 2230441, 1445062, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2621991, 2230441, 2413305, 3794753, 3375296, 3375296, 2763767, 2301484]⟩,
⟨50208,111363568141,19771782886,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 83545924, 80404006, 80404010, 138029346, 160866472],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212098, 6212098, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 4779305, 4966179, 4966178, 2817793, 2390150]⟩,
⟨47855,118944808737,23768983127,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934339, 77934339, 77934339, 146728261, 77934339, 77934339, 77934339, 146728261, 72914026, 80147016, 84845329, 84845333, 137619283, 164226999],[2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 3198177, 5137023, 5137023, 5137023, 2626756, 5137023, 5137023, 5137023, 2626756, 5503587, 4983956, 4702019, 4702019, 2826799, 2334185]⟩,
⟨67749,118009829727,24691032549,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 145431381, 145431381, 127279111, 80957845, 80957845, 80957845, 145431381, 80957845, 80957845, 80957845, 145431381, 75742766, 56301216, 85869961, 85869966, 134742397, 162258822],[2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2655237, 2655237, 3065079, 4933238, 4933238, 4933238, 2655237, 4933238, 4933238, 4933238, 2655237, 5288630, 7184243, 4641076, 4641076, 2889978, 2366963]⟩]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg mn ≤ 106315141580364454 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 ![5000000000000,1490000000000,0,0] 106315141580364454 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_24_0 106315141580364454 ≤ 108790803652614266 := by decide +kernel
end pk2_28_28_24_0_v

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,248605608],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1349740610],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12843581577,0,303154738],
![0,0,0,0],
![638222129870,355764399146,55011638057,1948960820],
![2816810443922,0,0,0],
![40162845317646,0,0,0],
![0,1144917151108,72205482224,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253134322700,109437698271,26363221100,473265450]
  | some i => match i.val with
    | 1 => ![448875089306,129928207270,17311586208,401976795]
    | 3 => ![414177907548,120001360071,19557788322,437366799]
    | 4 => ![414177907548,129928207272,17311586119,437366799]
    | 5 => ![1000409411010,98074362987,17643830119,601747030]
    | 7 => ![1080879674700,100361252442,18627934945,552504510]
    | 9 => ![982779510570,97573249946,18639871970,619103530]
    | 10 => ![1081006480536,100364851066,18630121045,552428370]
    | 12 => ![948615112200,96815450422,18042786445,635436036]
    | 13 => ![1112524087000,101463003874,20130705445,537029946]
    | 15 => ![3019004794950,98042354548,17649659757,601400530]
    | 16 => ![3019004794950,140419341326,51989239389,361332198]
    | 17 => ![2633950826040,99041368858,17827551957,590820130]
    | 18 => ![2337073701344,111932185584,25906059445,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129927427267,17310507789,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89234931, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80359078, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4461268, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 5296078, 4969287, 2941379, 2394806]⟩,
⟨67524,120000580068,19556709903,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 82854858, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5338177, 4820408, 2943647, 2394806]⟩,
⟨67524,129927427269,17310507700,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80359078, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5338177, 4969287, 2943647, 2394806]⟩,
⟨52162,98073582984,17642808165,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108912471, 108912471, 90947527, 57848566, 57848566, 57848566, 108912471, 57848566, 57848566, 57848566, 108912471, 54122122, 44888167, 80728233, 80728238, 133365465, 160956065],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3621744, 3621744, 4374764, 6985169, 6985169, 6985169, 3621744, 6985169, 6985169, 6985169, 3621744, 7481798, 9060620, 4946894, 4946894, 2920217, 2388658]⟩,
⟨53724,100360472439,18626908813,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 81821683, 81821688, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4881858, 4881858, 2914956, 2379921]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 80404006, 81834951, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4966179, 4881069, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097627,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 81824112, 81824117, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4881714, 4881714, 2914947, 2379917]⟩,
⟨51440,96814670419,18041760113,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81171523, 133211274, 161211328],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4966179, 4920528, 2923603, 2384407]⟩,
⟨59598,101462223871,20129643457,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 83278895, 83491433, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4795187, 4782546, 2912887, 2378848]⟩,
⟨49350,98041574545,17648649733,0,0,0,0,[106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 106306945, 108948456, 108948456, 90977577, 57867679, 57867679, 57867679, 108948456, 57867679, 57867679, 57867679, 108948456, 54140004, 94698049, 80734711, 80734715, 139374799, 160962542],[3712342, 3712342, 3712342, 3712342, 3712342, 3712342, 3712342, 3712342, 3620493, 3620493, 4373246, 6982710, 6982710, 6982710, 3620493, 6982710, 6982710, 6982710, 3620493, 7479245, 4185324, 4946509, 4946509, 2788246, 2388550]⟩,
⟨29424,140418561323,51988315159,0,0,0,0,[207962177, 207962177, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 116717711, 118889804, 139374799, 165428007],[1796788, 1796788, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4185324, 3360801, 3299982, 2788246, 2314184]⟩,
⟨50208,99040588855,17826534611,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 85196646, 80932369, 80932373, 138228498, 161160200],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 4681123, 4934753, 4934753, 2813420, 2385259]⟩,
⟨47855,111931405581,25905051640,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159913886, 159913886, 133536338, 84937842, 84937842, 84937842, 159913886, 84937842, 84937842, 84937842, 159913886, 79466384, 77871050, 89908488, 89908493, 137344698, 164039146],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2406015, 2406015, 2916464, 4696517, 4696517, 4696517, 2406015, 4696517, 4696517, 4696517, 2406015, 5031041, 5141401, 4427246, 4427246, 2832829, 2337313]⟩,
⟨67749,109436918268,26362093529,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 135892842, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 85745136, 90416450, 134117824, 161831530],[2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2921387, 2529234, 2529234, 2864713, 4718953, 4718953, 4718953, 2529234, 4718953, 4718953, 4718953, 2529234, 4938538, 7931753, 4648501, 4401589, 2903694, 2374079]⟩]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg mn ≤ 101972480257402931 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 ![5000000000000,1490000000000,0,0] 101972480257402931 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_28_28_0 101972480257402931 ≤ 104448142329652743 := by decide +kernel
end pk2_28_28_28_0_v

namespace pk2_28_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,87586534092,51046232,201704171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1063240559],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351312,317386263,233074174],
![0,0,0,0],
![204728986164,439552581138,64314301833,1734584320],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992406948489,69620205011,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504731862,127553187128,24831654421,407668086]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007304,401977308]
    | 3 => ![414177904920,123960617939,18662007304,437366520]
    | 4 => ![414177904920,123960617939,18662007304,437366520]
    | 5 => ![1829428115042,119847224912,20430687491,562742022]
    | 7 => ![2008419219042,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119612517774,26202507025,512785350]
    | 10 => ![2006541144042,122945750136,22408647904,455431842]
    | 12 => ![1703874014042,120107394579,25924650904,541083834]
    | 13 => ![2010515848512,123021217344,22453038237,454456926]
    | 15 => ![3487065022302,119729077138,20328747904,571995522]
    | 16 => ![3602057491530,147594864580,51938198213,361332198]
    | 17 => ![3209849248422,121406823404,21503509188,493697082]
    | 18 => ![2907784532292,125320071630,23822787547,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928885,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 92605177, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6573946, 6573946, 6573946, 4155996, 6573946, 6573946, 6573946, 4155996, 6917374, 10401654, 4432940, 4291036, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928885,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 92605177, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4291036, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928885,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 92605177, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4291036, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665537,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 94570377, 94570377, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3088844, 3088844, 3737763, 5992411, 5992411, 5992411, 3088844, 5992411, 5992411, 5992411, 3033987, 6317629, 7528493, 4191773, 4191773, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 96791416, 96791416, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2801539, 2801539, 3384267, 5440457, 5440457, 5440457, 2801539, 5440457, 5440457, 5440457, 2758514, 5740933, 6938450, 4096827, 4096827, 2683430, 2216621]⟩,
⟨51492,119611737771,26201488041,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 133759125, 133759125, 133759125, 86077150, 86077150, 86077150, 133759125, 86077150, 86077150, 86077150, 133759125, 81505881, 52929942, 96630381, 100983510, 143510389, 171164688],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 2911571, 2911571, 2911571, 4628753, 4628753, 4628753, 2911571, 4628753, 4628753, 4628753, 2911571, 4900642, 7651977, 4103635, 3919607, 2697424, 2221887]⟩,
⟨54930,122944970133,22407624486,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 96768111, 96768111, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2804383, 2804383, 3387294, 5445931, 5445931, 5445931, 2804383, 5445931, 5445931, 5445931, 2761357, 5746055, 6944412, 4097812, 4097812, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624572,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 100674781, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4951336, 7999098, 4150616, 3932658, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976249,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 96817433, 96817433, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2798365, 2798365, 3380887, 5434345, 5434345, 5434345, 2798365, 5434345, 5434345, 5434345, 2755340, 5735215, 6931793, 4095727, 4095727, 2683293, 2216570]⟩,
⟨49350,119728297135,20327737880,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 94698049, 94457111, 94457111, 148549520, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3106464, 3106464, 3756034, 6022750, 6022750, 6022750, 3106464, 6022750, 6022750, 6022750, 3051606, 6349733, 4185324, 4197494, 4197494, 2595274, 2214063]⟩,
⟨29424,147594084577,51937273983,0,0,0,0,[203749920, 170456466, 203749920, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 202924353, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 160449719, 97535551, 118829110, 129578722, 148891851, 174846331],[1831477, 2230441, 1831477, 1838276, 2230441, 2230441, 1838276, 1838276, 1445062, 1838276, 1445062, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2397091, 4065369, 3301682, 3003377, 2589573, 2177418]⟩,
⟨50208,121406043401,21502491842,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 87857606, 95762401, 95762401, 147724252, 173117729],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2927085, 2927085, 3545476, 5682183, 5682183, 5682183, 2927085, 5682183, 5682183, 5682183, 2884059, 5997982, 4530837, 4140329, 4140329, 2609018, 2198297]⟩,
⟨47855,125319291627,23821779742,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147369253, 147369253, 123060923, 78274791, 78274791, 78274791, 147369253, 78274791, 78274791, 78274791, 149328428, 74206128, 80404006, 98339377, 98339377, 146825009, 173432333],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2614930, 2614930, 3183190, 5113472, 5113472, 5113472, 2614930, 5113472, 5113472, 5113472, 2582302, 5400725, 4966179, 4031387, 4031387, 2624632, 2194497]⟩,
⟨67749,127552407125,24830526850,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153596826, 153596826, 128261267, 81582552, 81582552, 81582552, 153596826, 81582552, 81582552, 81582552, 155556001, 77300811, 63519049, 99460340, 99460340, 144787916, 172038688],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2511217, 2511217, 3037579, 4896081, 4896081, 4896081, 2511217, 4896081, 4896081, 4896081, 2478590, 5180849, 6346567, 3983999, 3983999, 2669368, 2211330]⟩]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg mn ≤ 115891790052887244 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 ![5000000000000,1490000000000,0,0] 115891790052887244 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_0_0 115891790052887244 ≤ 118367452125137056 := by decide +kernel
end pk2_28_8_0_0_v

namespace pk2_28_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,203133479],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1040300551],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,469301553964,63724817018,1763398352],
![5744258691365,0,0,0],
![40410310899003,0,0,0],
![0,991812719966,70299372854,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504731862,127553187128,24831654514,407668086]
  | some i => match i.val with
    | 1 => ![448875089306,122728714882,18940756714,401976937]
    | 3 => ![414177904920,122728714882,18940756714,437366520]
    | 4 => ![414177904920,122728714882,18940756714,437366520]
    | 5 => ![1829428115042,119847234307,20430687814,588885977]
    | 7 => ![2008419219042,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119393292868,26202507012,512785350]
    | 10 => ![2006541144042,122945750136,22408647859,455432311]
    | 12 => ![1703874014042,118875491522,25924650692,541083834]
    | 13 => ![2010515848512,123021217344,22453038224,454456926]
    | 15 => ![3580098319992,119996606691,20328747640,598139137]
    | 16 => ![3603785791971,168799212422,51989239389,361332198]
    | 17 => ![3209849248422,121406823404,21503509414,493696711]
    | 18 => ![3000817829982,125320071630,23822787814,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727934879,18939678295,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88904947, 91850546, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4477935, 4329152, 2733810, 2238701]⟩,
⟨67524,122727934879,18939678295,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88478859, 91850546, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4499457, 4329152, 2736079, 2238701]⟩,
⟨67524,122727934879,18939678295,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88478859, 91850546, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4499457, 4329152, 2736079, 2238701]⟩,
⟨52162,119846454304,20429665860,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4245534, 4245534, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4141823, 4141823, 2683430, 2216621]⟩,
⟨51492,119392512865,26201488028,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95739564, 99919157, 143510389, 171164688],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4141294, 3964602, 2697424, 2221887]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4142808, 4142808, 2683553, 2216667]⟩,
⟨51440,118874711519,25923624360,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94628247, 99610428, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4188850, 3977654, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976236,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4140723, 4140723, 2683293, 2216570]⟩,
⟨49350,119995826688,20327737616,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 94698049, 93392758, 93392758, 148826479, 171502717],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 4185324, 4251255, 4251255, 2590662, 2217804]⟩,
⟨29424,168798432419,51988315159,0,0,0,0,[248434148, 170456466, 248434148, 202924353, 170456466, 170456466, 202924353, 202924353, 248434148, 202924353, 248434148, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95282552, 117959517, 128571082, 148896996, 174849851],[1463486, 2230441, 1463486, 1838276, 2230441, 2230441, 1838276, 1838276, 1463486, 1838276, 1463486, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4160614, 3326030, 3028904, 2589487, 2177375]⟩,
⟨50208,121406043401,21502492068,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 94698049, 94698049, 147724252, 172808008],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 4659395, 4185324, 4185324, 2609018, 2202038]⟩,
⟨47855,125319291627,23821780009,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 80404006, 97275025, 97275025, 147101968, 173621810],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2620177, 2620177, 3190557, 5125048, 5125048, 5125048, 2620177, 5125048, 5125048, 5125048, 2620177, 5490694, 4966179, 4076383, 4076383, 2619381, 2192208]⟩,
⟨67749,127552407125,24830526943,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 153281726, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 98395988, 98395988, 144787916, 172038688],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 3044946, 4906035, 4906035, 4906035, 2516465, 4906035, 4906035, 4906035, 2516465, 5259029, 6589026, 4028994, 4028994, 2669368, 2211330]⟩]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg mn ≤ 114729228605558205 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 ![5000000000000,1490000000000,0,0] 114729228605558205 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_28_8_8_0 114729228605558205 ≤ 117204890677808017 := by decide +kernel
end pk2_28_8_8_0_v

namespace pk2_29_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,110793512758,1275895400,172874444],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031233192],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,232758220],
![0,0,0,0],
![0,413376411996,70088254304,1523392538],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,993611798960,62743035513,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104700800,124095708210,23085011226,440578224]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007061,401977638]
    | 3 => ![414177910492,123960617939,18662007061,437366520]
    | 4 => ![414177910492,123960617939,18662007061,437366520]
    | 5 => ![1829428115042,119847224912,20430687806,520663212]
    | 7 => ![2008419219042,122981401440,22429622360,454971114]
    | 9 => ![1822894511130,121482605637,25785619406,503865954]
    | 10 => ![2006541144042,122945750136,22408647906,455431842]
    | 12 => ![1703874014042,120107394579,25924650632,541083834]
    | 13 => ![2010515848512,123021217344,22453038206,454456926]
    | 15 => ![3065395855662,119729041380,20328747792,524972642]
    | 16 => ![4135969578012,149338165761,50713353571,361332198]
    | 17 => ![2593744288752,121406823404,21503509406,475309566]
    | 18 => ![2570874940042,122734101564,22284164914,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928642,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4130335, 3950765, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928642,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3950765, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928642,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3950765, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665852,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2906476, 2906476, 3518227, 5642503, 5642503, 5642503, 2906476, 5642503, 5642503, 5642503, 2879939, 5989520, 6932468, 3867686, 3867686, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596228,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2635497, 2635497, 3207483, 5151648, 5151648, 5151648, 2635497, 5151648, 5151648, 5151648, 2612109, 5471531, 6433234, 3777512, 3777512, 2683430, 2216621]⟩,
⟨51492,121481825634,25784600422,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 162307884, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 108161601, 143595304, 171222781],[3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 2366145, 2366145, 2785666, 4486964, 4486964, 4486964, 2366145, 4486964, 4486964, 4486964, 2366145, 4775424, 6953209, 3826594, 3647853, 2695559, 2221185]⟩,
⟨54930,122944970133,22407624488,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2638340, 2638340, 3210510, 5156406, 5156406, 5156406, 2638340, 5156406, 5156406, 5156406, 2614265, 5476652, 6437992, 3778323, 3778323, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2769927, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4750058, 7333633, 3888383, 3748653, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976218,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2632322, 2632322, 3204103, 5146337, 5146337, 5146337, 2632322, 5146337, 5146337, 5146337, 2609702, 5465812, 6427922, 3776608, 3776608, 2683293, 2216570]⟩,
⟨49350,119728261377,20327737768,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 88756340, 102098410, 102098410, 147294216, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2920295, 2920295, 3536498, 5669111, 5669111, 5669111, 2920295, 5669111, 5669111, 5669111, 2893758, 6017905, 4485441, 3872474, 3872474, 2616179, 2214063]⟩,
⟨29424,149337385758,50712429341,0,0,0,0,[207423586, 170456466, 207423586, 170456466, 170456466, 207423586, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 250671240, 160076614, 115173298, 131588693, 135859083, 150481301, 175933728],[1801223, 2230441, 1801223, 2230441, 2230441, 1801223, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2230441, 1445062, 2403305, 3404045, 2959236, 2865454, 2563103, 2164284]⟩,
⟨50208,121406043401,21502492060,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 77118094, 103403701, 103403701, 145890115, 172792740],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2761042, 2761042, 3341150, 5362484, 5362484, 5362484, 2761042, 5362484, 5362484, 5362484, 2734505, 5697686, 5193489, 3817293, 3817293, 2645163, 2202222]⟩,
⟨47855,122733321561,22283157109,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 145432380, 145432380, 121443534, 77246011, 77246011, 77246011, 145432380, 77246011, 77246011, 77246011, 146640739, 72870514, 76553780, 104271096, 104271096, 145822033, 172746163],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2655215, 2655215, 3228477, 5184640, 5184640, 5184640, 2655215, 5184640, 5184640, 5184640, 2628678, 5507051, 5232526, 3783132, 3783132, 2646658, 2202785]⟩,
⟨60285,124094928207,23083922841,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 150375876, 150375876, 125571607, 79871737, 79871737, 79871737, 150375876, 79871737, 79871737, 79871737, 151584234, 75327097, 64122992, 105160925, 105160925, 144322315, 171720154],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2564858, 2564858, 3112890, 5002999, 5002999, 5002999, 2564858, 5002999, 5002999, 5002999, 2544735, 5317385, 6284562, 3752191, 3752191, 2679593, 2215177]⟩]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg mn ≤ 113798699472038967 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 ![5000000000000,1490000000000,0,0] 113798699472038967 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_0_0_0 113798699472038967 ≤ 116190843096458797 := by decide +kernel
end pk2_29_0_0_0_v

namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,96605973824,223080678,223036538],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1128508311],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8173908824,0,273858387],
![0,0,0,0],
![291506255276,440722872197,66730456468,1557820178],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,993225298298,66661574907,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1610751237558,114471738774,21561877715,474027660]
  | some i => match i.val with
    | 1 => ![448875101376,120920390124,19349834786,401976920]
    | 3 => ![414177904920,120920408084,19349834786,437366520]
    | 4 => ![414177904920,120920408084,19349834786,437366520]
    | 5 => ![1414063684848,110499170812,19622942047,555612092]
    | 7 => ![1541862389670,112729650366,20639716925,495969912]
    | 9 => ![1387899990858,109523866098,22462049186,567836792]
    | 10 => ![1541110221408,112713796908,20629647386,496252592]
    | 12 => ![1327238383878,108655803312,22005231686,598635692]
    | 13 => ![1561969560588,113153564028,20908874516,488433510]
    | 15 => ![2543287629108,110499170812,19622942047,535629456]
    | 16 => ![3191799590878,142783882428,48794410520,361332198]
    | 17 => ![2158731554532,111364305984,19772800147,520243988]
    | 18 => ![2131949785328,112507892136,20498912047,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120919610121,19348756367,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100891251, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 89795764, 95892544, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3923507, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4432940, 4134827, 2733810, 2238701]⟩,
⟨67524,120919628081,19348756367,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100891251, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95892544, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3923507, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4454462, 4134827, 2736079, 2238701]⟩,
⟨67524,120919628081,19348756367,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100891251, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 89369676, 95892544, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3923507, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4454462, 4134827, 2736079, 2238701]⟩,
⟨52162,110498390809,19621920093,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 122506237, 122506237, 102299022, 65068853, 65068853, 65068853, 122506237, 65068853, 65068853, 65068853, 122506237, 60877301, 50523811, 95432930, 96195996, 143220101, 170263958],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3198721, 3198721, 3863994, 6187452, 6187452, 6187452, 3198721, 6187452, 6187452, 6187452, 3198721, 6628930, 8026369, 4154257, 4121999, 2703799, 2233647]⟩,
⟨53724,112728870363,20638690793,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 128782625, 128782625, 107540130, 68402542, 68402542, 68402542, 128782625, 68402542, 68402542, 68402542, 128782625, 63996243, 53677314, 97002323, 97325746, 143600556, 171226374],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3022981, 3022981, 3669463, 5879002, 5879002, 5879002, 3022981, 5879002, 5879002, 5879002, 3022981, 6297575, 7545293, 4087911, 4074238, 2695444, 2221142]⟩,
⟨51492,109523086095,22461030202,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 140031589, 140031589, 116933594, 74377401, 74377401, 74377401, 140031589, 74377401, 74377401, 74377401, 140031589, 69586219, 49878209, 95111635, 99350560, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2773822, 2773822, 3354757, 5387090, 5387090, 5387090, 2773822, 5387090, 5387090, 5387090, 2773822, 5771557, 8132080, 4167840, 3988640, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623968,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 128720465, 128720465, 107488223, 68369526, 68369526, 68369526, 128720465, 68369526, 68369526, 68369526, 128720465, 63965354, 53658752, 96993085, 97314558, 143598317, 171224842],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3024721, 3024721, 3671268, 5881998, 5881998, 5881998, 3024721, 5881998, 5881998, 5881998, 3024721, 6300746, 7547942, 4088302, 4074711, 2695493, 2221160]⟩,
⟨51440,108655023309,22004205354,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137211727, 129133695, 114578865, 72879638, 72879638, 72879638, 137211727, 72879638, 72879638, 72879638, 137211727, 68184938, 48381351, 94366698, 98842985, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2835749, 3013150, 3424715, 5506325, 5506325, 5506325, 2835749, 5506325, 5506325, 5506325, 2835749, 5898754, 8391225, 4202061, 4010097, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812528,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 130444091, 130444091, 108927540, 69285025, 69285025, 69285025, 130444091, 69285025, 69285025, 69285025, 130444091, 64821880, 54173467, 97249242, 97624810, 143660415, 171267325],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2984373, 2984373, 3621220, 5798897, 5798897, 5798897, 2984373, 5798897, 5798897, 5798897, 2984373, 6212808, 7474469, 4077473, 4061596, 2694129, 2220647]⟩,
⟨49350,110498390809,19621932023,0,0,0,0,[118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 118662400, 122506237, 122506237, 102299022, 65068853, 65068853, 65068853, 122506237, 65068853, 65068853, 65068853, 122506237, 60877301, 78387996, 96195996, 96195996, 146581787, 170263958],[3306350, 3306350, 3306350, 3306350, 3306350, 3306350, 3306350, 3306350, 3198721, 3198721, 3863994, 6187452, 6187452, 6187452, 3198721, 6187452, 6187452, 6187452, 3198721, 6628930, 5105640, 4121999, 4121999, 2629973, 2233647]⟩,
⟨29424,142783102425,48793486290,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 250671240, 170456466, 160713012, 160713012, 160713012, 202924353, 160713012, 160713012, 160713012, 202924353, 150360334, 94390366, 117263856, 128608739, 148512399, 174586735],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 1838276, 1445062, 2230441, 2392706, 2392706, 2392706, 1838276, 2392706, 2392706, 2392706, 1838276, 2565117, 4200865, 3345509, 3027849, 2595892, 2180553]⟩,
⟨50208,111363525981,19771782801,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 68898880, 96362505, 96362505, 145436968, 170430467],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3172819, 3172819, 3831338, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 5833948, 4114959, 4114959, 2655114, 2230874]⟩,
⟨47855,112507112133,20497904242,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 127913459, 127913459, 106814332, 67940886, 67940886, 67940886, 127913459, 67940886, 67940886, 67940886, 127913459, 63564326, 68238026, 97169296, 97169296, 145357239, 171237258],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3047317, 3047317, 3694700, 5920907, 5920907, 5920907, 3047317, 5920907, 5920907, 5920907, 3047317, 6341918, 5893935, 4080852, 4080852, 2656865, 2221010]⟩,
⟨60285,114470958771,21560789330,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 134474975, 134474975, 112293536, 71426020, 71426020, 71426020, 134474975, 71426020, 71426020, 71426020, 134474975, 66824957, 55377182, 97848291, 98350369, 143805637, 171366677],[2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2895851, 2895851, 3504179, 5622045, 5622045, 5622045, 2895851, 5622045, 5622045, 5622045, 2895851, 6022202, 7303124, 4052148, 4030923, 2690940, 2219447]⟩]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg mn ≤ 107212970516178238 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 ![5000000000000,1490000000000,0,0] 107212970516178238 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_0_0 107212970516178238 ≤ 109605114140598068 := by decide +kernel
end pk2_29_12_0_0_v

namespace pk2_29_12_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,109716915763,1953094264,169169594],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1209457135],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8106146184,0,218099269],
![0,0,0,0],
![389291882552,440514511844,64860065582,1616540423],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992779610661,68704342079,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1151785920000,102844678922,22322405059,518084685]
  | some i => match i.val with
    | 1 => ![448875101376,129327795990,17447444562,401976795]
    | 3 => ![414177904920,119445547585,19683555486,437366705]
    | 4 => ![414177904920,129327795990,17447444562,437366705]
    | 5 => ![1000409411010,98484902193,17652118248,600726564]
    | 7 => ![1080879674700,100361252442,18627934756,552504510]
    | 9 => ![982779510570,97573249946,18639872286,611291394]
    | 10 => ![1081006480536,100364851066,18630121124,552428423]
    | 12 => ![948615112200,96815409153,18042786284,635436036]
    | 13 => ![1112524087000,101463003874,20130705186,537029946]
    | 15 => ![2227825331584,98484902193,17652118248,592071092]
    | 16 => ![2760498536250,137816860676,43585646904,297801468]
    | 17 => ![1885606161210,99041368858,17827551749,583210485]
    | 18 => ![1761096298000,105029025424,21020857386,488131056]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129327015987,17446366143,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119756353, 119756353, 100002728, 54538404, 54538404, 54538404, 119756353, 54538404, 54538404, 54538404, 119756353, 54538404, 39196622, 89795764, 93622802, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3275719, 3275719, 3961069, 7422375, 7422375, 7422375, 3275719, 7422375, 7422375, 7422375, 3275719, 7422375, 10401654, 4432940, 4239635, 2733810, 2238701]⟩,
⟨67524,119444767582,19682477067,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111529071, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96107370, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3530761, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4454462, 4125745, 2736079, 2238701]⟩,
⟨67524,129327015987,17446366143,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119756353, 119756353, 100002728, 52960399, 52960399, 52960399, 119756353, 52960399, 52960399, 52960399, 119756353, 52960399, 38340451, 89369676, 93622802, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3275719, 3275719, 3961069, 7647630, 7647630, 7647630, 3275719, 7647630, 7647630, 7647630, 3275719, 7647630, 10640934, 4454462, 4239635, 2736079, 2238701]⟩,
⟨52162,98484122190,17651096294,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 121019771, 121019771, 101057747, 64279312, 64279312, 64279312, 121019771, 64279312, 64279312, 64279312, 121019771, 60138620, 47183812, 93770723, 93850217, 142817145, 170187920],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3240343, 3240343, 3916468, 6268513, 6268513, 6268513, 3240343, 6268513, 6268513, 6268513, 3240343, 6714097, 8609906, 4232164, 4228148, 2712648, 2234913]⟩,
⟨53724,100360472439,18626908624,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 94758912, 94934458, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3071681, 3071681, 3719965, 5962860, 5962860, 5962860, 3071681, 5962860, 5962860, 5962860, 3071681, 6386312, 8254783, 4182751, 4175330, 2707387, 2225636]⟩,
⟨51492,97572469943,18638853302,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 93554224, 94947722, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3069618, 3069618, 3717825, 5959307, 5959307, 5959307, 3069618, 5959307, 5959307, 5959307, 3069618, 6382553, 8692306, 4243099, 4174769, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097706,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 94760470, 94936887, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3071303, 3071303, 3719573, 5962209, 5962209, 5962209, 3071303, 5962209, 5962209, 5962209, 3071303, 6385624, 8254242, 4182685, 4175227, 2707379, 2225633]⟩,
⟨51440,96814629150,18041759952,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 93134679, 94284293, 142662954, 170584928],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3172819, 3172819, 3831337, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 8851986, 4264290, 4206223, 2716034, 2228889]⟩,
⟨59598,101462223871,20129643198,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 95147511, 96604203, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2855339, 2855339, 3450616, 5544044, 5544044, 5544044, 2855339, 5544044, 5544044, 5544044, 2855339, 5938992, 8119600, 4166323, 4104742, 2705318, 2224857]⟩,
⟨49350,98484122190,17651108224,0,0,0,0,[107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 107963142, 121019771, 121019771, 101057747, 64279312, 64279312, 64279312, 121019771, 64279312, 64279312, 64279312, 121019771, 60138620, 77470935, 93850217, 93850217, 146471147, 170187920],[3654754, 3654754, 3654754, 3654754, 3654754, 3654754, 3654754, 3654754, 3240343, 3240343, 3916468, 6268513, 6268513, 6268513, 3240343, 6268513, 6268513, 6268513, 3240343, 6714097, 5169080, 4228148, 4228148, 2632403, 2234913]⟩,
⟨29424,137816080673,43584722674,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 149307275, 149307275, 149307275, 202924353, 149307275, 149307275, 149307275, 170456466, 139689321, 90614919, 115384941, 122665249, 148056909, 174275118],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2582654, 2582654, 2582654, 1838276, 2582654, 2582654, 2582654, 2230441, 2781338, 4391564, 3398119, 3194269, 2603478, 2184317]⟩,
⟨50208,99040588855,17826534403,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 69026496, 94045143, 94045143, 145452365, 170382846],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3210020, 3210020, 3878239, 6209459, 6209459, 6209459, 3210020, 6209459, 6209459, 6209459, 3210020, 6652052, 5822364, 4218303, 4218303, 2654776, 2231667]⟩,
⟨47855,105028245421,21019849581,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 141814455, 141814455, 118422380, 75324357, 75324357, 75324357, 141814455, 75324357, 75324357, 75324357, 141814455, 70472175, 65954150, 97593261, 97593261, 145081700, 172239676],[3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 2734668, 2734668, 3313070, 5317574, 5317574, 5317574, 2734668, 5317574, 5317574, 5317574, 2734668, 5697979, 6101247, 4062929, 4062929, 2662916, 2208902]⟩,
⟨60285,102843898919,22321316674,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 149848702, 149848702, 125131390, 76144069, 76144069, 76144069, 149848702, 76144069, 76144069, 76144069, 149848702, 74464653, 50919105, 95629654, 99039425, 143267791, 170998718],[3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 2573638, 2573638, 3125216, 5260869, 5260869, 5260869, 2573638, 5260869, 5260869, 5260869, 2573638, 5380144, 7964083, 4145941, 4001793, 2702752, 2223891]⟩]
private theorem success : checkAll pk2_29_12_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_4_0 lg mn ≤ 102424768825163723 := by decide +kernel
theorem cert : Cert pk2_29_12_4_0 ![5000000000000,1490000000000,0,0] 102424768825163723 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_4_0 102424768825163723 ≤ 104816912449583553 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16858409243,64791894879,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142560000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11778404484,0,274904259],
![0,0,0,0],
![523572778361,470543406595,65207471406,1609228560],
![5654274246791,0,0,0],
![40500295343577,0,0,0],
![0,991614347185,68113628557,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1610751221384,114471738774,21561877579,474027660]
  | some i => match i.val with
    | 1 => ![448875089306,119621035560,19643846826,401976920]
    | 3 => ![414177939807,119621051319,19643846826,437366520]
    | 4 => ![414177939807,119621051319,19643846826,437366520]
    | 5 => ![1414063684848,111341696502,19763200326,564958533]
    | 7 => ![1541862407829,112729650366,20639717137,495969912]
    | 9 => ![1387899990858,109523866098,22462049226,579563733]
    | 10 => ![1541110221408,112713796908,20629647037,496252533]
    | 12 => ![1327238383878,108655803312,22005231726,613428033]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![2539087074558,111341696502,19763200326,520649793]
    | 16 => ![3016764980661,156564944682,51011116904,361332198]
    | 17 => ![2158731554532,111364305984,19772800237,520243901]
    | 18 => ![2131949785328,112507892136,20498912137,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119620255557,19642768407,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80307075, 80307075, 80307075, 57324302, 57324302, 57324302, 80307075, 57324302, 57324302, 57324302, 80307075, 54821538, 36900977, 87799921, 94279151, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 4972884, 4972884, 4972884, 7052618, 7052618, 7052618, 4972884, 7052618, 7052618, 7052618, 4972884, 7381959, 11063389, 4533750, 4206483, 2733810, 2238701]⟩,
⟨67524,119620271316,19642768407,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171219, 5171219, 5171219, 7316835, 7316835, 7316835, 5171219, 7316835, 7316835, 7316835, 5171219, 7661342, 11330475, 4555272, 4206483, 2736079, 2238701]⟩,
⟨67524,119620271316,19642768407,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171219, 5171219, 5171219, 7316835, 7316835, 7316835, 5171219, 7316835, 7316835, 7316835, 5171219, 7661342, 11330475, 4555272, 4206483, 2736079, 2238701]⟩,
⟨52162,111340916499,19762178372,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118238467, 118238467, 101872102, 64797321, 64797321, 64797321, 118238467, 64797321, 64797321, 64797321, 118238467, 60623258, 48228166, 93437087, 94411766, 143220101, 170093120],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3318220, 3318220, 3882042, 6215330, 6215330, 6215330, 3318220, 6215330, 6215330, 6215330, 3318220, 6658220, 8417745, 4249016, 4199784, 2703799, 2236492]⟩,
⟨53724,112728870363,20638691005,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95006481, 95385673, 143600556, 171067028],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4172285, 4156255, 2695444, 2223066]⟩,
⟨51492,109523086095,22461030242,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116076535, 116076535, 115783694, 73646005, 73646005, 73646005, 116076535, 73646005, 73646005, 73646005, 116076535, 68901935, 47582564, 93115792, 97410487, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3378754, 3378754, 3386954, 5445315, 5445315, 5445315, 3378754, 5445315, 5445315, 5445315, 3378754, 5833671, 8534377, 4265244, 4070656, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623619,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 94997243, 95374484, 143598317, 171055839],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4172676, 4156728, 2695493, 2223201]⟩,
⟨51440,108655023309,22004205394,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111064003, 111064003, 111064003, 72148243, 72148243, 72148243, 111064003, 72148243, 72148243, 72148243, 111064003, 67500654, 46085706, 92370856, 96902912, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3546932, 3546932, 3546932, 5564550, 5564550, 5564550, 3546932, 5564550, 5564550, 5564550, 3546932, 5960868, 8817902, 4302871, 4092114, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95253399, 95684737, 143660415, 171267325],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4161847, 4143612, 2694129, 2220647]⟩,
⟨49350,111340916499,19762190302,0,0,0,0,[121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121994986, 121994986, 101872102, 64797321, 64797321, 64797321, 121994986, 64797321, 64797321, 64797321, 121994986, 60623258, 75988700, 94411766, 94411766, 146569282, 170093120],[3213882, 3213882, 3213882, 3213882, 3213882, 3213882, 3213882, 3213882, 3213036, 3213036, 3882042, 6215330, 6215330, 6215330, 3213036, 6215330, 6215330, 6215330, 3213036, 6658220, 5271617, 4199784, 4199784, 2630248, 2236492]⟩,
⟨29424,156564164679,51010192674,0,0,0,0,[202924353, 230802299, 202924353, 230802299, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 202924353, 167249507, 167249507, 167249507, 202924353, 167249507, 167249507, 146945235, 250671240, 156475763, 87775652, 113118557, 129131673, 147991323, 174230249],[1838276, 1608691, 1838276, 1608691, 1838276, 2230441, 2230441, 1838276, 1838276, 1445062, 1838276, 2283849, 2283849, 2283849, 1838276, 2283849, 2283849, 2621991, 1445062, 2463272, 4534976, 3475492, 3013207, 2604570, 2184859]⟩,
⟨50208,111363525981,19771782891,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64810281, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 66603235, 94422432, 94422432, 145436968, 170103787],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212098, 6213999, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 6042328, 4199246, 4199246, 2655114, 2236314]⟩,
⟨47855,112507112133,20497904332,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 95229223, 95229223, 145357239, 170910578],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3734684, 5987297, 5987297, 5987297, 3085875, 5987297, 5987297, 5987297, 3085875, 6412172, 6102316, 4162869, 4162869, 2656865, 2224956]⟩,
⟨60285,114470958771,21560789194,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 95852448, 96410296, 143805637, 171366677],[2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 3544163, 5680270, 5680270, 5680270, 2926092, 5680270, 5680270, 5680270, 2926092, 6084316, 7630338, 4136522, 4112939, 2690940, 2219447]⟩]
private theorem success : checkAll pk2_29_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_12_8_0 lg mn ≤ 106026420550515783 := by decide +kernel
theorem cert : Cert pk2_29_12_8_0 ![5000000000000,1490000000000,0,0] 106026420550515783 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_12_8_0 106026420550515783 ≤ 108418564174935613 := by decide +kernel
end pk2_29_12_8_0_v

namespace pk2_29_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,461944266913,66848281039,1312866152],
![5811716591799,0,0,0],
![40342852998569,0,0,0],
![0,992729227035,68785862664,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207481071,100699171149,18444010234,558899784]
  | some i => match i.val with
    | 1 => ![448875089306,129843281685,17330802893,401976795]
    | 3 => ![414177933671,119922742792,19575577493,437366799]
    | 4 => ![414177933671,129843281685,17330802893,437366799]
    | 5 => ![1000409411010,98385433008,17553644497,600726564]
    | 7 => ![1080879674700,100361252442,18627935093,552504510]
    | 9 => ![982779510570,97573249946,18639871970,611291394]
    | 10 => ![1081006504319,100364851066,18630121193,552428698]
    | 12 => ![948615112200,96815409153,18042786593,635436036]
    | 13 => ![1112524087000,101463003874,20130705178,537702898]
    | 15 => ![1626519785940,98385433008,17553644497,594170698]
    | 16 => ![1894687265380,137162533956,37332449693,300466368]
    | 17 => ![1333279425510,99041368858,17827551712,580335074]
    | 18 => ![1296001477350,100053974866,18441601793,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129842501682,17329724474,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89733342, 93532224, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4456264, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4436093, 4244210, 2733810, 2238701]⟩,
⟨67524,119921962789,19574499074,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4457615, 4129167, 2736079, 2238701]⟩,
⟨67524,129842501682,17329724474,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4457615, 4244210, 2736079, 2238701]⟩,
⟨52162,98384653005,17552622543,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4235317, 4231704, 2712648, 2234577]⟩,
⟨53724,100360472439,18626908961,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4185403, 4173680, 2707387, 2225636]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4246252, 4173119, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097775,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4185324, 4173577, 2707379, 2225633]⟩,
⟨51440,96814629150,18041760261,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4267443, 4204252, 2716034, 2228889]⟩,
⟨59598,101462223871,20129643190,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95085090, 96643226, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4168962, 4103092, 2705318, 2224857]⟩,
⟨49350,98384653005,17552634473,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 60337763, 93779825, 93779825, 144681068, 170208107],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 6691136, 4231704, 4231704, 2671715, 2234577]⟩,
⟨29424,137161753953,37331525463,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 202924353, 220765280, 192435257, 122401417, 122401417, 122401417, 202924353, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 104690199, 115756276, 145479399, 172511755],[1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 1838276, 1691349, 1964969, 3201656, 3201656, 3201656, 1838276, 3201656, 3201656, 3201656, 1838276, 3426878, 6010404, 3768559, 3387722, 2654183, 2205616]⟩,
⟨50208,99040588855,17826534366,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 94084167, 94084167, 143808095, 170512448],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 7627430, 4216331, 4216331, 2690886, 2229765]⟩,
⟨47855,100053194863,18440593988,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 94766445, 94766445, 143697119, 171194726],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 4170033, 6676558, 6676558, 6676558, 3450511, 6676558, 6676558, 6676558, 3450511, 7149756, 7765080, 4182433, 4182433, 2693323, 2221524]⟩,
⟨54277,100698391146,18442953391,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 94565435, 94769121, 143024933, 170832570],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 4169508, 6675647, 6675647, 6675647, 3449994, 6675647, 6675647, 6675647, 3449994, 7148805, 8718505, 4192022, 4182320, 2708085, 2225898]⟩]
private theorem success : checkAll pk2_29_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_12_0 lg mn ≤ 98587840067861859 := by decide +kernel
theorem cert : Cert pk2_29_13_12_0 ![5000000000000,1490000000000,0,0] 98587840067861859 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_12_0 98587840067861859 ≤ 100912757160319935 := by decide +kernel
end pk2_29_13_12_0_v

namespace pk2_29_13_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,461944266913,66848281039,1312866152],
![5811716591799,0,0,0],
![40342852998569,0,0,0],
![0,992729227035,68785862664,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![992567416295,99606848518,17330802893,605426098]
  | some i => match i.val with
    | 1 => ![448875089306,129843281685,17330802893,401976795]
    | 3 => ![414177933671,119922742792,19575577493,437366799]
    | 4 => ![414177933671,129843281685,17330802893,437366799]
    | 5 => ![1000409411010,98385433008,17553644497,600726564]
    | 7 => ![1080879674700,100361252442,18627935093,552504510]
    | 9 => ![982779510570,97573249946,18639871970,611291394]
    | 10 => ![1081006504319,100364851066,18630121193,552428698]
    | 12 => ![948615112200,96815409153,18042786593,635436036]
    | 13 => ![1112524087000,105992921269,19173296393,537702898]
    | 15 => ![1391017128534,98385433008,17553644497,594170698]
    | 16 => ![1675774246000,125973228972,33394233293,346035672]
    | 17 => ![1118015310048,99041368858,17827551712,580335074]
    | 18 => ![1075570999751,100053974866,18441601793,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129842501682,17329724474,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89333985, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89733342, 93532224, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4456264, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4436093, 4244210, 2733810, 2238701]⟩,
⟨67524,119921962789,19574499074,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 96026418, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4457615, 4129167, 2736079, 2238701]⟩,
⟨67524,129842501682,17329724474,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89307255, 93532224, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4457615, 4244210, 2736079, 2238701]⟩,
⟨52162,98384653005,17552622543,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 93708301, 93779825, 142817145, 170208107],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4235317, 4231704, 2712648, 2234577]⟩,
⟨53724,100360472439,18626908961,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696491, 94973482, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4185403, 4173680, 2707387, 2225636]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93491803, 94986745, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4246252, 4173119, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097775,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 94975911, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4185324, 4173577, 2707379, 2225633]⟩,
⟨51440,96814629150,18041760261,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93072258, 94323317, 142662954, 170584928],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4267443, 4204252, 2716034, 2228889]⟩,
⟨59598,105992141266,19172234405,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 95085090, 95579439, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 4010588, 6413900, 6413900, 6413900, 3314995, 6413900, 6413900, 6413900, 3314995, 6866849, 8520722, 4168962, 4148063, 2705318, 2224857]⟩,
⟨49350,98384653005,17552634473,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 93779825, 93779825, 143979979, 170208107],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 7424058, 4231704, 4231704, 2687111, 2234577]⟩,
⟨29424,125972448969,33393309063,0,0,0,0,[178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 197476644, 197476644, 172135173, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 102001905, 111380480, 144827697, 172065904],[2136018, 2136018, 2136018, 2136018, 2136018, 2136018, 2136018, 2136018, 1904076, 1904076, 2210165, 3601689, 3601689, 3601689, 1904076, 3601689, 3601689, 3601689, 1904076, 3858193, 6551009, 3876554, 3535928, 2668495, 2211001]⟩,
⟨50208,99040588855,17826534366,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 94084167, 94084167, 143167256, 170512448],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 8495057, 4216331, 4216331, 2704959, 2229765]⟩,
⟨47855,100053194863,18440593988,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 94631300, 94766445, 143040900, 170843494],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 4170033, 6676558, 6676558, 6676558, 3450511, 6676558, 6676558, 6676558, 3450511, 7149756, 8693436, 4188696, 4182433, 2707734, 2225766]⟩,
⟨47901,99606068515,17329779524,0,0,0,0,[105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 105592277, 106980205, 106980205, 89333985, 56822247, 56822247, 56822247, 106980205, 56822247, 56822247, 56822247, 106980205, 53161916, 44694662, 93532224, 93532224, 142793799, 169960505],[3737193, 3737193, 3737193, 3737193, 3737193, 3737193, 3737193, 3737193, 3688932, 3688932, 4456264, 7117210, 7117210, 7117210, 3688932, 7117210, 7117210, 7117210, 3688932, 7618864, 9100566, 4244210, 4244210, 2713161, 2238701]⟩]
private theorem success : checkAll pk2_29_13_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_13_0 lg mn ≤ 97468039771428698 := by decide +kernel
theorem cert : Cert pk2_29_13_13_0 ![5000000000000,1490000000000,0,0] 97468039771428698 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_13_0 97468039771428698 ≤ 99746945628962218 := by decide +kernel
end pk2_29_13_13_0_v

namespace pk2_29_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,108581506828,2336212886,155847956],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1222778773],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8156223218,0,193046633],
![0,0,0,0],
![389291882552,441599843745,64559087731,1640318773],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992779610661,68745630004,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983632228776,99606848518,17324016015,610780446]
  | some i => match i.val with
    | 1 => ![448875101376,129873275734,17324016015,401976945]
    | 3 => ![414177904920,119950508871,19569294702,437366705]
    | 4 => ![414177904920,129873275734,17324016015,437366705]
    | 5 => ![1000409411010,98374215793,17548921730,600726564]
    | 7 => ![1080879674700,100361252442,18627935115,552504517]
    | 9 => ![982779510570,97573249946,17948619782,611291394]
    | 10 => ![1081006480536,100364851066,18630121215,552428571]
    | 12 => ![948615112200,96815409153,18042786615,635436036]
    | 13 => ![1112524087000,105992921269,19173296415,537702771]
    | 15 => ![1391158564274,98374215793,17548921730,594409071]
    | 16 => ![1847456862510,130888095278,30537541938,326019600]
    | 17 => ![1118015310048,99041368858,17827551648,580335771]
    | 18 => ![1052746312728,99452508500,18076868715,571665897]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129872495731,17322937596,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121359377, 121359377, 101341335, 54538404, 54538404, 53773252, 121359377, 54538404, 54538404, 54538404, 121359377, 54538404, 39196622, 89795764, 93576927, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3230833, 3230833, 3904480, 7422375, 7422375, 7531598, 3230833, 7422375, 7422375, 7422375, 3230833, 7422375, 10401654, 4432940, 4241952, 2733810, 2238701]⟩,
⟨67524,119949728868,19568216283,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112914938, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96071681, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3482572, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4454462, 4127254, 2736079, 2238701]⟩,
⟨67524,129872495731,17322937596,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121359377, 121359377, 101341335, 52960399, 52960399, 52960399, 121359377, 52960399, 52960399, 52960399, 121359377, 52960399, 38340451, 89369676, 93576927, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3230833, 3230833, 3904480, 7647630, 7647630, 7647630, 3230833, 7647630, 7647630, 7647630, 3230833, 7647630, 10640934, 4454462, 4241952, 2736079, 2238701]⟩,
⟨52162,98373435790,17547899776,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 47183812, 93770723, 93826822, 142817145, 170210400],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3191960, 3191960, 3855470, 6174287, 6174287, 6174287, 3191960, 6174287, 6174287, 6174287, 3191960, 6615098, 8609906, 4232164, 4229330, 2712648, 2234539]⟩,
⟨53724,100360472439,18626908983,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129408259, 129408259, 108062567, 68734837, 68734837, 68734837, 129408259, 68734837, 68734837, 68734837, 129408259, 64307133, 49169457, 94758912, 95025726, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3007121, 3007121, 3651297, 5848838, 5848838, 5848838, 3007121, 5848838, 5848838, 5848838, 3007121, 6265656, 8254783, 4182751, 4171472, 2707387, 2225636]⟩,
⟨51492,97572469943,17947600798,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 125214957, 125214957, 104560943, 66507575, 66507575, 66507575, 125214957, 66507575, 66507575, 66507575, 125214957, 62223344, 46748785, 93554224, 94270931, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3122876, 3122876, 3773054, 6051012, 6051012, 6051012, 3122876, 6051012, 6051012, 6051012, 3122876, 6479594, 8692306, 4243099, 4206898, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097797,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129421755, 129421755, 108073837, 68742005, 68742005, 68742005, 129421755, 68742005, 68742005, 68742005, 129421755, 64313839, 49172587, 94760470, 95028155, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3006824, 3006824, 3650905, 5848188, 5848188, 5848188, 3006824, 5848188, 5848188, 5848188, 3006824, 6264968, 8254242, 4182685, 4171369, 2707379, 2225633]⟩,
⟨51440,96814629150,18041760283,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125796232, 125796232, 105046338, 66816317, 66816317, 66816317, 125796232, 66816317, 66816317, 66816317, 125796232, 62512199, 45905761, 93134679, 94375561, 142662954, 170584928],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3106600, 3106600, 3756176, 6022987, 6022987, 6022987, 3106600, 6022987, 6022987, 6022987, 3106600, 6449938, 8851986, 4264290, 4201613, 2716034, 2228889]⟩,
⟨59598,105992141266,19172234427,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132774687, 132774687, 110873708, 70522907, 70522907, 70522907, 132774687, 70522907, 70522907, 70522907, 132774687, 65980020, 49950299, 95147511, 95631683, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2933191, 2933191, 3553549, 5693941, 5693941, 5693941, 2933191, 5693941, 5693941, 5693941, 2933191, 6098899, 8119600, 4166323, 4145855, 2705318, 2224857]⟩,
⟨49350,98373435790,17547911706,0,0,0,0,[107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 56825750, 93826822, 93826822, 143980400, 170210400],[3669185, 3669185, 3669185, 3669185, 3669185, 3669185, 3669185, 3669185, 3191960, 3191960, 3855470, 6174287, 6174287, 6174287, 3191960, 6174287, 6174287, 6174287, 3191960, 6615098, 7116759, 4229330, 4229330, 2687102, 2234539]⟩,
⟨29424,130887315275,30536617708,0,0,0,0,[188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 188503286, 202924353, 202924353, 169452295, 107782729, 107782729, 107782729, 202924353, 107782729, 107782729, 107782729, 202924353, 100839670, 68085143, 104172621, 108258622, 145338795, 172415563],[2012462, 2012462, 2012462, 2012462, 2012462, 2012462, 2012462, 2012462, 1838276, 1838276, 2247164, 3661027, 3661027, 3661027, 1838276, 3661027, 3661027, 3661027, 1838276, 3925688, 5907813, 3786556, 3644480, 2657270, 2206778]⟩,
⟨50208,99040588855,17826534302,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124467623, 124467623, 103936881, 66110630, 66110630, 66110630, 124467623, 66110630, 66110630, 66110630, 124467623, 61851970, 50085799, 94136411, 94136411, 143167256, 170519989],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3143802, 3143802, 3794753, 6087043, 6087043, 6087043, 3143802, 6087043, 6087043, 6087043, 3143802, 6517722, 8096141, 4213693, 4213693, 2704959, 2229674]⟩,
⟨47855,99451728497,18075860910,0,0,0,0,[111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 111585549, 126006616, 126006616, 105222019, 66928062, 66928062, 66928062, 126006616, 66928062, 66928062, 66928062, 126006616, 62616745, 48475252, 94413430, 94413430, 142972951, 170797008],[3528797, 3528797, 3528797, 3528797, 3528797, 3528797, 3528797, 3528797, 3100710, 3100710, 3750067, 6012843, 6012843, 6012843, 3100710, 6012843, 6012843, 6012843, 3100710, 6439204, 8374968, 4199700, 4199700, 2709227, 2226328]⟩,
⟨47901,99606068515,17322992646,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 121359377, 121359377, 101341335, 64139578, 64459693, 64459693, 121359377, 64459693, 64459693, 64139578, 121359377, 60307381, 46769827, 93564696, 93576927, 142767199, 169960505],[3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3230833, 3230833, 3904480, 6282859, 6249993, 6249993, 3230833, 6249993, 6249993, 6282859, 3230833, 6694639, 8688320, 4242570, 4241952, 2713745, 2238701]⟩]
private theorem success : checkAll pk2_29_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_5_0 lg mn ≤ 98588430482583350 := by decide +kernel
theorem cert : Cert pk2_29_13_5_0 ![5000000000000,1490000000000,0,0] 98588430482583350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_5_0 98588430482583350 ≤ 100867336340116870 := by decide +kernel
end pk2_29_13_5_0_v

namespace pk2_29_13_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16858409243,64791894879,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142560000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11778404484,0,274904259],
![0,0,0,0],
![523572778361,470543406595,65207471406,1609228560],
![5654274246791,0,0,0],
![40500295343577,0,0,0],
![0,991614347185,68113628557,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951837,513789033]
  | some i => match i.val with
    | 1 => ![448875089306,119621035560,19643846826,401976920]
    | 3 => ![414177939807,119621051319,19643846826,437366520]
    | 4 => ![414177939807,119621051319,19643846826,437366520]
    | 5 => ![1414063684848,111341696502,19763200326,564958533]
    | 7 => ![1541862407829,112729650366,20639717137,495969912]
    | 9 => ![1387899990858,109523866098,22462049226,579563733]
    | 10 => ![1541110221408,112713796908,20629647037,496252533]
    | 12 => ![1327238383878,108655803312,22005231726,613428033]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![2076180252678,111341696502,19763200326,520649793]
    | 16 => ![2470223535878,142783882428,44742258716,361332198]
    | 17 => ![1735605847377,111364305984,19772800237,520243901]
    | 18 => ![1698669142818,112507892136,20498912137,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119620255557,19642768407,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80307075, 80307075, 80307075, 57324302, 57324302, 57324302, 80307075, 57324302, 57324302, 57324302, 80307075, 54821538, 36900977, 87799921, 94279151, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 4972884, 4972884, 4972884, 7052618, 7052618, 7052618, 4972884, 7052618, 7052618, 7052618, 4972884, 7381959, 11063389, 4533750, 4206483, 2733810, 2238701]⟩,
⟨67524,119620271316,19642768407,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171219, 5171219, 5171219, 7316835, 7316835, 7316835, 5171219, 7316835, 7316835, 7316835, 5171219, 7661342, 11330475, 4555272, 4206483, 2736079, 2238701]⟩,
⟨67524,119620271316,19642768407,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77440015, 77440015, 77440015, 55277755, 55277755, 55277755, 77440015, 55277755, 55277755, 55277755, 77440015, 52864342, 36044806, 87373834, 94279151, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171219, 5171219, 5171219, 7316835, 7316835, 7316835, 5171219, 7316835, 7316835, 7316835, 5171219, 7661342, 11330475, 4555272, 4206483, 2736079, 2238701]⟩,
⟨52162,111340916499,19762178372,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118238467, 118238467, 101872102, 64797321, 64797321, 64797321, 118238467, 64797321, 64797321, 64797321, 118238467, 60623258, 48228166, 93437087, 94411766, 143220101, 170093120],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3318220, 3318220, 3882042, 6215330, 6215330, 6215330, 3318220, 6215330, 6215330, 6215330, 3318220, 6658220, 8417745, 4249016, 4199784, 2703799, 2236492]⟩,
⟨53724,112728870363,20638691005,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95006481, 95385673, 143600556, 171067028],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4172285, 4156255, 2695444, 2223066]⟩,
⟨51492,109523086095,22461030242,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116076535, 116076535, 115783694, 73646005, 73646005, 73646005, 116076535, 73646005, 73646005, 73646005, 116076535, 68901935, 47582564, 93115792, 97410487, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3378754, 3378754, 3386954, 5445315, 5445315, 5445315, 3378754, 5445315, 5445315, 5445315, 3378754, 5833671, 8534377, 4265244, 4070656, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623619,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 94997243, 95374484, 143598317, 171055839],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4172676, 4156728, 2695493, 2223201]⟩,
⟨51440,108655023309,22004205394,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111064003, 111064003, 111064003, 72148243, 72148243, 72148243, 111064003, 72148243, 72148243, 72148243, 111064003, 67500654, 46085706, 92370856, 96902912, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3546932, 3546932, 3546932, 5564550, 5564550, 5564550, 3546932, 5564550, 5564550, 5564550, 3546932, 5960868, 8817902, 4302871, 4092114, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95253399, 95684737, 143660415, 171267325],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4161847, 4143612, 2694129, 2220647]⟩,
⟨49350,111340916499,19762190302,0,0,0,0,[121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121964776, 121994986, 121994986, 101872102, 64797321, 64797321, 64797321, 121994986, 64797321, 64797321, 64797321, 121994986, 60623258, 64566237, 94411766, 94411766, 145191214, 170093120],[3213882, 3213882, 3213882, 3213882, 3213882, 3213882, 3213882, 3213882, 3213036, 3213036, 3882042, 6215330, 6215330, 6215330, 3213036, 6215330, 6215330, 6215330, 3213036, 6658220, 6239055, 4199784, 4199784, 2660511, 2236492]⟩,
⟨29424,142783102425,44741334486,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 146695873, 146695873, 146695873, 202924353, 146695873, 146695873, 146695873, 205509985, 137246137, 74289458, 106406926, 122166275, 146364276, 173117130],[1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 2230441, 1838276, 2627468, 2627468, 2627468, 1838276, 2627468, 2627468, 2627468, 1816982, 2834993, 5394091, 3708866, 3208240, 2634750, 2198304]⟩,
⟨50208,111363525981,19771782891,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64810281, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 56162389, 94422432, 94422432, 144177328, 170103787],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6213999, 6212098, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 7202103, 4199246, 4199246, 2682777, 2236314]⟩,
⟨47855,112507112133,20497904332,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 95229223, 95229223, 144067368, 170910578],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3734684, 5987297, 5987297, 5987297, 3085875, 5987297, 5987297, 5987297, 3085875, 6412172, 7320661, 4162869, 4162869, 2685192, 2224956]⟩,
⟨54277,111966972729,20154894994,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 94562686, 94848156, 143492971, 170529511],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3796456, 6089367, 6089367, 6089367, 3145153, 6089367, 6089367, 6089367, 3145153, 6520181, 8031710, 4192161, 4178978, 2697806, 2229559]⟩]
private theorem success : checkAll pk2_29_13_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_13_8_0 lg mn ≤ 103948423378784630 := by decide +kernel
theorem cert : Cert pk2_29_13_8_0 ![5000000000000,1490000000000,0,0] 103948423378784630 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_13_8_0 103948423378784630 ≤ 106273340471242706 := by decide +kernel
end pk2_29_13_8_0_v

namespace pk2_29_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,109616585692,1542205147,165417699],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017489392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,229785270],
![0,0,0,0],
![0,359513862062,63161605825,1829130707],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1068962285396,65748523492,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104700800,124095708210,23085011446,440578224]
  | some i => match i.val with
    | 1 => ![448875073000,125137133478,18395697346,401976846]
    | 3 => ![414177910492,125137133478,18395697346,437366520]
    | 4 => ![414177910492,125137133478,18395697346,437366520]
    | 5 => ![1829428115042,119847224912,20430687509,520663538]
    | 7 => ![2008419219042,122981401440,22429622446,454971114]
    | 9 => ![1833094412042,121368159757,25636544629,500676498]
    | 10 => ![2006541144042,122945750136,22408647946,455431842]
    | 12 => ![1703874014042,120107474118,25724613410,541083834]
    | 13 => ![2010515848512,123021217344,22453038199,454456926]
    | 15 => ![3065395855662,119729059189,20328747946,524972738]
    | 16 => ![3680602368890,147203097932,46871469237,361332198]
    | 17 => ![2593744288752,121406823404,21503509167,475309838]
    | 18 => ![2570874940042,122734101564,22284164963,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136353475,18394618927,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4364990, 4293812, 2830296, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665555,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2870374, 2870374, 3470495, 5572993, 5572993, 5572993, 2870374, 5572993, 5572993, 5572993, 2843837, 5915369, 6932468, 4180536, 4180536, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596314,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2604856, 2604856, 3169046, 5091247, 5091247, 5091247, 2604856, 5091247, 5091247, 5091247, 2584732, 5406498, 6433234, 4086642, 4086642, 2779916, 2283944]⟩,
⟨51492,121367379754,25635525645,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 2354435, 2354435, 2772395, 4467549, 4467549, 4467549, 2354435, 4467549, 4467549, 4467549, 2354435, 4754035, 6920828, 4024032, 4024032, 2791378, 2289891]⟩,
⟨54930,122944970133,22407624528,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2607012, 2607012, 3172073, 5096004, 5096004, 5096004, 2607012, 5096004, 5096004, 5096004, 2586888, 5411620, 6437992, 4087627, 4087627, 2780039, 2284008]⟩,
⟨51440,120106694115,25723587078,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2762425, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4737967, 7333633, 4148122, 4148122, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976211,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2602449, 2602449, 3165667, 5085936, 5085936, 5085936, 2602449, 5085936, 5085936, 5085936, 2582325, 5400780, 6427922, 4085542, 4085542, 2779779, 2283873]⟩,
⟨49350,119728279186,20327737922,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 88756340, 94698049, 94698049, 142900710, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2884193, 2884193, 3488766, 5599601, 5599601, 5599601, 2884193, 5599601, 5599601, 5599601, 2857657, 5943753, 4485441, 4185324, 4185324, 2710813, 2275489]⟩,
⟨29424,147202317929,46870545007,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 250671240, 146945235, 158733270, 158733270, 158733270, 250671240, 158733270, 158733270, 158733270, 170456466, 149108594, 103936881, 124189961, 124189961, 144732172, 170649455],[2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1445062, 2621991, 2425676, 2425676, 2425676, 1445062, 2425676, 2425676, 2425676, 2230441, 2585963, 3794753, 3151576, 3151576, 2670592, 2228110]⟩,
⟨50208,121406043401,21502491821,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 77118094, 96003339, 96003339, 141496609, 168435895],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2724941, 2724941, 3302713, 5301299, 5301299, 5301299, 2724941, 5301299, 5301299, 5301299, 2698404, 5632653, 5193489, 4130143, 4130143, 2741649, 2264091]⟩,
⟨47855,122733321561,22283157158,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 76553780, 96870734, 96870734, 141428527, 168389318],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2619809, 2619809, 3190040, 5124238, 5124238, 5124238, 2619809, 5124238, 5124238, 5124238, 2599685, 5442019, 5232526, 4093474, 4093474, 2743144, 2264867]⟩,
⟨60285,124094928207,23083923061,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 152019763, 152019763, 126944338, 80744883, 80744883, 80744883, 152019763, 80744883, 80744883, 80744883, 153228122, 76143998, 64122992, 97760564, 97760564, 139928809, 167363309],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2537481, 2537481, 3074453, 4945904, 4945904, 4945904, 2537481, 4945904, 4945904, 4945904, 2517358, 5260874, 6284562, 4055857, 4055857, 2776079, 2281954]⟩]
private theorem success : checkAll pk2_29_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_0_0 lg mn ≤ 112152792180993017 := by decide +kernel
theorem cert : Cert pk2_29_16_0_0 ![5000000000000,1490000000000,0,0] 112152792180993017 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_0_0 112152792180993017 ≤ 114544935805412847 := by decide +kernel
end pk2_29_16_0_0_v

namespace pk2_29_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,109616585692,1542205147,165417699],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1007814795],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,229785271],
![0,0,0,0],
![0,310814471550,57772633331,2101328680],
![3200612716174,0,0,0],
![39505134318316,0,0,0],
![0,1142404285040,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104700800,124095708210,23085011414,440578224]
  | some i => match i.val with
    | 1 => ![448875073000,125137222371,18395697702,401976846]
    | 3 => ![414177910492,125137222371,18395697702,437366520]
    | 4 => ![414177910492,125137222371,18395697702,437366520]
    | 5 => ![1829428115042,119847224912,20430687702,529498261]
    | 7 => ![2008419219042,122981401440,22429622434,454971114]
    | 9 => ![1817538059042,122157953519,25457742102,505540872]
    | 10 => ![2006541144042,122945750136,22408647914,455431842]
    | 12 => ![1703874014042,120107563011,25724613702,541083834]
    | 13 => ![2010515848512,123021217344,22453038199,454456926]
    | 15 => ![3065395855662,119729043555,20328747914,534647208]
    | 16 => ![4135969578012,157398609058,50447044002,424763298]
    | 17 => ![2593744288752,121406823404,21503509302,475310161]
    | 18 => ![2570874940042,122734101564,22284165314,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136442368,18394619283,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 86562480, 86562485, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,125136442368,18394619283,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨67524,125136442368,18394619283,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,119846444909,20429665748,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 88823580, 88823585, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2870374, 2870374, 3470495, 5572993, 5572993, 5572993, 2870374, 5572993, 5572993, 5572993, 2843837, 5915369, 6932468, 4482045, 4482045, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596302,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 91044619, 91044623, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2604856, 2604856, 3169046, 5091247, 5091247, 5091247, 2604856, 5091247, 5091247, 5091247, 2584732, 5406498, 6433234, 4369860, 4369860, 2890998, 2367492]⟩,
⟨51492,122157173516,25456723118,0,0,0,0,[125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 161938617, 146945235, 139174908, 88524328, 88524328, 88524328, 161938617, 88524328, 88524328, 88524328, 161938617, 83422313, 57964802, 94409196, 94409201, 134127678, 161838272],[3120618, 3120618, 3120618, 3120618, 3120618, 3120618, 3120618, 3120618, 2372295, 2621991, 2792635, 4497160, 4497160, 4497160, 2372295, 4497160, 4497160, 4497160, 2372295, 4786657, 6970214, 4199914, 4199914, 2903478, 2373966]⟩,
⟨54930,122944970133,22407624496,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 129133695, 123457929, 78527299, 78527299, 78527299, 146945235, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 91021314, 91021318, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2607012, 3013150, 3172073, 5096004, 5096004, 5096004, 2621991, 5096004, 5096004, 5096004, 2586888, 5411620, 6437992, 4371037, 4371037, 2891121, 2367556]⟩,
⟨51440,120106783008,25723587370,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 89597356, 94705725, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2762425, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4737967, 7333633, 4442962, 4185000, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976211,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 91070636, 91070641, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2602449, 2602449, 3165667, 5085936, 5085936, 5085936, 2602449, 5085936, 5085936, 5085936, 2582325, 5400780, 6427922, 4368546, 4368545, 2890861, 2367421]⟩,
⟨49350,119728263552,20327737890,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 88756340, 88710314, 88710318, 137842536, 162734739],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2884193, 2884193, 3488766, 5599601, 5599601, 5599601, 2884193, 5599601, 5599601, 5599601, 2857657, 5943753, 4485441, 4487766, 4487766, 2821896, 2359037]⟩,
⟨29424,157397829055,50446119772,0,0,0,0,[170456466, 224409494, 202924353, 224409494, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 160076614, 115173298, 122175087, 122175092, 141029621, 166560128],[2230441, 1661338, 1838276, 1661338, 1838276, 1838276, 1838276, 2621991, 2230441, 1838276, 1445062, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2230441, 1838276, 2403305, 3404045, 3207993, 3207993, 2751904, 2295330]⟩,
⟨50208,121406043401,21502491956,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 77118094, 90015604, 90015609, 136438435, 163419140],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2724941, 2724941, 3302713, 5301299, 5301299, 5301299, 2724941, 5301299, 5301299, 5301299, 2698404, 5632653, 5193489, 4421836, 4421835, 2852731, 2347639]⟩,
⟨47855,122733321561,22283157509,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 76553780, 90883000, 90883004, 136370353, 163372563],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2619809, 2619809, 3190040, 5124238, 5124238, 5124238, 2619809, 5124238, 5124238, 5124238, 2599685, 5442019, 5232526, 4378023, 4378023, 2854226, 2348415]⟩,
⟨60285,124094928207,23083923029,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 152019763, 152019763, 126944338, 80744883, 80744883, 80744883, 152019763, 80744883, 80744883, 80744883, 153228122, 76143998, 64122992, 91772829, 91772833, 134870635, 162346554],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2537481, 2537481, 3074453, 4945904, 4945904, 4945904, 2537481, 4945904, 4945904, 4945904, 2517358, 5260874, 6284562, 4333078, 4333078, 2887162, 2365501]⟩]
private theorem success : checkAll pk2_29_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_16_16_0 lg mn ≤ 110266712967870493 := by decide +kernel
theorem cert : Cert pk2_29_16_16_0 ![5000000000000,1490000000000,0,0] 110266712967870493 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_16_16_0 110266712967870493 ≤ 112658856592290323 := by decide +kernel
end pk2_29_16_16_0_v

namespace pk2_29_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,109616585692,1542205147,165417699],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017489392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,229785270],
![0,0,0,0],
![0,359513862062,63161605825,1829130707],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1068962285396,65748523492,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085446,471453642]
  | some i => match i.val with
    | 1 => ![448875073000,125137133478,18395697346,401976846]
    | 3 => ![414177910492,125137133478,18395697346,437366520]
    | 4 => ![414177910492,125137133478,18395697346,437366520]
    | 5 => ![1829428115042,119847224912,20430687509,520663538]
    | 7 => ![2008419219042,122981401440,22429622446,454971114]
    | 9 => ![1833094412042,121368159757,25636544629,500676498]
    | 10 => ![2006541144042,122945750136,22408647946,455431842]
    | 12 => ![1703874014042,120107474118,25724613410,541083834]
    | 13 => ![2010515848512,123021217344,22453038199,454456926]
    | 15 => ![2563320584142,119729059189,20328747946,524972738]
    | 16 => ![3552518188650,147203097932,45399292846,361332198]
    | 17 => ![2134816367042,121406823404,21503509167,475309838]
    | 18 => ![2100932457042,122734101564,22284164963,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136353475,18394618927,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4364990, 4293812, 2830296, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665555,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2870374, 2870374, 3470495, 5572993, 5572993, 5572993, 2870374, 5572993, 5572993, 5572993, 2843837, 5915369, 6932468, 4180536, 4180536, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596314,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2604856, 2604856, 3169046, 5091247, 5091247, 5091247, 2604856, 5091247, 5091247, 5091247, 2584732, 5406498, 6433234, 4086642, 4086642, 2779916, 2283944]⟩,
⟨51492,121367379754,25635525645,0,0,0,0,[126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 126368006, 163011031, 163011031, 140096572, 89110567, 89110567, 89110567, 163011031, 89110567, 89110567, 89110567, 163011031, 83970788, 58348665, 98513357, 98513357, 139232163, 166886710],[3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 3090591, 2354435, 2354435, 2772395, 4467549, 4467549, 4467549, 2354435, 4467549, 4467549, 4467549, 2354435, 4754035, 6920828, 4024032, 4024032, 2791378, 2289891]⟩,
⟨54930,122944970133,22407624528,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 146945235, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2607012, 2607012, 3172073, 5096004, 5096004, 5096004, 2621991, 5096004, 5096004, 5096004, 2586888, 5411620, 6437992, 4087627, 4087627, 2780039, 2284008]⟩,
⟨51440,120106694115,25723587078,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 129133695, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3013150, 2502788, 2762425, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4737967, 7333633, 4148122, 4148122, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976211,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2602449, 2602449, 3165667, 5085936, 5085936, 5085936, 2602449, 5085936, 5085936, 5085936, 2582325, 5400780, 6427922, 4085542, 4085542, 2779779, 2283873]⟩,
⟨49350,119728279186,20327737922,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 76367375, 94698049, 94698049, 141406038, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2884193, 2884193, 3488766, 5599601, 5599601, 5599601, 2884193, 5599601, 5599601, 5599601, 2857657, 5943753, 5245421, 4185324, 4185324, 2743638, 2275489]⟩,
⟨29424,147202317929,45398368616,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 250671240, 146945235, 241966407, 153906462, 153906462, 153906462, 202924353, 153906462, 146945235, 153906462, 202924353, 144592714, 100776337, 122554210, 122554210, 144350867, 170388591],[1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1445062, 2621991, 1516750, 2506061, 2506061, 2506061, 1838276, 2506061, 2621991, 2506061, 1838276, 2673655, 3928365, 3197378, 3197378, 2678966, 2231571]⟩,
⟨50208,121406043401,21502491821,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 65793807, 96003339, 96003339, 140130385, 167501215],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2724941, 2724941, 3302713, 5301299, 5301299, 5301299, 2724941, 5301299, 5301299, 5301299, 2698404, 5632653, 6115802, 4130143, 4130143, 2771652, 2279657]⟩,
⟨47855,122733321561,22283157158,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 64957709, 96870734, 96870734, 140029514, 167432205],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2619809, 2619809, 3190040, 5124238, 5124238, 5124238, 2619809, 5124238, 5124238, 5124238, 2599685, 5442019, 6198863, 4093474, 4093474, 2773867, 2280806]⟩,
⟨54277,121704549977,21678028603,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 143341207, 143341207, 119697296, 76135290, 76135290, 76135290, 143341207, 76135290, 76135290, 76135290, 144549566, 71831342, 61016563, 96198424, 96198424, 139554033, 167106912],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2701139, 2701139, 3277372, 5261476, 5261476, 5261476, 2701139, 5261476, 5261476, 5261476, 2674603, 5589778, 6612874, 4121896, 4121896, 2784309, 2286224]⟩]
private theorem success : checkAll pk2_29_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_0_0 lg mn ≤ 109890207144815791 := by decide +kernel
theorem cert : Cert pk2_29_17_0_0 ![5000000000000,1490000000000,0,0] 109890207144815791 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_0_0 109890207144815791 ≤ 112215124237273867 := by decide +kernel
end pk2_29_17_0_0_v

namespace pk2_29_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,109616585692,1542205147,165417699],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1007814795],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,229785271],
![0,0,0,0],
![0,310814471550,57772633331,2101328680],
![3200612716174,0,0,0],
![39505134318316,0,0,0],
![0,1142404285040,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085414,471453642]
  | some i => match i.val with
    | 1 => ![448875073000,125137222371,18395697702,401976846]
    | 3 => ![414177910492,125137222371,18395697702,437366520]
    | 4 => ![414177910492,125137222371,18395697702,437366520]
    | 5 => ![1829428115042,119847224912,20430687702,529498261]
    | 7 => ![2008419219042,122981401440,22429622434,454971114]
    | 9 => ![1817538059042,122157953519,25457742102,505540872]
    | 10 => ![2006541144042,122945750136,22408647914,455431842]
    | 12 => ![1703874014042,120107563011,25924650632,541083834]
    | 13 => ![2010515848512,123021217344,22453038199,454456926]
    | 15 => ![2563320584142,119729043555,20328747914,534647208]
    | 16 => ![3552518188650,167122075150,45399292814,361332198]
    | 17 => ![2134816367042,121406823404,21503509302,475310161]
    | 18 => ![2100932457042,122734101564,22284165314,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136442368,18394619283,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 86562480, 86562485, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,125136442368,18394619283,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨67524,125136442368,18394619283,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 86562480, 86562485, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,119846444909,20429665748,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 88823580, 88823585, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2870374, 2870374, 3470495, 5572993, 5572993, 5572993, 2870374, 5572993, 5572993, 5572993, 2843837, 5915369, 6932468, 4482045, 4482045, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596302,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 146945235, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 91044619, 91044623, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2604856, 2621991, 3169046, 5091247, 5091247, 5091247, 2604856, 5091247, 5091247, 5091247, 2584732, 5406498, 6433234, 4369860, 4369860, 2890998, 2367492]⟩,
⟨51492,122157173516,25456723118,0,0,0,0,[125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 125295593, 161938617, 161938617, 139174908, 88524328, 88524328, 88524328, 161938617, 88524328, 88524328, 88524328, 161938617, 83422313, 57964802, 94409196, 94409201, 134127678, 161838272],[3120618, 3120618, 3120618, 3120618, 3120618, 3120618, 3120618, 3120618, 2372295, 2372295, 2792635, 4497160, 4497160, 4497160, 2372295, 4497160, 4497160, 4497160, 2372295, 4786657, 6970214, 4199914, 4199914, 2903478, 2373966]⟩,
⟨54930,122944970133,22407624496,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 147844681, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 91021314, 91021318, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2607012, 2607012, 3172073, 5096004, 5096004, 5096004, 2607012, 5096004, 5096004, 5096004, 2586888, 5411620, 6437992, 4371037, 4371037, 2891121, 2367556]⟩,
⟨51440,120106783008,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 141581655, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 89597356, 94927988, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2739781, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4737967, 7333633, 4442962, 4175603, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976211,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 129133695, 78672841, 78672841, 78672841, 146945235, 74205431, 62726632, 91070636, 91070641, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2602449, 2602449, 3165667, 5085936, 5085936, 5085936, 3013150, 5085936, 5085936, 5085936, 2621991, 5400780, 6427922, 4368546, 4368545, 2890861, 2367421]⟩,
⟨49350,119728263552,20327737890,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 76367375, 88710314, 88710318, 136347864, 162734739],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2884193, 2884193, 3488766, 5599601, 5599601, 5599601, 2884193, 5599601, 5599601, 5599601, 2857657, 5943753, 5245421, 4487766, 4487766, 2854720, 2359037]⟩,
⟨29424,167121295147,45398368584,0,0,0,0,[202924353, 202924353, 244899915, 170456466, 244899915, 244899915, 170456466, 202924353, 202924353, 146945235, 202924353, 153906462, 153906462, 153906462, 202924353, 153906462, 153906462, 153906462, 170456466, 144592714, 100776337, 116566475, 116566479, 139292693, 165371836],[1838276, 1838276, 1492591, 2230441, 1492591, 1492591, 2230441, 1838276, 1838276, 2621991, 1838276, 2506061, 2506061, 2506061, 1838276, 2506061, 2506061, 2506061, 2230441, 2673655, 3928365, 3365036, 3365036, 2790049, 2315119]⟩,
⟨50208,121406043401,21502491956,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 65793807, 90015604, 90015609, 135072211, 162484460],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2724941, 2724941, 3302713, 5301299, 5301299, 5301299, 2724941, 5301299, 5301299, 5301299, 2698404, 5632653, 6115802, 4421836, 4421835, 2882735, 2363205]⟩,
⟨47855,122733321561,22283157509,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 147076268, 147076268, 122816265, 78119158, 78119158, 78119158, 147076268, 78119158, 78119158, 78119158, 148284626, 73687415, 64957709, 90883000, 90883004, 134971340, 162415450],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2619809, 2619809, 3190040, 5124238, 5124238, 5124238, 2619809, 5124238, 5124238, 5124238, 2599685, 5442019, 6198863, 4378023, 4378023, 2884950, 2364354]⟩,
⟨54277,121704549977,21678028571,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 143341207, 143341207, 119697296, 76135290, 76135290, 76135290, 143341207, 76135290, 76135290, 76135290, 144549566, 71831342, 61016563, 90210689, 90210693, 134495859, 162090157],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2701139, 2701139, 3277372, 5261476, 5261476, 5261476, 2701139, 5261476, 5261476, 5261476, 2674603, 5589778, 6612874, 4411982, 4411982, 2895392, 2369771]⟩]
private theorem success : checkAll pk2_29_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_16_0 lg mn ≤ 108004127908701417 := by decide +kernel
theorem cert : Cert pk2_29_17_16_0 ![5000000000000,1490000000000,0,0] 108004127908701417 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_16_0 108004127908701417 ≤ 110329045001159493 := by decide +kernel
end pk2_29_17_16_0_v

namespace pk2_29_17_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,109616585692,1542205147,165417699],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017489392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,231367183],
![0,0,0,0],
![0,359513862062,63161605825,1827548794],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1068962285396,65748523492,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807611512042,119749654915,20187043846,536253341]
  | some i => match i.val with
    | 1 => ![448875073000,125137133478,18395697346,401976846]
    | 3 => ![414177910492,125137133478,18395697346,437366520]
    | 4 => ![414177910492,125137133478,18395697346,437366520]
    | 5 => ![1829428115042,119847224912,20430687509,520663538]
    | 7 => ![2008419219042,122981401440,22429622446,454971114]
    | 9 => ![1822733569216,121894176577,25517459949,503916174]
    | 10 => ![2006541144042,122945750136,22408647946,455431842]
    | 12 => ![1703874014042,120107474118,25724613410,541083834]
    | 13 => ![2010515848512,123021217344,22453038199,454456926]
    | 15 => ![2334316326510,119729059189,20328747946,524972738]
    | 16 => ![3282405136602,147203097932,42294661023,361332198]
    | 17 => ![1925491988862,121406823404,21503509167,475309838]
    | 18 => ![1876727262342,120480922555,22537175194,487269378]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136353475,18394618927,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 91141026, 92550215, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4364990, 4293812, 2830296, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618927,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 90631074, 92550215, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4390748, 4293812, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665555,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 135635049, 135635049, 113262257, 72042183, 72042183, 72042183, 135635049, 72042183, 72042183, 72042183, 136843408, 68001901, 58258197, 94811315, 94811315, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2870374, 2870374, 3470495, 5572993, 5572993, 5572993, 2870374, 5572993, 5572993, 5572993, 2843837, 5915369, 6932468, 4180536, 4180536, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596314,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 147974153, 147974153, 123566045, 78596068, 78596068, 78596068, 147974153, 78596068, 78596068, 78596068, 149182512, 74133603, 62674894, 97032354, 97032354, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2604856, 2604856, 3169046, 5091247, 5091247, 5091247, 2604856, 5091247, 5091247, 5091247, 2584732, 5406498, 6433234, 4086642, 4086642, 2779916, 2283944]⟩,
⟨51492,121893396574,25516440965,0,0,0,0,[125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 125653767, 162296791, 162296791, 139482734, 88720125, 88720125, 88720125, 162296791, 88720125, 88720125, 88720125, 162296791, 83605498, 58093008, 99737727, 99737727, 139201319, 166865608],[3110589, 3110589, 3110589, 3110589, 3110589, 3110589, 3110589, 3110589, 2366330, 2366330, 2785875, 4487271, 4487271, 4487271, 2366330, 4487271, 4487271, 4487271, 2366330, 4775761, 6953720, 3972272, 3972272, 2792055, 2290242]⟩,
⟨54930,122944970133,22407624528,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 147844681, 146945235, 123457929, 78527299, 78527299, 78527299, 147844681, 78527299, 78527299, 78527299, 149053040, 74069264, 62628550, 97009049, 97009049, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2607012, 2621991, 3172073, 5096004, 5096004, 5096004, 2607012, 5096004, 5096004, 5096004, 2586888, 5411620, 6437992, 4087627, 4087627, 2780039, 2284008]⟩,
⟨51440,120106694115,25723587078,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140550535, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84240938, 55160083, 95578054, 95578054, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2762425, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4737967, 7333633, 4148122, 4148122, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976211,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 148118695, 148118695, 123686745, 78672841, 78672841, 78672841, 148118695, 78672841, 78672841, 78672841, 149327054, 74205431, 62726632, 97058371, 97058371, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2602449, 2602449, 3165667, 5085936, 5085936, 5085936, 2602449, 5085936, 5085936, 5085936, 2582325, 5400780, 6427922, 4085542, 4085542, 2779779, 2283873]⟩,
⟨49350,119728279186,20327737922,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 135005791, 135005791, 112736794, 71707954, 71707954, 71707954, 135005791, 71707954, 71707954, 71707954, 136214150, 67689203, 70716577, 94698049, 94698049, 140724295, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2884193, 2884193, 3488766, 5599601, 5599601, 5599601, 2884193, 5599601, 5599601, 5599601, 2857657, 5943753, 5678523, 4185324, 4185324, 2758609, 2275489]⟩,
⟨29424,147202317929,42293736793,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 250671240, 170456466, 170456466, 143727342, 143727342, 143727342, 202924353, 143727342, 143727342, 143727342, 202924353, 135069305, 94111156, 119104619, 119104619, 143546744, 169838463],[2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 1445062, 2230441, 2230441, 2692659, 2692659, 2692659, 1838276, 2692659, 2692659, 2692659, 1838276, 2882799, 4214968, 3293967, 3293967, 2696626, 2240733]⟩,
⟨50208,121406043401,21502491821,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 142257405, 142257405, 118792266, 75559631, 75559631, 75559631, 142257405, 75559631, 75559631, 75559631, 143465764, 71292765, 60628624, 96003339, 96003339, 139507230, 167074892],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2724941, 2724941, 3302713, 5301299, 5301299, 5301299, 2724941, 5301299, 5301299, 5301299, 2698404, 5632653, 6657601, 4130143, 4130143, 2785337, 2286757]⟩,
⟨47855,120480142552,22536167389,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 148638059, 148638059, 124120441, 78948700, 78948700, 78948700, 148638059, 78948700, 78948700, 78948700, 149846418, 74463520, 59425328, 96448120, 96448120, 139362058, 166975575],[3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 2593799, 2593799, 3153523, 5066852, 5066852, 5066852, 2593799, 5066852, 5066852, 5066852, 2573676, 5380234, 6796336, 4111340, 4111340, 2788525, 2288411]⟩,
⟨47901,119748874912,20186020477,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 134131075, 134131075, 112006361, 71243351, 71243351, 71243351, 134131075, 71243351, 71243351, 71243351, 135339434, 67254528, 57719860, 94540600, 94540600, 139156301, 166834810],[3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 2903403, 2903403, 3514165, 5636587, 5636587, 5636587, 2903403, 5636587, 5636587, 5636587, 2876866, 5983209, 7001727, 4193277, 4193277, 2793044, 2290755]⟩]
private theorem success : checkAll pk2_29_17_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_17_1_0 lg mn ≤ 108376335661149574 := by decide +kernel
theorem cert : Cert pk2_29_17_1_0 ![5000000000000,1490000000000,0,0] 108376335661149574 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_17_1_0 108376335661149574 ≤ 110655241518683094 := by decide +kernel
end pk2_29_17_1_0_v

namespace pk2_29_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,110793512758,1275895400,172874444],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031233192],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,232758220],
![0,0,0,0],
![0,413376411996,70088254304,1523392538],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,993611798960,62743035513,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085108,471453642]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007061,401977638]
    | 3 => ![414177910492,123960617939,18662007061,437366520]
    | 4 => ![414177910492,123960617939,18662007061,437366520]
    | 5 => ![1829428115042,119847224912,20430687806,520663212]
    | 7 => ![2008419219042,122981401440,22429622360,454971114]
    | 9 => ![1852666704114,120148165185,25350486674,494556138]
    | 10 => ![2006541144042,122945750136,22408647906,455431842]
    | 12 => ![1703874014042,120107394579,25924650632,541083834]
    | 13 => ![2010515848512,123021217344,22453038206,454456926]
    | 15 => ![2563320584142,119729041380,20328747792,524972642]
    | 16 => ![3541494640194,166761468596,45538899506,297801468]
    | 17 => ![2134816367042,121406823404,21503509406,475309566]
    | 18 => ![2100932457042,122734101564,22284164914,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928642,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4130335, 3950765, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928642,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3950765, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928642,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3950765, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665852,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2906476, 2906476, 3518227, 5642503, 5642503, 5642503, 2906476, 5642503, 5642503, 5642503, 2879939, 5989520, 6932468, 3867686, 3867686, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596228,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2635497, 2635497, 3207483, 5151648, 5151648, 5151648, 2635497, 5151648, 5151648, 5151648, 2612109, 5471531, 6433234, 3777512, 3777512, 2683430, 2216621]⟩,
⟨51492,120147385182,25349467690,0,0,0,0,[127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 127717268, 164360292, 164360292, 137249316, 87299525, 87299525, 87299525, 146945235, 87299525, 87299525, 87299525, 164360292, 82276409, 58831623, 103549314, 105349163, 143683936, 171283417],[3052811, 3052811, 3052811, 3052811, 3052811, 3052811, 3052811, 3052811, 2331965, 2331965, 2834923, 4559026, 4559026, 4559026, 2621991, 4559026, 4559026, 4559026, 2331965, 4854812, 6864787, 3811138, 3745646, 2693613, 2220453]⟩,
⟨54930,122944970133,22407624488,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2638340, 2638340, 3210510, 5156406, 5156406, 5156406, 2638340, 5156406, 5156406, 5156406, 2614265, 5476652, 6437992, 3778323, 3778323, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2769927, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4750058, 7333633, 3888383, 3748653, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976218,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2632322, 2632322, 3204103, 5146337, 5146337, 5146337, 2632322, 5146337, 5146337, 5146337, 2609702, 5465812, 6427922, 3776608, 3776608, 2683293, 2216570]⟩,
⟨49350,119728261377,20327737768,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 76367375, 102098410, 102098410, 145799544, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2920295, 2920295, 3536498, 5669111, 5669111, 5669111, 2920295, 5669111, 5669111, 5669111, 2893758, 6017905, 5245421, 3872474, 3872474, 2647152, 2214063]⟩,
⟨29424,166760688593,45537975276,0,0,0,0,[202924353, 244139983, 244139983, 202924353, 202924353, 244139983, 244139983, 244139983, 250671240, 202924353, 202924353, 153491042, 153491042, 153491042, 170456466, 153491042, 153491042, 153491042, 146945235, 144204055, 100504325, 124288433, 130109690, 148711556, 174722985],[1838276, 1498850, 1498850, 1838276, 1838276, 1498850, 1498850, 1498850, 1445062, 1838276, 1838276, 2512979, 2512979, 2512979, 2230441, 2512979, 2512979, 2512979, 2621991, 2682190, 3939864, 3148819, 2991717, 2592575, 2178908]⟩,
⟨50208,121406043401,21502492060,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 65793807, 103403701, 103403701, 144523891, 171858060],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2761042, 2761042, 3341150, 5362484, 5362484, 5362484, 2761042, 5362484, 5362484, 5362484, 2734505, 5697686, 6115802, 3817293, 3817293, 2675166, 2213512]⟩,
⟨47855,122733321561,22283157109,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 145432380, 145432380, 121443534, 77246011, 77246011, 77246011, 145432380, 77246011, 77246011, 77246011, 146640739, 72870514, 64957709, 104271096, 104271096, 144423020, 171789050],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2655215, 2655215, 3228477, 5184640, 5184640, 5184640, 2655215, 5184640, 5184640, 5184640, 2628678, 5507051, 6198863, 3783132, 3783132, 2677382, 2214345]⟩,
⟨54277,121704549977,21678028265,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 141697320, 141697320, 118324566, 75262143, 75262143, 75262143, 141697320, 75262143, 75262143, 75262143, 142905678, 71014441, 61016563, 103598785, 103598785, 143947539, 171463757],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2737241, 2737241, 3315809, 5321878, 5321878, 5321878, 2737241, 5321878, 5321878, 5321878, 2710704, 5654810, 6612874, 3809046, 3809046, 2687824, 2218274]⟩]
private theorem success : checkAll pk2_29_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_0_0 lg mn ≤ 111536114462594447 := by decide +kernel
theorem cert : Cert pk2_29_1_0_0 ![5000000000000,1490000000000,0,0] 111536114462594447 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_0_0 111536114462594447 ≤ 113861031555052523 := by decide +kernel
end pk2_29_1_0_0_v
end
end Band78A1.Early80

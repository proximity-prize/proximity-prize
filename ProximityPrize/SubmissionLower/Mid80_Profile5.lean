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

section Prof_pk1_30_30_14_0
def pk1_30_30_14_0 : Profile := ⟨HS220, ML440, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ML273.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = (684229961094862060793602320245464628551497377 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS221, ML441, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (3423858766569474402179496553970810074808384561 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W93 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS222, ML442, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML443.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = (2788575260631380946979016068100377314171485841863 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML444.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W140 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0

section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS223, ML445, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = (690069012295980342378305940251321049632682323 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
theorem pk1_30_30_26_0_valid : pk1_30_30_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_26_0 W95 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS224, ML446, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (2755931354490925095013222359516332702243072931719 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML448.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W141 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS225, ML449, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = (852705555202316411659397285997873775535681 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML451.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W142 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS226, ML452, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (681301079896174559471661615488144070353874227 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS227, ML453, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML454.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = (3397877776823953754652672293163322416584294693 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W143 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0

section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS228, ML456, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML457.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = (2799479783908569815977581926573343103136165960963 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML458.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W144 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0

section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS229, ML459, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = (992002557182584737369878832274177030281001861802 / 734032808677497364771964995509499313235 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML461.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W145 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0

section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS230, ML462, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML463.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (8719966980579292877038387553720694214744224816353 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W146 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS231, ML465, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML466.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (248360525505539080825647911732955885870410053073 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML467.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W147 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS232, ML468, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (717278069715009736134697995247823024764540487171 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML470.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W148 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0

section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS233, ML471, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML472.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (1059366008091784765834345956536990988851228119549 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML473.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W149 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0

section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS234, ML474, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (5944725138766142438057831516333787818955175376137 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML476.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W150 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0

section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS235, ML477, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML463.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (8637017148934479699668646964998311163666393518753 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W151 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0

section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS236, ML478, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML479.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (200569884205305565697408010017641817764192181734409 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML480.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W152 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0

section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS237, ML481, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML466.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (243878625387338030995968493908238222745858509073 / 221427250397266227969395612891763193275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML467.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0

section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS238, ML482, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (702827961169851271862021928446127637722818351171 / 713904308153292347431943287358672070975 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML470.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W148 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0

section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS239, ML483, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML484.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (863405304654883738090148584816305818555032187 / 853195356375738726101448233029643325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W154 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0

section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS240, ML486, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML479.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (198971691216059178097751143093754294460921208226609 / 185277459399966844168808297838187136766825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML480.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0

section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS241, ML487, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML463.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (8575414082474856539575415099209550498580222960353 / 7141602873798295014810189561717612018600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W151 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_1_0_0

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

section Prof_pk2_13_4_4_0
def pk2_13_4_4_0 : Profile := ⟨HS242, ML488, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ML472.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (1047711352026757618870773076034294424624793058149 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML473.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W149 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0

section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS243, ML489, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML490.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (292951082588476366028477405345481216535166632260871 / 260412743820909018866623982193828091633425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0

section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS244, ML492, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML472.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (1039055969153743537083236174911217847544775935549 / 1003412829136623398846190181976207714775 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML473.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W149 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0

section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS245, ML493, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (7200961194226441721919482958712064451722131339 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0

section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS246, ML496, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (5885708310943862972279600371714278999574047425737 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML476.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W158 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0

section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS247, ML497, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (7148580510308855421708482765263360017760152139 / 6072458146909636813199829890931871800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0

section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS248, ML498, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (5841879197677671636499009258232921385991102352137 / 5081080200171869395464555935136793559400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML476.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W158 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0

section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS249, ML499, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = (980974334206799219908343382501652683986655897917 / 734032808677497364771964995509499313235 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML501.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W159 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0

section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS250, ML502, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (1031106039669122364218465989831809784297565291 / 828000224087467381703239633428454200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W160 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0

section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS251, ML505, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (7167979249495930008435201316732492759726195037 / 5796001568612271671922677433999179400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W161 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS252, ML508, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML509.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (35132990936591749863167951286629211276115493737 / 30192355140613613026816878234737048475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS253, ML511, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML512.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (245350305385831949157390077073685678940038716709 / 211346485984295291187718147643159339325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML513.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0

section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS254, ML514, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (5539150586977926117350372665978334917255598272 / 5184951473459383205869300664232438075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML516.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0

section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS255, ML517, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML518.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (35309267679911847259081561728828209451681314137 / 30192355140613613026816878234737048475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W165 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0

section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS256, ML520, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (5569422699098941169658266552979769580404561072 / 5184951473459383205869300664232438075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0

section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS257, ML523, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (1021488803818342845180504754237704153909298091 / 828000224087467381703239633428454200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W167 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS258, ML524, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (1016654560769376004689040394431103670797813291 / 828000224087467381703239633428454200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0

section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS259, ML527, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (1009512277204410059952641624734569296862048491 / 828000224087467381703239633428454200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0

section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS260, ML528, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (7050662613585711762014681279698012729457971037 / 5796001568612271671922677433999179400 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W169 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0

section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS261, ML529, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (1014346520253376900444105984541169779973533291 / 828000224087467381703239633428454200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W167 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0

section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS262, ML530, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML509.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (34782306248555840498043664816862688702285593137 / 30192355140613613026816878234737048475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0

section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS263, ML531, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML512.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (242895512569580583601520071785320020923229412509 / 211346485984295291187718147643159339325 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML513.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_16_0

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

namespace pk1_30_30_14_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![81522854234,0,0,617962507],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![39557981465,7222137062,0,182508201],
![0,0,0,0],
![303665228817,10748300378,1542720050,0],
![44727091730,83280139105,0,0],
![0,0,0,0],
![0,0,0,1626891811],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4708046844,756589594,241917261],
![0,0,0,0],
![729768195346,272094905169,7213797579,1532231161],
![5790673600102,212929787476,62881074050,0],
![0,0,0,0],
![41616449437086,947154527452,73106718373,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030485380,94188042413,25306014861,487251522]
  | some i => match i.val with
    | 1 => ![379918035609,91881628974,14747816971,451680044]
    | 3 => ![375235372762,92165416263,14684301257,457173444]
    | 4 => ![375235372762,92165416263,14684301257,457173444]
    | 5 => ![730001697868,95528379027,14807535554,790226229]
    | 7 => ![1075990728843,87162416879,15903778336,613658802]
    | 9 => ![739738216843,89004144039,17573638461,651675372]
    | 10 => ![1112691014843,86975250612,16108504576,604998366]
    | 12 => ![759521631774,115402925787,15406325221,692088865]
    | 13 => ![825490996674,90639655738,22805219981,581298395]
    | 15 => ![2583261335184,90514563523,19984453131,534754803]
    | 16 => ![2446955103564,150815340180,52916343867,229390805]
    | 17 => ![2033941350378,86910029839,15903778336,613658802]
    | 18 => ![1963033778172,86910029839,15903778336,613658802]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,91880842789,14746808900,127574842,3058623,88188923,4516796,[59617665, 59617665, 59617665, 59617665, 59617665, 59617665, 55865155, 55865155, 103761332, 103761332, 89508394, 50435046, 50435046, 50435046, 94712371, 50435046, 50435046, 50435046, 94713540, 49269102, 38966569, 87962293, 90302516, 145831568, 177992547],[6778203, 6778203, 6778203, 6778203, 6778203, 6778203, 7244665, 7244665, 3804444, 3804444, 4450109, 8045154, 8045154, 8045154, 4187216, 8045154, 8045154, 8045154, 4187167, 8242448, 10470719, 4528250, 4409974, 2648028, 2140693]⟩,
⟨50956,92164605223,14683293262,126002473,3102676,87101988,4571730,[59012689, 59012689, 59012689, 59012689, 59012689, 59012689, 55343019, 55343019, 103356773, 103356773, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 49085531, 38851026, 87906405, 90236697, 145817628, 177983010],[6847995, 6847995, 6847995, 6847995, 6847995, 6847995, 7311880, 7311880, 3821557, 3821557, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8274248, 10503302, 4531074, 4413300, 2648334, 2140808]⟩,
⟨50956,92164605223,14683293262,126002473,3102676,87101988,4571730,[59012689, 59012689, 59012689, 59012689, 59012689, 59012689, 55343019, 55343019, 103356773, 103356773, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 49085531, 38851026, 87906405, 90236697, 145817628, 177983010],[6847995, 6847995, 6847995, 6847995, 6847995, 6847995, 7311880, 7311880, 3821557, 3821557, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8274248, 10503302, 4531074, 4413300, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 85811737, 85811737, 104141704, 104141704, 89836518, 50619933, 50619933, 50619933, 95059572, 50619933, 50619933, 50619933, 99458348, 49441699, 45593450, 90364385, 90364401, 146631070, 178119937],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4647311, 4647311, 3789892, 3789892, 4433526, 8016004, 8016004, 8016004, 4172529, 8016004, 8016004, 8016004, 3986460, 8212549, 8920346, 4406847, 4406846, 2630460, 2139153]⟩,
⟨50434,87161344407,15902768062,0,0,0,0,[101297900, 101297900, 101297900, 101297900, 101297900, 101297900, 88152215, 88152215, 111124142, 111124142, 95859830, 54013873, 54013873, 54013873, 101433076, 54013873, 54013873, 54013873, 105831853, 52610031, 54130903, 91500388, 91500404, 147661075, 179244176],[3908647, 3908647, 3908647, 3908647, 3908647, 3908647, 4518651, 4518651, 3546956, 3546956, 4138678, 7501724, 7501724, 7501724, 3902929, 7501724, 7501724, 7501724, 3731087, 7702237, 7485009, 4349433, 4349432, 2611627, 2125566]⟩,
⟨53259,89002930847,17572614166,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 86897420, 86897420, 121760194, 121760194, 105034885, 59183719, 59183719, 59183719, 111141565, 59183719, 59183719, 59183719, 115540342, 57436216, 45833701, 91283898, 93230829, 146660056, 178559344],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4582699, 4582699, 3221532, 3221532, 3758816, 6828265, 6828265, 6828265, 3546350, 6828265, 6828265, 6828265, 3395793, 7042420, 8870926, 4360374, 4261976, 2629823, 2133843]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 86967597, 86967597, 112428129, 112428129, 96984698, 54647700, 54647700, 54647700, 102623343, 54647700, 54647700, 54647700, 107022120, 53201724, 55036503, 91712540, 91712555, 147770331, 179318922],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4578522, 4578522, 3501588, 3501588, 4091096, 7411194, 7411194, 7411194, 3852581, 7411194, 7411194, 7411194, 3689675, 7617725, 7355660, 4338711, 4338710, 2609807, 2124663]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 89103434, 89103434, 107955650, 107955650, 93126571, 52473770, 52473770, 52473770, 98540906, 52473770, 52473770, 52473770, 102939683, 51172305, 46321869, 90984893, 90984908, 146718951, 178599636],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4470576, 4470576, 3657196, 3657196, 4267245, 7723721, 7723721, 7723721, 4025268, 7723721, 7723721, 7723721, 3839199, 7928915, 8778405, 4375486, 4375486, 2628528, 2133356]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 96459502, 96459502, 129133695, 115173298, 133779838, 72168498, 72168498, 72168498, 129133695, 72168498, 72168498, 72168498, 135307888, 72168498, 47949694, 92307396, 98652157, 146915341, 178733993],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4113312, 4113312, 3014949, 3406077, 2912854, 5566257, 5566257, 5566257, 3014949, 5566257, 5566257, 5566257, 2879276, 5566257, 8471008, 4308646, 4020562, 2624213, 2131732]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 104537614, 104537614, 137115700, 137115700, 118281119, 66647541, 66647541, 66647541, 125157928, 66647541, 66647541, 66647541, 129556705, 64403888, 91323589, 95729067, 95729082, 152148202, 182313973],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3776117, 3776117, 2839551, 2839551, 3319005, 6041910, 6041910, 6041910, 3126338, 6041910, 6041910, 6041910, 3005653, 6259456, 4358368, 4144210, 4144209, 2536855, 2088465]⟩,
⟨0,150814554372,0,0,0,0,0,[250671239, 250671239, 250671239, 250671239, 250671239, 250671239, 235609447, 235609447, 146945235, 146945235, 202924353, 168603860, 168603860, 168603860, 170456466, 168603860, 168603860, 168603860, 146945235, 159582764, 87960161, 111660305, 129855394, 151742420, 182036364],[1445925, 1445925, 1445925, 1445925, 1445925, 1445925, 1570038, 1570038, 2623556, 2623556, 1839373, 2262643, 2262643, 2262643, 2231772, 2262643, 2262643, 2262643, 2623556, 2412968, 4528358, 3528302, 2999090, 2543617, 2091820]⟩,
⟨46734,86909082679,13804167188,0,0,0,0,[101297900, 101297900, 101297900, 101297900, 101297900, 101297900, 86121592, 86121592, 111124142, 111124142, 95859830, 54013873, 54013873, 54013873, 101433076, 54013873, 54013873, 54013873, 105831853, 52610031, 77768835, 91500388, 91500404, 150512883, 179337984],[3908647, 3908647, 3908647, 3908647, 3908647, 3908647, 4628871, 4628871, 3546956, 3546956, 4138678, 7501724, 7501724, 7501724, 3902929, 7501724, 7501724, 7501724, 3731087, 7702237, 5151545, 4349433, 4349432, 2564106, 2124432]⟩,
⟨44896,86909082679,12633732522,0,0,0,0,[101297900, 101297900, 101297900, 101297900, 101297900, 101297900, 86121592, 86121592, 111124142, 111124142, 95859830, 54013873, 54013873, 54013873, 101433076, 54013873, 54013873, 54013873, 105831853, 52610031, 76019154, 91500388, 91500404, 150301792, 179337984],[3908647, 3908647, 3908647, 3908647, 3908647, 3908647, 4628871, 4628871, 3546956, 3546956, 4138678, 7501724, 7501724, 7501724, 3902929, 7501724, 7501724, 7501724, 3731087, 7702237, 5272655, 4349433, 4349432, 2567623, 2124432]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 113134305, 113134305, 170317012, 146945235, 129133695, 81062255, 81062255, 81062255, 129133695, 81062255, 81062255, 81062255, 151982690, 79784125, 51639662, 94092219, 101243654, 147360518, 179038554],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 3477018, 3477018, 2234096, 2623556, 3014949, 4929968, 4929968, 4929968, 3014949, 4929968, 4929968, 4929968, 2539613, 5012049, 7855230, 4218441, 3910942, 2616636, 2128051]⟩]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 95185894869243129 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 95185894869243129 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 95185894869243129 ≤ 97531749072099683 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![82761790547,11087964448,0,136551321],
![0,0,0,0],
![617095415806,7521538897,7695115806,0],
![0,5285576058,0,0],
![0,90207724612,0,0],
![0,0,0,1031617584],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6573897328,588946508,0],
![0,0,0,246467411],
![331480792216,457045958798,17415098809,759348139],
![6386292467792,0,55428178904,1009885266],
![38778190834782,0,0,0],
![0,967882588699,61816981911,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001847,112342668845,28652148931,396754786]
  | some i => match i.val with
    | 1 => ![379918035611,104446414514,11935395636,451680253]
    | 3 => ![375235368612,104658281079,11887971497,457173600]
    | 4 => ![375235368612,104658281079,11887971497,457173600]
    | 5 => ![1059475219847,96882533545,16262973271,603302260]
    | 7 => ![1229270945607,97554212014,16962410606,573716325]
    | 9 => ![1068396928407,96833966195,16399923532,629271894]
    | 10 => ![1390513511819,97964581339,17282714217,562571435]
    | 12 => ![1083368437107,109493638151,16629736961,587787955]
    | 13 => ![1184513961297,99161312790,20981328226,531950160]
    | 15 => ![4380034020883,98153980982,17430553249,557427644]
    | 16 => ![5335157354095,174744588181,62847159747,288782275]
    | 17 => ![3611576685751,96932531980,16477160811,594241875]
    | 18 => ![3164552923617,96852320799,16246908307,603981620]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104445615236,11934387497,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 62286880, 62335408, 125035038, 125035038, 107859885, 60775506, 60775506, 60775506, 113923387, 60775506, 60775506, 60775506, 113923387, 58437674, 41806058, 96437980, 96438014, 139497828, 172044872],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6476934, 6471949, 3129781, 3129781, 3660527, 6644630, 6644630, 6644630, 3449564, 6644630, 6644630, 6644630, 3449564, 6914331, 9747562, 4114222, 4114221, 2787206, 2212575]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61943958, 61943958, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6512162, 6512162, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,104657486795,11886963470,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61943958, 61943958, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6512162, 6512162, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 152599226, 152599226, 131637785, 74173580, 74173580, 74173580, 139291144, 74173580, 74173580, 74173580, 129133695, 70945123, 51591892, 100922516, 100922551, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2529340, 2529340, 2959924, 5406540, 5406540, 5406540, 2791748, 5406540, 5406540, 5406540, 3014949, 5663707, 7862761, 3924526, 3924524, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 157054241, 157054241, 135480847, 76339020, 76339020, 76339020, 143357640, 76339020, 76339020, 76339020, 146781748, 72966619, 55781691, 101647322, 101647356, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2455103, 2455103, 2875476, 5250514, 5250514, 5250514, 2702390, 5250514, 5250514, 5250514, 2627149, 5502682, 7255409, 3893867, 3893865, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 89461967, 89461967, 153471520, 153471520, 132390258, 74597574, 74597574, 74597574, 140087366, 74597574, 74597574, 74597574, 115173298, 71340933, 51812043, 101064434, 101064468, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4452456, 4452456, 2514804, 2514804, 2943389, 5372767, 5372767, 5372767, 2774252, 5372767, 5372767, 5372767, 3406077, 5632178, 7828051, 3918523, 3918521, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 159094390, 159094390, 137240756, 77330672, 77330672, 77330672, 145219870, 77330672, 77330672, 77330672, 146945235, 73892351, 59760437, 101979243, 101979277, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2421106, 2421106, 2836803, 5181874, 5181874, 5181874, 2661469, 5181874, 5181874, 5181874, 2623556, 5428942, 6761732, 3879826, 3879825, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 154935300, 154935300, 133652969, 75309071, 75309071, 75309071, 141423491, 75309071, 75309071, 75309071, 144847598, 72005134, 52181473, 101302582, 101302617, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2490412, 2490412, 2915642, 5321806, 5321806, 5321806, 2744891, 5321806, 5321806, 5321806, 2669650, 5579270, 7769806, 3908449, 3908448, 2759700, 2202225]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 105941781, 105941781, 170456466, 182652442, 157529761, 84123705, 84123705, 84123705, 157529761, 84123705, 84123705, 84123705, 157529761, 84123705, 54677288, 102670488, 105812038, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3727263, 3727263, 2231772, 2084374, 2447179, 4747771, 4747771, 4747771, 2447179, 4747771, 4747771, 4747771, 2447179, 4747771, 7406968, 3850586, 3731777, 2753084, 2199736]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 160036042, 160036042, 138053059, 77788378, 77788378, 77788378, 146079400, 77788378, 77788378, 77788378, 149503508, 74319632, 133528401, 102132444, 102132478, 150563707, 178193759],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2405415, 2405415, 2818954, 5150192, 5150192, 5150192, 2642582, 5150192, 5150192, 5150192, 2580926, 5394906, 2918379, 3873346, 3873344, 2563259, 2138261]⟩,
⟨0,174743804602,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 250671239, 202924353, 170456466, 170456466, 146945235, 164142057, 218397067, 218397067, 218397067, 250671239, 218397067, 218397067, 218397067, 202924353, 170456466, 157096563, 149196285, 149196319, 153407098, 181560682],[1839373, 1839373, 1839373, 1839373, 1839373, 1445925, 1839373, 2231772, 2231772, 2623556, 2336993, 1711873, 1711873, 1711873, 1445925, 1711873, 1711873, 1711873, 1839373, 2231772, 2454397, 2586045, 2586045, 2515878, 2097569]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95319519, 95319519, 153963477, 153963477, 132814638, 74836699, 74836699, 74836699, 140536420, 74836699, 74836699, 74836699, 129133695, 71564162, 114566319, 101144472, 101144507, 148276019, 177134434],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4161534, 4161534, 2506606, 2506606, 2934063, 5354502, 5354502, 5354502, 2764384, 5354502, 5354502, 5354502, 3014949, 5614396, 3427195, 3915137, 3915136, 2601380, 2151064]⟩,
⟨44896,96851508104,10500986880,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 92371274, 92371274, 146945235, 146945235, 131549514, 74123842, 74123842, 74123842, 139197742, 74123842, 74123842, 74123842, 142621850, 70898692, 103535776, 100905869, 100905903, 146945235, 176878598],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4305418, 4305418, 2623556, 2623556, 2961863, 5410502, 5410502, 5410502, 2793800, 5410502, 5410502, 5410502, 2718559, 5667405, 3813985, 3925230, 3925229, 2623556, 2154156]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 137512428, 137512428, 129133695, 170456466, 170456466, 100982994, 100982994, 100982994, 189100408, 100982994, 100982994, 100982994, 115173298, 100982994, 63995949, 107177889, 113761075, 142174936, 173876374],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2830834, 2830834, 3014949, 2231772, 2231772, 3921968, 3921968, 3921968, 2006446, 3921968, 3921968, 3921968, 3406077, 3921968, 6301363, 3684256, 3455211, 2728379, 2190440]⟩]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 104530538478885036 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 104530538478885036 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 104530538478885036 ≤ 106982447850878214 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![80556498674,11071912160,0,139808813],
![0,0,0,0],
![193941303349,487487568,6058656271,0],
![0,0,0,0],
![0,6522823611,0,0],
![0,63474718625,0,1233017071],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,353629239],
![0,7605254708,0,0],
![641767065332,490953956949,18938586300,682571460],
![5790673600103,0,48105533370,1125148276],
![0,0,0,0],
![39488882833686,965489095220,69870634702,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,110919896237,28942583703,396754786]
  | some i => match i.val with
    | 1 => ![379918035610,104597592025,11901556226,451680273]
    | 3 => ![375235372545,104788234213,11858882759,457173631]
    | 4 => ![375235372545,104788234213,11858882759,457173631]
    | 5 => ![1059475219846,96882533544,16262973223,609065717]
    | 7 => ![1229270945606,97554212014,16962410888,573715837]
    | 9 => ![1068396928406,96833966194,16399923612,647697754]
    | 10 => ![1390513511819,97964581339,17282714297,562571435]
    | 12 => ![1083368437106,109493638151,16629736875,590828182]
    | 13 => ![1184513961296,99161309408,20981328153,531950637]
    | 15 => ![4407039337586,98153990167,17430553262,557427644]
    | 16 => ![5528528459927,187539461515,61220305283,227010939]
    | 17 => ![3579021542061,96932526379,16477160757,598240347]
    | 18 => ![2921468496846,96895894113,16246908387,609877282]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104596795850,11900548158,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 62151049, 62151049, 91649605, 91649605, 78364166, 55604320, 55604320, 55604320, 78364166, 55604320, 55604320, 55604320, 78364166, 51908079, 38966569, 87962293, 88087337, 139497828, 172044872],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6490888, 6490888, 4341891, 4341891, 5110337, 7278243, 7278243, 7278243, 5110337, 7278243, 7278243, 7278243, 5110337, 7812910, 10470719, 4528250, 4521930, 2787206, 2212575]⟩,
⟨50956,104787443483,11857874764,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51784745, 38851026, 87906405, 88043116, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7832355, 10503302, 4531074, 4524165, 2787512, 2212690]⟩,
⟨50956,104787443483,11857874764,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51784745, 38851026, 87906405, 88043116, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7832355, 10503302, 4531074, 4524165, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 130423627, 130423627, 111517543, 69107159, 69107159, 69107159, 111517543, 69107159, 69107159, 69107159, 111517543, 64513330, 48752403, 92606906, 92606940, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2986604, 2986604, 3533269, 5818512, 5818512, 5818512, 3533269, 5818512, 5818512, 5818512, 3533269, 6248213, 8331956, 4293509, 4293507, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 146630932, 146630932, 125712144, 71272599, 71272599, 71272599, 125712144, 71272599, 71272599, 71272599, 125712144, 66534825, 52942202, 93331712, 93331746, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2630463, 2630463, 3110810, 5637621, 5637621, 5637621, 3110810, 5637621, 5637621, 5637621, 3110810, 6052148, 7654793, 4256877, 4256875, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86967597, 86967597, 131295921, 131295921, 112263390, 69531153, 69531153, 69531153, 112263390, 69531153, 69531153, 69531153, 112263390, 64909140, 48972554, 92748823, 92748858, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4578522, 4578522, 2967436, 2967436, 3507319, 5780002, 5780002, 5780002, 3507319, 5780002, 5780002, 5780002, 3507319, 6207552, 8293819, 4286336, 4286335, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 148671081, 148671081, 128249220, 72264251, 72264251, 72264251, 135705570, 72264251, 72264251, 72264251, 135705570, 67460558, 56920948, 93663632, 93663667, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2594797, 2594797, 3039729, 5558630, 5558630, 5558630, 2870538, 5558630, 5558630, 5558630, 2870538, 5968067, 7108751, 4240102, 4240100, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 132759701, 132759701, 113514982, 70242650, 70242650, 70242650, 113514982, 70242650, 70242650, 70242650, 113514982, 65573341, 49341984, 92980841, 92987006, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2935270, 2935270, 3463773, 5719663, 5719663, 5719663, 3463773, 5719663, 5719663, 5719663, 3463773, 6139476, 8229823, 4274610, 4274299, 2759700, 2202225]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 105757423, 105757423, 142648768, 142648768, 121970539, 83715069, 83715069, 83715069, 121970539, 83715069, 83715069, 83715069, 121970539, 78150194, 51837799, 94188057, 97496427, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3733677, 3733677, 2717967, 2717967, 3215639, 4772090, 4772090, 4772090, 3215639, 4772090, 4772090, 4772090, 3215639, 5125148, 7823991, 4213597, 4069450, 2753084, 2199736]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 149612732, 149612732, 129061523, 72721957, 72721957, 72721957, 136565100, 72721957, 72721957, 72721957, 136565100, 67887839, 131355278, 93816833, 93816868, 150644102, 178226080],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2579106, 2579106, 3016971, 5522171, 5522171, 5522171, 2851650, 5522171, 5522171, 5522171, 2851650, 5929259, 2966131, 4232359, 4232357, 2561919, 2137870]⟩,
⟨0,187538673209,0,0,0,0,0,[316326043, 250671239, 250671239, 316326043, 316326043, 316326043, 202924353, 178656514, 202924353, 170456466, 202924353, 208293944, 208293944, 208293944, 250671239, 208293944, 208293944, 208293944, 129133695, 194447815, 159028606, 139194815, 139194849, 153982761, 181954513],[1109293, 1445925, 1445925, 1109293, 1109293, 1109293, 1839373, 2132668, 1839373, 2231772, 1839373, 1795126, 1795126, 1795126, 1445925, 1795126, 1795126, 1795126, 3014949, 1941818, 2422202, 2793865, 2793864, 2506285, 2092809]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95166648, 95166648, 143540168, 143540168, 123823103, 69770278, 69770278, 69770278, 131022120, 69770278, 69770278, 69770278, 131022120, 65132369, 110923515, 92828862, 92828896, 148179103, 177166755],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4168000, 4168000, 2698379, 2698379, 3163735, 5758284, 5758284, 5758284, 2973452, 5758284, 5758284, 5758284, 2973452, 6184620, 3553937, 4282291, 4282290, 2602995, 2150673]⟩,
⟨44896,96895107979,10491634288,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458697, 94458697, 115173298, 129133695, 122557978, 69057421, 69057421, 69057421, 129683442, 69057421, 69057421, 69057421, 129683442, 64466899, 94698049, 92590258, 92590293, 146221575, 176644819],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3406077, 3014949, 3199180, 5823030, 5823030, 5823030, 3002868, 5823030, 5823030, 5823030, 3002868, 6252983, 4187822, 4294350, 4294349, 2639458, 2156981]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 137328070, 137328070, 115173298, 170456466, 153541187, 108362919, 108362919, 108362919, 153541187, 108362919, 108362919, 108362919, 146945235, 101159603, 61156460, 98695458, 105746433, 142174936, 173876374],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2834885, 2834885, 3406077, 2231772, 2513643, 3643026, 3643026, 3643026, 2513643, 3643026, 3643026, 3643026, 2623556, 3914497, 6600681, 4018731, 3734059, 2728379, 2190440]⟩]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 103008293956712978 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 103008293956712978 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 103008293956712978 ≤ 105460203328706156 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![132200515432,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92270203528,36491068080,0,427838076],
![0,0,0,0],
![333003567299,0,3160377788,0],
![0,0,0,0],
![0,58853509824,0,0],
![0,0,0,1155098676],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6810117137,0,326505903],
![641767065332,277119851985,68616733543,1703605758],
![5790673600103,211988847559,0,0],
![39488882833686,0,0,0],
![0,963363548110,68097575549,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030473851,94188042413,25306015024,487251593]
  | some i => match i.val with
    | 1 => ![379917954010,90944374731,14957606577,451680044]
    | 3 => ![375235370932,90944397795,14957606577,457173492]
    | 4 => ![375235370932,90944397795,14957606577,457173492]
    | 5 => ![730001788202,94841712947,14957606703,768950775]
    | 7 => ![1070379168042,86975687005,16108504303,604998963]
    | 9 => ![739738295042,88786252270,17621186176,651675372]
    | 10 => ![1112690950712,86975305491,16108504303,604998963]
    | 12 => ![759521626962,115402925787,15406325026,703597257]
    | 13 => ![825490954042,90639655738,22805219877,581298395]
    | 15 => ![2583261290233,90514563523,19984452858,534754803]
    | 16 => ![2537178329042,190715603830,51830086806,227010939]
    | 17 => ![2033330572742,86975305491,16108504303,604998963]
    | 18 => ![1962407265989,86975305491,16108504303,604998963]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,90943586754,14956598528,127574842,3058623,88188923,4516796,[66165167, 66165167, 66165167, 66165167, 66165167, 66165167, 50525714, 50525714, 115401124, 115401124, 78364166, 55750693, 55750693, 55750693, 78364166, 55472204, 55750693, 55750693, 78364166, 52364067, 38966569, 87962293, 89880483, 139497828, 172035335],[6085722, 6085722, 6085722, 6085722, 6085722, 6085722, 8030859, 8030859, 3399694, 3399694, 5110337, 7259400, 7259400, 7259400, 5110337, 7295250, 7259400, 7259400, 5110337, 7741017, 10470719, 4528250, 4431304, 2787206, 2212690]⟩,
⟨50956,90943586754,14956598528,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 115401124, 115401124, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 52364067, 38851026, 87906405, 89880483, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3399694, 3399694, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7741017, 10503302, 4531074, 4431304, 2787512, 2212690]⟩,
⟨50956,90943586754,14956598528,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 115401124, 115401124, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 52364067, 38851026, 87906405, 89880483, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3399694, 3399694, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7741017, 10503302, 4531074, 4431304, 2787512, 2212690]⟩,
⟨51339,94840932604,14956591272,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 68740334, 68740334, 115401124, 115401124, 96578786, 56092778, 56092778, 56092778, 96578786, 56092778, 56092778, 56092778, 96578786, 52364067, 44342952, 89880449, 89880483, 140146464, 172035335],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 5851830, 5851830, 3399694, 3399694, 4108266, 7215363, 7215363, 7215363, 4108266, 7215363, 7215363, 7215363, 4108266, 7741017, 9178645, 4431305, 4431304, 2772953, 2212690]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 122731681, 122731681, 105872911, 59655928, 59655928, 59655928, 112028313, 59655928, 59655928, 59655928, 112028313, 55690360, 52741937, 91073089, 91073123, 141159763, 173181859],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3194314, 3194314, 3729659, 6773789, 6773789, 6773789, 3515498, 6773789, 6773789, 6773789, 3515498, 7267166, 7683397, 4371029, 4371027, 2750687, 2198834]⟩,
⟨53259,88785319803,17620162040,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 69554279, 69554279, 132366599, 132366599, 97392731, 64339154, 64339154, 64339154, 97392731, 64339154, 64339154, 64339154, 97392731, 60062274, 44583203, 90679037, 92640669, 140175449, 172508456],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5777902, 5777902, 2943908, 2943908, 4073836, 6266106, 6266106, 6266106, 4073836, 6266106, 6266106, 6266106, 4073836, 6726911, 9129019, 4390944, 4291803, 2772316, 2206972]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 122731681, 122731681, 105872911, 59655928, 59655928, 59655928, 112028313, 59655928, 59655928, 59655928, 112028313, 55690360, 53786005, 91073089, 91073123, 141285725, 173268033],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3194314, 3194314, 3729659, 6773789, 6773789, 6773789, 3515498, 6773789, 6773789, 6773789, 3515498, 7267166, 7534271, 4371029, 4371027, 2747919, 2197792]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 71208144, 71208144, 118259203, 118259203, 99046596, 57481999, 57481999, 57481999, 99046596, 57481999, 57481999, 57481999, 99046596, 53660941, 45071372, 90345442, 90345476, 140234344, 172533911],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5642755, 5642755, 3319619, 3319619, 4003878, 7036526, 7036526, 7036526, 4003878, 7036526, 7036526, 7036526, 4003878, 7552134, 9028185, 4407804, 4407803, 2771022, 2206665]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 76723043, 76723043, 161597495, 161597495, 104561495, 74388284, 74388284, 74388284, 104561495, 74388284, 74388284, 74388284, 104561495, 74388284, 46699197, 91702535, 98012725, 140430734, 172683105],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5223933, 5223933, 2379395, 2379395, 3775286, 5389438, 5389438, 5389438, 3775286, 5389438, 5389438, 5389438, 3775286, 5389438, 8706892, 4339216, 4047611, 2766706, 2204861]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188608, 116188608, 147419253, 147419253, 127169332, 71655769, 71655769, 71655769, 134562898, 71655769, 71655769, 71655769, 134562898, 66892524, 90073091, 95089616, 95089650, 145663595, 176263085],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2615657, 2615657, 3069984, 5607099, 5607099, 5607099, 2895647, 5607099, 5607099, 5607099, 2895647, 6019659, 4421569, 4171258, 4171257, 2651719, 2161595]⟩,
⟨0,190714818325,0,0,0,0,0,[327800809, 327800809, 327800809, 327800809, 250671239, 327800809, 219816792, 202924353, 129133695, 146945235, 202924353, 170249063, 170249063, 170249063, 170456466, 170249063, 146945235, 170249063, 202924353, 158931929, 88935969, 112132300, 128090307, 145526406, 176169230],[1050459, 1050459, 1050459, 1050459, 1445925, 1050459, 1700174, 1839373, 3014949, 2623556, 1839373, 2235228, 2235228, 2235228, 2231772, 2235228, 2623556, 2235228, 1839373, 2423813, 4479040, 3511880, 3044181, 2654734, 2162729]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 122731681, 122731681, 105872911, 59655928, 59655928, 59655928, 112028313, 59655928, 59655928, 59655928, 112028313, 55690360, 76503265, 91073089, 91073123, 144026458, 173314110],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3194314, 3194314, 3729659, 6773789, 6773789, 6773789, 3515498, 6773789, 6773789, 6773789, 3515498, 7267166, 5239145, 4371029, 4371027, 2687694, 2197235]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 122731681, 122731681, 105872911, 59655928, 59655928, 59655928, 112028313, 59655928, 59655928, 59655928, 112028313, 55690360, 74753197, 91073089, 91073123, 143815320, 173314110],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3194314, 3194314, 3729659, 6773789, 6773789, 6773789, 3515498, 6773789, 6773789, 6773789, 3515498, 7267166, 5360370, 4371029, 4371027, 2692333, 2197235]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 89224265, 89224265, 170456466, 146945235, 117062718, 83282040, 83282040, 83282040, 115173298, 83282040, 83282040, 83282040, 117062718, 82272762, 50389164, 93487358, 100604222, 140875911, 172987666],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4464469, 4464469, 2231772, 2623556, 3353141, 4797861, 4797861, 4797861, 3406077, 4797861, 4797861, 4797861, 3353141, 4857927, 8052388, 4249011, 3937990, 2756924, 2201181]⟩]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 93776967330228269 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 93776967330228269 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 93776967330228269 ≤ 96122821533084823 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,115661311],
![0,0,0,0],
![186496672009,93496614420,3278319253,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1509397853],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1106560808,0],
![0,2977738146,0,193665666],
![729768195346,273825213866,20612362511,1715450029],
![5790673600103,210690403643,48057952076,0],
![39488882833686,0,0,0],
![0,733416148710,54886147080,0],
![37615316822010,231199130055,13942249622,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,110919900571,28942583699,396754786]
  | some i => match i.val with
    | 1 => ![379918035610,99763810829,12983544765,451680044]
    | 3 => ![375235373555,99919378389,12948702475,457173642]
    | 4 => ![375235373555,99919378389,12948702475,457173642]
    | 5 => ![1059475219846,96882533545,16262973241,611470497]
    | 7 => ![1229270945606,97554212014,16962410926,576120617]
    | 9 => ![1068396928406,96833966195,16399923650,604548552]
    | 10 => ![1390513511819,97964581339,17282714335,562571435]
    | 12 => ![1083368437106,109493638151,16629736835,592933812]
    | 13 => ![1184513961296,99161312194,20981328185,531950637]
    | 15 => ![4407039337586,98153980982,17430553577,557427644]
    | 16 => ![5302429624846,170184837240,63942458381,290521996]
    | 17 => ![3579021542061,96932524446,16477160676,600645127]
    | 18 => ![3479387722645,96672351097,16246908425,612282062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99762904992,12982536564,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 73917747, 73917747, 83045662, 83045662, 89350850, 50346275, 50346275, 50346275, 94545667, 50346275, 50346275, 50346275, 94713540, 50197709, 38966569, 87962293, 89159262, 139497828, 172044872],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 5426919, 5426919, 4811929, 4811929, 4458071, 8059150, 8059150, 8059150, 4195523, 8059150, 8059150, 8059150, 4187167, 8082574, 10470719, 4528250, 4467754, 2787206, 2212575]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 87906405, 89123156, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 4531074, 4469579, 2787512, 2212690]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 87906405, 89123156, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 4531074, 4469579, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552116, 94552116, 121819684, 121819684, 107369688, 60499304, 60499304, 60499304, 113612112, 60499304, 60499304, 60499304, 120045605, 59675827, 48752403, 92557599, 92557633, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195197, 4195197, 3219865, 3219865, 3677583, 6676493, 6676493, 6676493, 3460394, 6676493, 6676493, 6676493, 3269569, 6771493, 8331956, 4296001, 4295999, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618612, 98618612, 128921779, 128921779, 111212751, 62664745, 62664745, 62664745, 117678608, 62664745, 62664745, 62664745, 124112101, 61697322, 52942202, 93282405, 93282439, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021981, 4021981, 3020886, 3020886, 3543873, 6438116, 6438116, 6438116, 3335886, 6438116, 6438116, 6438116, 3155639, 6538285, 7654793, 4259369, 4259367, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348338, 95348338, 122691978, 122691978, 108122162, 60923298, 60923298, 60923298, 114408334, 60923298, 60923298, 60923298, 120841827, 60071636, 48972554, 92699516, 92699551, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160314, 4160314, 3195426, 3195426, 3651402, 6627580, 6627580, 6627580, 3432692, 6627580, 6627580, 6627580, 3247262, 6725831, 8293819, 4288828, 4288827, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480842, 100480842, 130961928, 130961928, 112972659, 63656396, 63656396, 63656396, 103936881, 63656396, 63656396, 63656396, 125974330, 62623054, 56920948, 93614325, 93614360, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943209, 3943209, 2974775, 2974775, 3482642, 6336245, 6336245, 6336245, 3797018, 6336245, 6336245, 6336245, 3103465, 6442399, 7108751, 4242594, 4242592, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684463, 96684463, 124155758, 124155758, 109384873, 61634795, 61634795, 61634795, 115744459, 61634795, 61634795, 61634795, 122177952, 60735837, 49341984, 92937665, 92937699, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103796, 4103796, 3154415, 3154415, 3607470, 6545499, 6545499, 6545499, 3390075, 6545499, 6545499, 6545499, 3209828, 6649206, 8229823, 4276792, 4276791, 2759700, 2202225]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 109302485, 109302485, 134044825, 134044825, 133294715, 75107214, 75107214, 75107214, 129133695, 75107214, 75107214, 75107214, 147477901, 73312691, 51837799, 94188057, 97447120, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3610336, 3610336, 2907031, 2907031, 2923514, 5335778, 5335778, 5335778, 3014949, 5335778, 5335778, 5335778, 2614680, 5475115, 7823991, 4213597, 4071536, 2753084, 2199736]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340372, 101340372, 131903579, 131903579, 113784963, 64114103, 64114103, 64114103, 120400368, 64114103, 64114103, 64114103, 126833861, 63050335, 131355278, 93767526, 93767561, 150644102, 177015170],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2954083, 2954083, 3454380, 6289225, 6289225, 6289225, 3259630, 6289225, 6289225, 6289225, 3079383, 6398505, 2966131, 4234851, 4234849, 2561919, 2152505]⟩,
⟨0,170184048542,0,0,0,0,0,[202924353, 250671239, 202924353, 202924353, 250671239, 202924353, 170456466, 170456466, 202924353, 250671239, 170456466, 202924353, 202924353, 202924353, 129133695, 202924353, 202924353, 202924353, 129133695, 170456466, 153449500, 141966392, 141966426, 153309668, 181494027],[1839373, 1445925, 1839373, 1839373, 1445925, 1839373, 2231772, 2231772, 1839373, 1445925, 2231772, 1839373, 1839373, 1839373, 3014949, 1839373, 1839373, 1839373, 3014949, 2231772, 2515171, 2732962, 2732961, 2517501, 2098375]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797392, 95797392, 125831015, 125831015, 108546542, 61162423, 61162423, 61162423, 114857388, 61162423, 61162423, 61162423, 121290881, 60294865, 110923515, 92779555, 92779589, 148179103, 175955844],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141319, 4141319, 3107480, 3107480, 3636637, 6599993, 6599993, 6599993, 3417068, 6599993, 6599993, 6599993, 3234681, 6700078, 3553937, 4284783, 4284782, 2602995, 2165308]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458714, 94458714, 124364438, 124364438, 107281418, 60449567, 60449567, 60449567, 113518710, 60449567, 60449567, 60449567, 119952203, 59629396, 108464999, 92540951, 92540986, 147882494, 175700008],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199918, 4199918, 3148569, 3148569, 3680654, 6682231, 6682231, 6682231, 3463644, 6682231, 6682231, 6682231, 3272186, 6776850, 3639474, 4296842, 4296841, 2607938, 2168400]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 141167312, 141167312, 170967790, 170967790, 170456466, 99755064, 99755064, 99755064, 170456466, 99755064, 99755064, 99755064, 170456466, 96322100, 61156460, 98695458, 105697126, 142174936, 173876374],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2750521, 2750521, 2225592, 2225592, 2231772, 3973909, 3973909, 3973909, 2231772, 3973909, 3973909, 3973909, 2231772, 4119124, 6600681, 4018731, 3735775, 2728379, 2190440]⟩]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 102501409969525567 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 102501409969525567 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 102501409969525567 ≤ 104953319341518745 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![132200515432,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92270203528,36219273403,0,427838076],
![0,0,0,0],
![401572004371,0,4734107658,0],
![0,0,0,0],
![356790967259,0,0,0],
![0,91325635976,0,995011757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6739117413,507161099,0],
![0,0,0,246405158],
![331480792216,218485472935,4785082724,1587916412],
![6386292467792,235045176312,69482454544,0],
![40905757438182,0,0,0],
![0,950762962880,65779625204,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030471122,94188042413,25306014861,487251078]
  | some i => match i.val with
    | 1 => ![379918035609,90915758018,14964014884,451680044]
    | 3 => ![375235370932,91216176667,14896769824,457173492]
    | 4 => ![375235370932,91216176667,14896769824,457173492]
    | 5 => ![730001788202,95120078356,14896769824,733298935]
    | 7 => ![1076730253041,86996021231,15940282771,612114358]
    | 9 => ![739738295041,88841699421,17609088641,651675372]
    | 10 => ![1112690950712,86975261291,16108504444,604998448]
    | 12 => ![759521667041,115402925787,15406325095,673713583]
    | 13 => ![825490954041,90639655738,22805219849,581298395]
    | 15 => ![2583261290232,90514563523,19984452999,534754803]
    | 16 => ![2828687975041,180355058088,48320410429,227010939]
    | 17 => ![2033138225886,86996021231,15940282771,612114358]
    | 18 => ![1962210027992,86996021231,15940282771,612114358]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,90914957667,14963006686,127574842,3058623,88188923,4516796,[66165167, 66165167, 66165167, 66165167, 66165167, 66165167, 50525714, 50525714, 125465697, 125465697, 108231375, 60837123, 60837123, 60837123, 113923387, 60837123, 60837123, 60837123, 113923387, 58382204, 41806058, 96444724, 97899224, 145831568, 177992547],[6085722, 6085722, 6085722, 6085722, 6085722, 6085722, 8030859, 8030859, 3117715, 3117715, 3647602, 6637521, 6637521, 6637521, 3449564, 6637521, 6637521, 6637521, 3449564, 6920731, 9747562, 4113937, 4052412, 2648028, 2140693]⟩,
⟨50956,91215381431,14895761678,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 125037385, 125037385, 107861897, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58202357, 41690515, 96388836, 97829540, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3129715, 3129715, 3660457, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6943793, 9775617, 4116301, 4055359, 2648334, 2140808]⟩,
⟨50956,91215381431,14895761678,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 125037385, 125037385, 107861897, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58202357, 41690515, 96388836, 97829540, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3129715, 3129715, 3660457, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6943793, 9775617, 4116301, 4055359, 2648334, 2140808]⟩,
⟨51339,95119298013,14895754423,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 68740334, 68740334, 125037385, 125037385, 107861897, 60776640, 60776640, 60776640, 114132937, 60776640, 60776640, 60776640, 117081548, 58202357, 47182441, 97829524, 97829540, 146480204, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 5851830, 5851830, 3129715, 3129715, 3660457, 6644499, 6644499, 6644499, 3442273, 6644499, 6644499, 6644499, 3352613, 6943793, 8615304, 4055360, 4055359, 2633775, 2140808]⟩,
⟨50434,86995050050,15939272319,0,0,0,0,[101530411, 101530411, 101530411, 101530411, 101530411, 101530411, 92675990, 92675990, 131683963, 131683963, 113595483, 64007329, 64007329, 64007329, 120199872, 64007329, 64007329, 64007329, 123148483, 61218290, 55738143, 98910885, 98910900, 147512410, 179142469],[3898812, 3898812, 3898812, 3898812, 3898812, 3898812, 4290018, 4290018, 2958909, 2958909, 3460973, 6300194, 6300194, 6300194, 3265247, 6300194, 6300194, 6300194, 3182636, 6593548, 7261015, 4009618, 4009618, 2614105, 2126795]⟩,
⟨53259,88840686684,17608064412,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 69554279, 69554279, 142313301, 142313301, 122764747, 69173912, 69173912, 69173912, 129902233, 69173912, 69173912, 69173912, 132850844, 66041429, 47422692, 99161468, 100640233, 146509189, 178456131],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5777902, 5777902, 2725339, 2725339, 3193387, 5812449, 5812449, 5812449, 2998061, 5812449, 5812449, 5812449, 2933268, 6096961, 8569770, 3999019, 3936467, 2633138, 2135090]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 132755439, 132755439, 114519778, 64528139, 64528139, 64528139, 121177905, 64528139, 64528139, 64528139, 124126516, 61704480, 56625494, 99085208, 99085223, 147619465, 179215708],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 2935364, 2935364, 3428814, 6246692, 6246692, 6246692, 3237846, 6246692, 6246692, 6246692, 3155235, 6537460, 7146785, 4002244, 4002244, 2612321, 2125910]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 71208144, 71208144, 128282960, 128282960, 110661651, 62354210, 62354210, 62354210, 117095468, 62354210, 62354210, 62354210, 120044079, 59675061, 47910861, 98357561, 98357576, 146568084, 178496423],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5642755, 5642755, 3038784, 3038784, 3563047, 6470017, 6470017, 6470017, 3352223, 6470017, 6470017, 6470017, 3269612, 6771581, 8477735, 4033024, 4033023, 2631844, 2134603]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 76723043, 76723043, 170456466, 170456466, 140120716, 74826964, 74826964, 74826964, 140120716, 74826964, 74826964, 74826964, 140120716, 74826964, 49538686, 100184966, 106024825, 146764474, 178630780],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5223933, 5223933, 2231772, 2231772, 2773519, 5355176, 5355176, 5355176, 2773519, 5355176, 5355176, 5355176, 2773519, 5355176, 8195748, 3955724, 3724373, 2627528, 2132979]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188608, 116188608, 157443010, 157443010, 135816199, 76527981, 76527981, 76527981, 143712490, 76527981, 76527981, 76527981, 146661101, 72906644, 92912580, 103101735, 103101750, 151997335, 182210760],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2448624, 2448624, 2868107, 5237435, 5237435, 5237435, 2694593, 5237435, 5237435, 5237435, 2629800, 5507459, 4278060, 3832345, 3832344, 2539369, 2089712]⟩,
⟨0,180354273324,0,0,0,0,0,[250671239, 307773263, 307773263, 307773263, 250671239, 250671239, 202924353, 244186429, 146945235, 115173298, 202924353, 164255403, 164255403, 164255403, 250671239, 164255403, 164255403, 164255403, 202924353, 154802475, 98968608, 124094030, 132465437, 152727967, 182710611],[1445925, 1153146, 1153146, 1153146, 1445925, 1445925, 1839373, 1499361, 2623556, 3406077, 1839373, 2335105, 2335105, 2335105, 1445925, 2335105, 2335105, 2335105, 1839373, 2492625, 4007177, 3156145, 2941737, 2527194, 2083671]⟩,
⟨46734,86995050050,13785636425,0,0,0,0,[101530411, 101530411, 101530411, 101530411, 101530411, 101530411, 92675990, 92675990, 131683963, 131683963, 113595483, 64007329, 64007329, 64007329, 120199872, 64007329, 64007329, 64007329, 103936881, 61218290, 79338009, 98910885, 98910900, 150359625, 179142469],[3898812, 3898812, 3898812, 3898812, 3898812, 3898812, 4290018, 4290018, 2958909, 2958909, 3460973, 6300194, 6300194, 6300194, 3265247, 6300194, 6300194, 6300194, 3797018, 6593548, 5042929, 4009618, 4009618, 2566660, 2126795]⟩,
⟨44896,86995050050,12615291696,0,0,0,0,[101530411, 101530411, 101530411, 101530411, 101530411, 101530411, 92675990, 92675990, 131683963, 131683963, 113595483, 64007329, 64007329, 64007329, 120199872, 64007329, 64007329, 64007329, 123148483, 61218290, 77587819, 98910885, 98910885, 150148473, 179142469],[3898812, 3898812, 3898812, 3898812, 3898812, 3898812, 4290018, 4290018, 2958909, 2958909, 3460973, 6300194, 6300194, 6300194, 3265247, 6300194, 6300194, 6300194, 3182636, 6593548, 5164074, 4009618, 4009618, 2570178, 2126795]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 89224265, 89224265, 170456466, 129133695, 152621939, 81502840, 81502840, 81502840, 129133695, 81502840, 81502840, 81502840, 115173298, 81502840, 53228653, 101969789, 108616322, 147209651, 178935341],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4464469, 4464469, 2231772, 3014949, 2528961, 4903747, 4903747, 4903747, 3014949, 4903747, 4903747, 4903747, 3406077, 4903747, 7613879, 3880226, 3634209, 2619150, 2129298]⟩]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 97207922316515910 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 97207922316515910 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 97207922316515910 ≤ 99553776519372464 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![102783945950,0,0,568210044],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![17484040607,6829684234,0,234487392],
![0,0,0,0],
![304478077960,14297393045,1644155521,0],
![44727091730,0,0,0],
![0,0,0,0],
![0,79670326208,0,1560743868],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5193848474,658331643,255951604],
![0,0,0,0],
![729768195346,271609103539,69847333047,316001478],
![5790673600102,213591363731,0,1228740389],
![39488882833686,0,0,0],
![0,963042381262,51021737637,0],
![37615316822010,0,17077869769,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030627559,94188042413,25306014910,487251350]
  | some i => match i.val with
    | 1 => ![379918035609,92323339997,14648946880,451680097]
    | 3 => ![375235372761,92618589321,14582866142,457173630]
    | 4 => ![375235372761,92618589321,14582866142,457173630]
    | 5 => ![730001683620,95528379027,14807535868,789810498]
    | 7 => ![1075926217559,87176851412,15900601018,613792795]
    | 9 => ![739738216499,89018021667,17570552501,651675372]
    | 10 => ![1112690840607,86975472277,16108504478,604998435]
    | 12 => ![759521635949,115402925787,15406325123,691722266]
    | 13 => ![825491000849,90639655738,22805219546,581298395]
    | 15 => ![2583261356559,90514566081,19984453033,534754803]
    | 16 => ![2463270928259,185775881043,52719907694,288782275]
    | 17 => ![2033950850849,86908859915,15900601018,613792795]
    | 18 => ![1963043521799,86908859915,15900601018,613792795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,92322554639,14647938836,127574842,3058623,88188923,4516796,[62100205, 62100205, 62100205, 62100205, 62100205, 62100205, 55774516, 55774516, 103777672, 103777672, 89522490, 50442988, 50442988, 50442988, 94713540, 50442988, 50442988, 50442988, 94713540, 48992534, 38966569, 87962293, 89946855, 139497828, 172044872],[6496111, 6496111, 6496111, 6496111, 6496111, 6496111, 7256333, 7256333, 3803752, 3803752, 4449397, 8043902, 8043902, 8043902, 4187167, 8043902, 8043902, 8043902, 4187167, 8290358, 10470719, 4528250, 4427949, 2787206, 2212575]⟩,
⟨50956,92617778281,14581857791,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 55252380, 55252380, 103356773, 103356773, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 48801549, 38851026, 87906405, 89878378, 139483888, 172035335],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 7324826, 7324826, 3821557, 3821557, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8323442, 10503302, 4531074, 4431410, 2787512, 2212690]⟩,
⟨50956,92617778281,14581857791,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 55252380, 55252380, 103356773, 103356773, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 48801549, 38851026, 87906405, 89878378, 139483888, 172035335],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 7324826, 7324826, 3821557, 3821557, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8323442, 10503302, 4531074, 4431410, 2787512, 2212690]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 83350325, 83350325, 104787790, 104787790, 90393856, 50933975, 50933975, 50933975, 95649313, 50933975, 50933975, 50933975, 99476822, 49450883, 45068821, 90111162, 90111196, 140234036, 172284968],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4793797, 4793797, 3767413, 3767413, 4405358, 7966491, 7966491, 7966491, 4147583, 7966491, 7966491, 7966491, 3985679, 8210959, 9028712, 4419645, 4419643, 2771029, 2209673]⟩,
⟨50434,87175819532,15899590542,0,0,0,0,[101277661, 101277661, 101277661, 101277661, 101277661, 101277661, 84494954, 81030517, 111749989, 111749989, 96399709, 54318077, 54318077, 54318077, 102004343, 54318077, 54318077, 54318077, 105831853, 52610031, 53604687, 91243872, 91243906, 141263849, 173253068],[3909503, 3909503, 3909503, 3909503, 3909503, 3909503, 4725677, 4931857, 3525182, 3525182, 4115841, 7458274, 7458274, 7458274, 3878765, 7458274, 7458274, 7458274, 3731087, 7702237, 7560169, 4362397, 4362396, 2748399, 2197973]⟩,
⟨53259,89017053422,17569528393,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 84436009, 84436009, 122386625, 122386625, 105575268, 59488207, 59488207, 59488207, 103936881, 59488207, 59488207, 59488207, 115540875, 57436481, 45309072, 91030137, 92974426, 140263022, 172568367],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4729185, 4729185, 3203981, 3203981, 3740015, 6793138, 6793138, 6793138, 3797018, 6793138, 6793138, 6793138, 3395778, 7042386, 8979086, 4373200, 4274934, 2770392, 2206248]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 81889653, 81889653, 113074215, 113074215, 97542036, 54961741, 54961741, 54961741, 103213084, 54961741, 54961741, 54961741, 107040594, 53210908, 54511874, 91459316, 91459350, 141373297, 173327945],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4880727, 4880727, 3479109, 3479109, 4067521, 7366339, 7366339, 7366339, 3827635, 7366339, 7366339, 7366339, 3689032, 7616413, 7430594, 4351509, 4351507, 2745994, 2197068]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 86642022, 86642022, 108601736, 108601736, 93683908, 52787812, 52787812, 52787812, 99130647, 52787812, 52787812, 52787812, 102958157, 51181488, 45797241, 90731669, 90731703, 140321917, 172608659],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4597898, 4597898, 3634717, 3634717, 4239077, 7676845, 7676845, 7676845, 4000322, 7676845, 7676845, 7676845, 3838418, 7927467, 8878252, 4388284, 4388283, 2769098, 2205761]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 93998091, 93998091, 146945235, 129133695, 132937115, 70904011, 70904011, 70904011, 132937115, 70904011, 70904011, 70904011, 129133695, 70904011, 47425066, 92053635, 98398951, 140518307, 172743016],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4223198, 4223198, 2623556, 3014949, 2931372, 5666981, 5666981, 5666981, 2931372, 5666981, 5666981, 5666981, 3014949, 5666981, 8569320, 4321472, 4031273, 2764782, 2204137]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 103018072, 103018072, 137761786, 137761786, 118838457, 66961583, 66961583, 66961583, 125747670, 66961583, 66961583, 66961583, 129575179, 64413072, 90798960, 95475843, 95475877, 145751168, 176322997],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3835884, 3835884, 2825354, 2825354, 3303390, 6013387, 6013387, 6013387, 3109815, 6013387, 6013387, 6013387, 3005247, 6258512, 4384883, 4154921, 4154920, 2649795, 2160871]⟩,
⟨0,185775098076,0,0,0,0,0,[318252038, 250671239, 318252038, 202924353, 318252038, 318252038, 202924353, 202924353, 146945235, 170456466, 170456466, 168309740, 168309740, 168309740, 115173298, 168309740, 168309740, 168309740, 129133695, 159024213, 87838132, 111601281, 129398628, 145393958, 176078617],[1099418, 1445925, 1099418, 1839373, 1099418, 1099418, 1839373, 1839373, 2623556, 2231772, 2231772, 2267544, 2267544, 2267544, 3406077, 2267544, 2267544, 2267544, 3014949, 2422276, 4534525, 3530356, 3009127, 2657644, 2163824]⟩,
⟨46734,86908067861,13804385938,0,0,0,0,[101277661, 101277661, 101277661, 101277661, 101277661, 101277661, 81030517, 81030517, 111749989, 111749989, 96399709, 54318077, 54318077, 54318077, 102004343, 54318077, 54318077, 54318077, 105831853, 52610031, 77244441, 91243872, 91243906, 144115877, 173499485],[3909503, 3909503, 3909503, 3909503, 3909503, 3909503, 4931857, 4931857, 3525182, 3525182, 4115841, 7458274, 7458274, 7458274, 3878765, 7458274, 7458274, 7458274, 3731087, 7702237, 5187842, 4362397, 4362396, 2685729, 2194995]⟩,
⟨44896,86908067861,12633950210,0,0,0,0,[101277661, 101277661, 101277661, 101277661, 101277661, 101277661, 81030517, 81030517, 111749989, 111749989, 96399709, 54318077, 54318077, 54318077, 102004343, 54318077, 54318077, 54318077, 105831853, 52610031, 75494766, 91243872, 91243906, 143904787, 173499485],[3909503, 3909503, 3909503, 3909503, 3909503, 3909503, 4931857, 4931857, 3525182, 3525182, 4115841, 7458274, 7458274, 7458274, 3878765, 7458274, 7458274, 7458274, 3731087, 7702237, 5308952, 4362397, 4362396, 2690367, 2194995]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 110672893, 110672893, 115173298, 146945235, 148077809, 79797768, 79797768, 79797768, 146945235, 79797768, 79797768, 79797768, 149611917, 79793309, 51115033, 93838458, 100990449, 140963484, 173047578],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 3562656, 3562656, 3406077, 2623556, 2604683, 5011105, 5011105, 5011105, 2623556, 5011105, 5011105, 5011105, 2579119, 5011414, 7937945, 4231266, 3921652, 2755000, 2200456]⟩]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 93241869290762429 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 93241869290762429 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 93241869290762429 ≤ 95587723493618983 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,115661311],
![0,0,0,0],
![513348403276,19499298295,4943673433,0],
![69271660677,107756883078,0,0],
![0,0,0,0],
![0,0,0,1260404635],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3046685511,1274068486,0],
![0,0,0,168021535],
![448717934616,213763446926,19481419203,1639782239],
![6386292467793,233663302405,55371328527,0],
![0,0,0,0],
![40905757438182,711694894407,52905330903,0],
![38408058643611,240186801324,13260678296,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,112342676534,28652149060,396754850]
  | some i => match i.val with
    | 1 => ![379918035609,99693530252,12999294751,451680044]
    | 3 => ![375235368612,99919362584,12948702130,457173542]
    | 4 => ![375235368612,99919362584,12948702130,457173542]
    | 5 => ![1059475219845,96882613814,16262973400,605913356]
    | 7 => ![1229270945606,97554212014,16962410750,576121106]
    | 9 => ![1068396928406,96834046464,16399923341,599914146]
    | 10 => ![1390513511819,97964581339,17282713990,562571541]
    | 12 => ![1083368437106,109493638151,16629737090,590192736]
    | 13 => ![1184513961296,99161312194,20981328355,531950161]
    | 15 => ![4380034020883,98153980982,17430553552,557427644]
    | 16 => ![5152928962845,159930156710,65041128802,350388918]
    | 17 => ![3611576685751,96932524446,16477160940,596646656]
    | 18 => ![3509646176863,96852318515,16246908080,606725368]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99692539816,12998286672,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 73917747, 73917747, 114286355, 114286355, 98587687, 55550914, 55550914, 55550914, 104319529, 55550914, 55550914, 55550914, 111726904, 55540502, 41806058, 96444724, 97481569, 145831568, 177992547],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 5426919, 5426919, 3436936, 3436936, 4023290, 7285118, 7285118, 7285118, 3783705, 7285118, 7285118, 7285118, 3525985, 7286458, 9747562, 4113937, 4070078, 2648028, 2140693]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 113964109, 113964109, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 97429142, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 3448147, 3448147, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4072296, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 113964109, 113964109, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 96388836, 97429142, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 3448147, 3448147, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 4116301, 4072296, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552116, 94552116, 135074116, 135074116, 116519986, 65655182, 65655182, 65655182, 123294404, 65655182, 65655182, 65655182, 130701779, 64973099, 51591892, 100863604, 100863620, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195197, 4195197, 2884413, 2884413, 3368347, 6132042, 6132042, 6132042, 3178548, 6132042, 6132042, 6132042, 2980491, 6200981, 7862761, 3927018, 3927017, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618612, 98618612, 139529131, 139529131, 120363048, 67820623, 67820623, 67820623, 127360900, 67820623, 67820623, 67820623, 129133695, 66994594, 55781691, 101588410, 101588425, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021981, 4021981, 2786518, 2786518, 3260676, 5935364, 5935364, 5935364, 3064617, 5935364, 5935364, 5935364, 3014949, 6010389, 7255409, 3896359, 3896358, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348338, 95348338, 135946410, 135946410, 117272459, 66079176, 66079176, 66079176, 124090625, 66079176, 66079176, 66079176, 131498000, 65368909, 51812043, 101005521, 101005537, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160314, 4160314, 2865245, 2865245, 3347265, 6093533, 6093533, 6093533, 3156240, 6093533, 6093533, 6093533, 2962995, 6160320, 7828051, 3921015, 3921014, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480842, 100480842, 141569280, 129133695, 115173298, 68812274, 68812274, 68812274, 115173298, 68812274, 68812274, 68812274, 136630504, 67920327, 59760437, 101920330, 101920346, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943209, 3943209, 2741688, 3014949, 3406077, 5845296, 5845296, 5845296, 3406077, 5845296, 5845296, 5845296, 2850213, 5926308, 6761732, 3882318, 3882318, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684463, 96684463, 137410190, 137410190, 118535171, 66790673, 66790673, 66790673, 125426750, 66790673, 66790673, 66790673, 132834125, 66033110, 52181473, 101243670, 101243686, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103796, 4103796, 2833080, 2833080, 3311887, 6028910, 6028910, 6028910, 3118806, 6028910, 6028910, 6028910, 2933635, 6097717, 7769806, 3910941, 3910940, 2621255, 2130343]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 109302485, 109302485, 165127332, 165127332, 142445013, 78889904, 78889904, 78889904, 150726700, 78889904, 78889904, 78889904, 129133695, 78609963, 54677288, 102670488, 105753107, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3610336, 3610336, 2320575, 2320575, 2722444, 5073946, 5073946, 5073946, 2560543, 5073946, 5073946, 5073946, 3014949, 5093323, 7406968, 3850586, 3733827, 2616238, 2127853]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340372, 101340372, 142510931, 142510931, 122935260, 69269981, 69269981, 69269981, 129133695, 69269981, 69269981, 69269981, 115173298, 68347608, 133528401, 102073532, 102073547, 156897447, 182962845],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2720996, 2720996, 3188610, 5803724, 5803724, 5803724, 3014949, 5803724, 5803724, 5803724, 3406077, 5887499, 2918379, 3875838, 3875837, 2457715, 2080623]⟩,
⟨0,159929367920,0,0,0,0,0,[170456466, 250671239, 250671239, 202924353, 170456466, 250671239, 170456466, 239133321, 170456466, 202924353, 202924353, 216671144, 216671144, 202924353, 129133695, 202924353, 170456466, 216671144, 170456466, 202924353, 152599981, 150035320, 151410931, 159198346, 187137220],[2231772, 1445925, 1445925, 1839373, 2231772, 1445925, 2231772, 1541001, 2231772, 1839373, 1839373, 1726095, 1726095, 1839373, 3014949, 1839373, 2231772, 1726095, 2231772, 1839373, 2529327, 2572064, 2549141, 2419374, 2030172]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797392, 95797392, 136438367, 136438367, 117696840, 66318301, 66318301, 66318301, 124539679, 66318301, 66318301, 66318301, 131947054, 65592138, 114566319, 101085560, 101085576, 154609759, 181903519],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141319, 4141319, 2854435, 2854435, 3335375, 6071814, 6071814, 6071814, 3143659, 6071814, 6071814, 6071814, 2953128, 6137768, 3427195, 3917629, 3917628, 2495837, 2093426]⟩,
⟨44896,96851508104,10500986880,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458714, 94458714, 134971790, 134971790, 116431716, 65605445, 65605445, 65605445, 123201001, 65605445, 65605445, 65605445, 130608376, 64926668, 112051131, 100846956, 100846972, 154306313, 181647683],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199918, 4199918, 2886662, 2886662, 3370820, 6136560, 6136560, 6136560, 3181165, 6136560, 6136560, 6136560, 2982544, 6205751, 3514704, 3927722, 3927721, 2500893, 2096518]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 144604497, 144604497, 202924353, 209697100, 138211642, 95749193, 95749193, 95749193, 146945235, 95749193, 95749193, 95749193, 129133695, 95749193, 63995949, 107177889, 113702144, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2674992, 2674992, 1839373, 1783564, 2815469, 4143358, 4143358, 4143358, 2623556, 4143358, 4143358, 4143358, 3014949, 4143358, 6301363, 3684256, 3457262, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 105858421428476950 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 105858421428476950 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 105858421428476950 ≤ 108310330800470128 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![80556498674,11071912160,0,139808813],
![0,0,0,0],
![193941303349,487487568,6058656271,0],
![0,0,0,0],
![0,69997542236,0,0],
![0,0,0,1233017071],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605254708,0,0],
![0,0,0,353629239],
![641767065332,276268493626,18938586300,682571460],
![5790673600103,214613705013,48256734419,1125148276],
![41616449437086,0,0,0],
![0,707640716328,60799423836,0],
![38408058643611,241926200308,14272917318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919896237,28942583703,396754786]
  | some i => match i.val with
    | 1 => ![379918035609,104597592025,11901556619,451680273]
    | 3 => ![375235372545,104788254523,11858882759,457173631]
    | 4 => ![375235372545,104788254523,11858882759,457173631]
    | 5 => ![1059475219845,96882613813,16262973514,604736727]
    | 7 => ![1229270945606,97554212014,16962410864,573715452]
    | 9 => ![1068396928406,96834046463,16399923419,647697754]
    | 10 => ![1390513511819,97964581339,17282714104,562571435]
    | 12 => ![1083368437106,109493638151,16629737204,590828182]
    | 13 => ![1184513961296,99161309408,20981328469,531950637]
    | 15 => ![4407039337586,98153988721,17430553579,557427644]
    | 16 => ![5629058083436,182124509696,60009962694,350388970]
    | 17 => ![3579021542061,96932526379,16477160756,590598512]
    | 18 => ![3295881304946,96867576288,16246908194,602236412]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104596795850,11900548158,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 62151049, 62151049, 91649605, 91649605, 78364166, 55604320, 55604320, 55604320, 78364166, 55604320, 55604320, 55604320, 78364166, 51908079, 38966569, 87962293, 88244004, 145831568, 177992547],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6490888, 6490888, 4341891, 4341891, 5110337, 7278243, 7278243, 7278243, 5110337, 7278243, 7278243, 7278243, 5110337, 7812910, 10470719, 4528250, 4514012, 2648028, 2140693]⟩,
⟨50956,104787443483,11857874764,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51784745, 38851026, 87906405, 88199782, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7832355, 10503302, 4531074, 4516247, 2648334, 2140808]⟩,
⟨50956,104787443483,11857874764,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51784745, 38851026, 87906405, 88199782, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7832355, 10503302, 4531074, 4516247, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 130423627, 130423627, 111517543, 69107159, 69107159, 69107159, 111517543, 69107159, 69107159, 69107159, 111517543, 64513330, 48752403, 92695663, 92763607, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2986604, 2986604, 3533269, 5818512, 5818512, 5818512, 3533269, 5818512, 5818512, 5818512, 3533269, 6248213, 8331956, 4289023, 4285589, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 146630932, 146630932, 125712144, 71272599, 71272599, 71272599, 125712144, 71272599, 71272599, 71272599, 125712144, 66534825, 52942202, 93488397, 93488412, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2630463, 2630463, 3110810, 5637621, 5637621, 5637621, 3110810, 5637621, 5637621, 5637621, 3110810, 6052148, 7654793, 4248958, 4248957, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86967597, 86967597, 131295921, 131295921, 112263390, 69531153, 69531153, 69531153, 112263390, 69531153, 69531153, 69531153, 112263390, 64909140, 48972554, 92756101, 92905524, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4578522, 4578522, 2967436, 2967436, 3507319, 5780002, 5780002, 5780002, 3507319, 5780002, 5780002, 5780002, 3507319, 6207552, 8293819, 4285969, 4278417, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 148671081, 148671081, 128249220, 72264251, 72264251, 72264251, 129133695, 72264251, 72264251, 72264251, 135705570, 67460558, 56920948, 93820317, 93820333, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2594797, 2594797, 3039729, 5558630, 5558630, 5558630, 3014949, 5558630, 5558630, 5558630, 2870538, 5968067, 7108751, 4232183, 4232182, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 132759701, 132759701, 113514982, 70242650, 70242650, 70242650, 113514982, 70242650, 70242650, 70242650, 113514982, 65573341, 49341984, 92980841, 93143673, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2935270, 2935270, 3463773, 5719663, 5719663, 5719663, 3463773, 5719663, 5719663, 5719663, 3463773, 6139476, 8229823, 4274610, 4266381, 2621255, 2130343]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 105757423, 105757423, 142648768, 142648768, 121970539, 83715069, 83715069, 83715069, 121970539, 83715069, 83715069, 83715069, 121970539, 78150194, 51837799, 94188057, 97653094, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3733677, 3733677, 2717967, 2717967, 3215639, 4772090, 4772090, 4772090, 3215639, 4772090, 4772090, 4772090, 3215639, 5125148, 7823991, 4213597, 4062823, 2616238, 2127853]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 149612732, 149612732, 129061523, 72721957, 72721957, 72721957, 136565100, 72721957, 72721957, 72721957, 136565100, 67887839, 131355278, 93973518, 93973534, 156977842, 184173755],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2579106, 2579106, 3016971, 5522171, 5522171, 5522171, 2851650, 5522171, 5522171, 5522171, 2851650, 5929259, 2966131, 4224440, 4224439, 2456376, 2065988]⟩,
⟨0,182123720999,0,0,0,0,0,[202924353, 250671239, 170456466, 250671239, 170456466, 170456466, 202924353, 250671239, 170456466, 129133695, 143767231, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 190949715, 161509226, 138097259, 138097274, 160615777, 188106933],[1839373, 1445925, 2231772, 1445925, 2231772, 2231772, 1839373, 1445925, 2231772, 3014949, 2693390, 1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 1839373, 1984096, 2380866, 2817982, 2817982, 2395754, 2018453]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95166648, 95166648, 143540168, 143540168, 123823103, 69770278, 69770278, 69770278, 131022120, 69770278, 69770278, 69770278, 129133695, 65132369, 110923515, 92985547, 92985562, 154512843, 183114430],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4168000, 4168000, 2698379, 2698379, 3163735, 5758284, 5758284, 5758284, 2973452, 5758284, 5758284, 5758284, 3014949, 6184620, 3553937, 4274372, 4274372, 2497452, 2078791]⟩,
⟨44896,96866441299,10497783566,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 92197378, 92197378, 142073591, 129133695, 122557978, 69057421, 69057421, 69057421, 129133695, 69057421, 69057421, 69057421, 115173298, 64466899, 103936881, 92746943, 92746959, 153669938, 178805902],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4314207, 4314207, 2730606, 3014949, 3199180, 5823030, 5823030, 5823030, 3014949, 5823030, 5823030, 5823030, 3406077, 6252983, 3797018, 4286432, 4286431, 2511498, 2130863]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 137328070, 137328070, 129133695, 129133695, 153541187, 108362919, 108362919, 108362919, 153541187, 108362919, 108362919, 108362919, 115173298, 101159603, 61156460, 98695458, 105903099, 148508676, 179824049],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2834885, 2834885, 3014949, 3014949, 2513643, 3643026, 3643026, 3643026, 2513643, 3643026, 3643026, 3643026, 3406077, 3914497, 6600681, 4018731, 3728609, 2597503, 2118558]⟩]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 104961247899664474 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 104961247899664474 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 104961247899664474 ≤ 107413157271657652 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559975,324031346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1129846456820,26464954418,10991474196,0],
![0,96670164844,0,0],
![0,0,0,0],
![0,0,0,816660194],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,240230394],
![0,0,0,0],
![0,52777102707,94640115766,109405905],
![11578258553436,469120904189,0,1178726769],
![40003926329514,0,0,0],
![0,562944983180,39199539724,0],
![40386598359171,235938711243,13522142353,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2978084804140,142830573420,28641852452,395141549]
  | some i => match i.val with
    | 1 => ![379917954012,113882759001,9823265929,451680227]
    | 3 => ![375235369144,113882759001,9823265929,457173444]
    | 4 => ![375235369144,113882759001,9823265929,457173444]
    | 5 => ![2475287326120,134842014896,23806179896,483519615]
    | 7 => ![2629926517810,136737546722,25293427488,452528674]
    | 9 => ![2473890948250,134824965236,25430284680,483814767]
    | 10 => ![2692105969059,137825673999,25891440932,440973764]
    | 12 => ![2450175539059,134535869198,25261055256,488826675]
    | 13 => ![2709564732430,138131224780,26059350922,438175599]
    | 15 => ![5217439571844,132422274728,21588602861,536010824]
    | 16 => ![7007277636059,334268118458,67643402449,316372939]
    | 17 => ![4155748649950,136131028412,24823104540,461173547]
    | 18 => ![4064585027320,135885175571,24629215502,465434159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 151762675, 151762675, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 125205493, 125205493, 161639452, 192827340],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 2543280, 2543280, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3125005, 3125005, 2378696, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 151500848, 151500848, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 2547643, 2547643, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 151500848, 151500848, 143864187, 81062744, 81062744, 81062744, 146945235, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 2547643, 2547643, 2691259, 4929939, 4929939, 4929939, 2623556, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 170456466, 170456466, 191195802, 107732570, 107732570, 107732570, 201584301, 107732570, 107732570, 107732570, 201584301, 100571157, 88958536, 133054595, 133107454, 164291978, 194651561],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2231772, 2231772, 1981121, 3664957, 3664957, 3664957, 1855569, 3664957, 3664957, 3664957, 1855569, 3939388, 4477899, 2928790, 2927629, 2334495, 1939356]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 210231090, 210231090, 199367492, 112337052, 112337052, 112337052, 210231090, 112337052, 112337052, 112337052, 202924353, 104869560, 92774337, 134409724, 135171294, 164752337, 194966508],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 1779163, 1779163, 1882360, 3504756, 3504756, 3504756, 1779163, 3504756, 3504756, 3504756, 1839373, 3764568, 4285047, 2899013, 2882278, 2326824, 1935550]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 170456466, 201506225, 200119455, 107818852, 107818852, 107818852, 146945235, 107818852, 107818852, 107818852, 201506225, 105265101, 88924081, 133042359, 133088921, 164287821, 194648717],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2231772, 1856512, 1873272, 3661955, 3661955, 3661955, 2623556, 3661955, 3661955, 3661955, 1856512, 3750806, 4479641, 2929059, 2928036, 2334564, 1939390]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 213707912, 213707912, 202653280, 114188487, 114188487, 114188487, 202924353, 114188487, 114188487, 114188487, 213707912, 106597923, 94308648, 134954613, 136293177, 164937444, 195093147],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 1750513, 1750513, 1842649, 3440341, 3440341, 3440341, 1839373, 3440341, 3440341, 3440341, 1750513, 3704434, 4207502, 2887039, 2857625, 2323739, 1934019]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 170456466, 200180146, 199189623, 107109314, 107109314, 107109314, 200180146, 107109314, 107109314, 107109314, 200180146, 104775999, 88338886, 132774145, 132774145, 164217220, 194600417],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2231772, 1872539, 1884510, 3686642, 3686642, 3686642, 1872539, 3686642, 3686642, 3686642, 1872539, 3767823, 4509217, 2934953, 2934953, 2335741, 1939974]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 214684131, 214684131, 203575861, 114708331, 114708331, 114708331, 202924353, 114708331, 114708331, 114708331, 170456466, 107083211, 94739451, 135107607, 136467177, 164989419, 195128704],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 1742469, 1742469, 1834004, 3422254, 3422254, 3422254, 1839373, 3422254, 3422254, 3422254, 2231772, 3687550, 4186070, 2883677, 2853802, 2322873, 1933589]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 189418946, 189418946, 179011311, 100867006, 100867006, 100867006, 189418946, 100867006, 100867006, 100867006, 189418946, 94161974, 156622563, 130472820, 130472820, 172455332, 199934870],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2002596, 2002596, 2128380, 3926874, 3926874, 3926874, 2002596, 3926874, 3926874, 3926874, 2002596, 4214915, 2462296, 2985523, 2985523, 2207614, 1875503]⟩,
⟨0,334267338115,0,0,0,0,0,[327800809, 250671239, 250671239, 327800809, 327800809, 327800809, 327800809, 327800809, 202924353, 202924353, 327800809, 243451526, 243451526, 243451526, 202924353, 243451526, 243451526, 243451526, 170456466, 227268332, 200787736, 172769181, 179559458, 177783658, 203881684],[1050459, 1445925, 1445925, 1050459, 1050459, 1050459, 1050459, 1050459, 1839373, 1839373, 1050459, 1505417, 1505417, 1505417, 1839373, 1505417, 1505417, 1505417, 2231772, 1638772, 1865196, 2203821, 2121755, 2143217, 1831484]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 208224190, 208224190, 196783300, 110880944, 110880944, 110880944, 170456466, 110880944, 110880944, 110880944, 208224190, 103510245, 130424789, 134510891, 134510891, 169294691, 198074089],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 1795701, 1795701, 1913592, 3555418, 3555418, 3555418, 2231772, 3555418, 3555418, 3555418, 1795701, 3815065, 2986578, 2896790, 2896790, 2251132, 1897992]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 202924353, 170456466, 195717976, 110280668, 110280668, 110280668, 207096928, 110280668, 110280668, 110280668, 129133695, 102949872, 128175281, 134243309, 134243309, 169023298, 197888420],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 1839373, 2231772, 1926468, 3576303, 3576303, 3576303, 1804990, 3576303, 3576303, 3576303, 3014949, 3838768, 3041801, 2902669, 2902669, 2255654, 1900236]⟩,
⟨66735,142829780352,17985204334,0,0,0,0,[166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 229698677, 202924353, 175476353, 122703693, 122703693, 122703693, 202924353, 122703693, 122703693, 122703693, 170456466, 114547089, 101365324, 137460694, 139143344, 165788800, 195675588],[2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 1618745, 1839373, 2171103, 3195098, 3195098, 3195098, 1839373, 3195098, 3195098, 3195098, 2231772, 3427864, 3905795, 2831970, 2794996, 2309553, 1926980]⟩]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 127948494067179602 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 127948494067179602 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 127948494067179602 ≤ 130370772904115465 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,20382615496,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,94881157741,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,281020712],
![0,160790070147,89232498016,668991932],
![11317857007827,378605623015,0,630454620],
![1678969016251,0,0,0],
![39409718492766,566705205451,47594470169,0],
![40386598359170,235943336340,14300446903,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933418,130304503910,26410400943,432326047]
  | some i => match i.val with
    | 1 => ![379918035609,113882886743,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965659231,121996596998,21647719678,534353699]
    | 7 => ![1962443050778,123679672425,22808244369,505448239]
    | 9 => ![1833410278388,122087294478,21724081426,532214191]
    | 10 => ![2088561803918,124512055795,23298508750,494675191]
    | 12 => ![1835623589378,122118443129,21750306898,531479407]
    | 13 => ![2019322836243,125579039640,23926958968,481983017]
    | 15 => ![4298205738306,119584645285,19438252471,598774072]
    | 16 => ![5286831491418,292116774637,62840663671,383865567]
    | 17 => ![3405964329838,122784770365,22281150503,517030719]
    | 18 => ![3331082144798,122469146819,22045552021,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 115729013, 115729013, 161639452, 192836877],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3390507, 3390507, 2378696, 1961288]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 115699550, 115699550, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 115699550, 115699550, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 170456466, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 115173298, 87833309, 63174770, 121615908, 123961384, 163635393, 194202369],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2231772, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 3406077, 4534769, 6385722, 3225574, 3159861, 2345436, 1944785]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 183435247, 97680649, 97680649, 97680649, 183435247, 91187427, 66517743, 122803118, 125164000, 164038708, 194478290],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2074914, 4061657, 4061657, 4061657, 2074914, 4365250, 6053699, 3192312, 3126168, 2338716, 1941450]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 115173298, 94324108, 94324108, 94324108, 146945235, 88054008, 63333794, 121672383, 124040515, 163654579, 194215494],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 3406077, 4206721, 4206721, 4206721, 2623556, 4523614, 6369385, 3223992, 3157644, 2345117, 1944626]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 123908318, 125672046, 164414162, 194735151],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3161348, 3111934, 2332459, 1938346]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 176968769, 176968769, 167543544, 94405301, 94405301, 94405301, 170456466, 94405301, 94405301, 94405301, 115173298, 88129804, 63388408, 121691778, 124067692, 163661168, 194220002],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2153066, 2153066, 2280312, 4202617, 4202617, 4202617, 2231772, 4202617, 4202617, 4202617, 3406077, 4519784, 6363775, 3223449, 3156883, 2345007, 1944572]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 170456466, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 123301566, 126323290, 164208038, 194594135],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2231772, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3178347, 3093688, 2335894, 1940050]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 124153898, 118981800, 118981800, 170992245, 199230898],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 3154468, 3299374, 3299374, 2225297, 1884011]⟩,
⟨0,292115994294,0,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 221620028, 221620028, 221620028, 202924353, 221620028, 221620028, 146945235, 202924353, 206888061, 148548745, 151935287, 166648372, 173935372, 201248939],[2231772, 1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1685315, 1685315, 1685315, 1839373, 1685315, 1685315, 2623556, 1839373, 1806711, 2596836, 2540403, 2295229, 2189727, 1859622]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 170456466, 89664034, 102137380, 124617789, 124617789, 168336053, 197418252],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2231772, 4442243, 3873137, 3141471, 3141471, 2267106, 1905918]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 179000989, 169165770, 95319373, 95319373, 95319373, 129133695, 95319373, 95319373, 95319373, 146945235, 88983114, 100289623, 124373645, 124373645, 168113130, 192827340],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2128505, 2253280, 4161540, 4161540, 4161540, 3014949, 4161540, 4161540, 4161540, 2623556, 4476657, 3951297, 3148311, 3148311, 2270821, 1961403]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 202924353, 202924353, 193148457, 108832837, 108832837, 108832837, 202924353, 108832837, 108832837, 108832837, 146945235, 101598284, 73093049, 125138246, 128896805, 164831988, 195021001],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 1839373, 1839373, 1957522, 3626676, 3626676, 3626676, 1839373, 3626676, 3626676, 3626676, 2623556, 3895941, 5492611, 3126889, 3021586, 2325497, 1934891]⟩]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 117419121201297728 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 117419121201297728 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 117419121201297728 ≤ 119841400038233591 := by decide +kernel
end pk2_12_0_0_0_v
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

namespace pk2_12_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![490317647931,15792489255,7068345374,0],
![0,0,0,0],
![0,0,0,0],
![0,92417859913,0,1201328630],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6527493526,598565954,0],
![0,0,0,245033621],
![331480792216,218697096822,9854653891,1356829470],
![10687274786762,461626461193,142519145780,0],
![41522187138372,0,0,0],
![0,686226598900,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1719068003371,120040444272,24718261097,463477595]
  | some i => match i.val with
    | 1 => ![379918035611,110416989676,10598993078,451680121]
    | 3 => ![375235368612,110550744118,10569040605,457173444]
    | 4 => ![375235368612,110550744118,10569040605,457173444]
    | 5 => ![1391689655269,111436925522,20010929890,580211479]
    | 7 => ![1581402726269,112900858553,20923696340,554638519]
    | 9 => ![1401735781419,111668598236,20155381675,576164319]
    | 10 => ![1761091541269,113556114083,21332253215,543191919]
    | 12 => ![1416971394231,112019964097,20374454142,570026671]
    | 13 => ![1551577506489,115165749346,22309937175,516398103]
    | 15 => ![3651023740149,109209166141,18127726570,644369887]
    | 16 => ![4107495695259,170456290497,59230503285,585846027]
    | 17 => ![2887586639019,111986443543,20353552145,570612331]
    | 18 => ![2824290279077,111557847773,20086325310,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 113923387, 58414773, 41806058, 108501210, 178844786, 160470644, 191737192],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3449564, 6916973, 9747562, 3638214, 2130393, 2398173, 1974578]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 108460176, 178813747, 160456704, 191727655],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 108460176, 178813747, 160456704, 191727655],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 148787160, 83836695, 83836695, 83836695, 129133695, 83836695, 83836695, 83836695, 146945235, 79993695, 54618959, 113051533, 186581892, 162016461, 192794739],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2592863, 4764852, 4764852, 4764852, 3014949, 4764852, 4764852, 4764852, 2623556, 4997543, 7415299, 3479898, 2036884, 2372414, 1961797]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 162744357, 86662597, 86662597, 86662597, 115173298, 82631748, 59300227, 114714020, 187527764, 162581235, 193181120],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 2360284, 4596674, 4596674, 4596674, 3406077, 4836562, 6814824, 3422056, 2025452, 2363002, 1957127]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 146945235, 158171983, 149580849, 84283913, 84283913, 84283913, 158171983, 84283913, 84283913, 84283913, 146945235, 80411185, 54866852, 113139569, 186731583, 162046369, 192815199],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2623556, 2436477, 2579637, 4738237, 4738237, 4738237, 2436477, 4738237, 4738237, 4738237, 2623556, 4968715, 7379892, 3476835, 2035075, 2371915, 1961550]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 146945235, 165119687, 156047177, 87927479, 87927479, 87927479, 165119687, 87927479, 87927479, 87927479, 129133695, 83812548, 63734142, 116288663, 187951139, 163116166, 193547085],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2623556, 2320703, 2471884, 4530009, 4530009, 4530009, 2320703, 4530009, 4530009, 4530009, 3014949, 4766289, 6328258, 3374828, 2020336, 2354089, 1952704]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 159445662, 84962157, 84962157, 84962157, 129133695, 81044343, 55242802, 113273082, 186958601, 162091725, 192846229],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2415253, 4697872, 4697872, 4697872, 3014949, 4931034, 7326194, 3472190, 2032331, 2371160, 1961175]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 170698469, 170456466, 161419067, 90954364, 90954364, 90954364, 170698469, 90954364, 90954364, 90954364, 170456466, 86638224, 58564276, 114452658, 188964283, 162492446, 193120376],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2228847, 2231772, 2382369, 4377029, 4377029, 4377029, 2228847, 4377029, 4377029, 4377029, 2231772, 4598124, 6899726, 3431150, 2008091, 2364482, 1957862]⟩,
⟨42118,109208382724,5611666356,0,0,0,0,[105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 146488717, 146488717, 138439887, 78006343, 78006343, 78006343, 146488717, 78006343, 78006343, 78006343, 149968752, 74550910, 110369197, 132850455, 184630386, 168742472, 197396234],[3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 2633588, 2633588, 2810453, 5135105, 5135105, 5135105, 2633588, 5135105, 5135105, 5135105, 2573173, 5376484, 3573223, 2933276, 2060469, 2260334, 1906185]⟩,
⟨0,170455493590,0,0,0,0,0,[146945235, 202924353, 250671239, 170456466, 146945235, 202924353, 170456466, 202924353, 115173298, 115173298, 170456466, 205259523, 205259523, 205259523, 202924353, 205259523, 205259523, 205259523, 202924353, 170456466, 121632880, 136850595, 227223937, 170101383, 198325912],[2623556, 1839373, 1445925, 2231772, 2623556, 1839373, 2231772, 1839373, 3406077, 3406077, 2231772, 1820131, 1820131, 1820131, 1839373, 1820131, 1820131, 1820131, 1839373, 2231772, 3225099, 2845377, 1639137, 2237689, 1894949]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 159429565, 159429565, 146945235, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 162909600, 80983932, 91530992, 126160328, 186936941, 166469729, 195841372],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2415521, 2415521, 2623556, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 2357531, 4934629, 4347886, 3098253, 2032593, 2298206, 1924976]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 146945235, 149201418, 84070116, 84070116, 84070116, 146945235, 84070116, 84070116, 84070116, 129133695, 80211600, 89969123, 125605652, 186660022, 166281296, 195712459],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2623556, 2585960, 4750960, 4750960, 4750960, 2623556, 4750960, 4750960, 4750960, 3014949, 4982460, 4426824, 3113794, 2035940, 2301346, 1926534]⟩,
⟨66735,120039657543,22586041813,0,0,0,0,[143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 151564967, 98410476, 98410476, 98410476, 184700353, 98410476, 98410476, 98410476, 170456466, 93598698, 62697192, 115920405, 191459955, 162991063, 193461497],[2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2546574, 4030786, 4030786, 4030786, 2059624, 4030786, 4030786, 4030786, 2231772, 4243383, 6434783, 3385145, 1977929, 2356173, 1953739]⟩]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 109632360964202358 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 109632360964202358 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 109632360964202358 ≤ 112054639801138221 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4908508121,2274817346,2595353],
![0,0,0,0],
![0,4514263804,0,0],
![0,88557087111,0,1536335211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2929704719,1116276021,191933282],
![0,0,0,0],
![729768195346,598581833201,148043026074,1380717195],
![9834383786842,0,0,0],
![11193580430441,578872928926,0,0],
![28447237441856,0,0,0],
![39177481296661,239363230451,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222598,107198839890,25179597510,507067200]
  | some i => match i.val with
    | 1 => ![379918035610,95398057052,13960787259,451680219]
    | 3 => ![375235372764,95436172700,13952204118,457173446]
    | 4 => ![375235372764,95436172700,13952204118,457173446]
    | 5 => ![943316152906,97930827258,18092156408,645607427]
    | 7 => ![1184147856840,99012589393,18714480492,623955207]
    | 9 => ![955009734598,98320670314,18316427600,637804475]
    | 10 => ![1413858824829,99556272475,19027253353,613073111]
    | 12 => ![978219304598,99196513529,18761571371,622316907]
    | 13 => ![1064393732598,102180958248,20414336729,568909187]
    | 15 => ![3169075911429,97163099959,17584618518,665462075]
    | 16 => ![2973553942598,193975298471,59951943778,515976658]
    | 17 => ![2538828434598,97933801533,18093869567,645547743]
    | 18 => ![2485190743162,97439130651,17789564678,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 100018779, 171393566, 151988213, 183771572],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 3962754, 2220446, 2539521, 2070849]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 99977745, 171384672, 151974273, 183762035],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 99977745, 171384672, 151974273, 183762035],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 103170274, 175674778, 153058826, 184504015],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 3829445, 2168705, 2521681, 2061997]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 128520725, 63888892, 53783266, 105280722, 176319673, 153775779, 184994507],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3032122, 6312361, 7534662, 3750263, 2160911, 2509734, 2056069]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 119716487, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 103272745, 175907183, 153093637, 184527831],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3278790, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 3825111, 2165896, 2521101, 2061709]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 130339171, 64792860, 59451501, 107293717, 176643790, 154459626, 185462350],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 2988459, 6219497, 6797372, 3680226, 2156994, 2498339, 2050415]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 103476135, 176368472, 153162732, 184575101],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 3816507, 2160321, 2519950, 2061138]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 138403610, 68801771, 50828267, 104231295, 178081182, 153419272, 184750609],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 2811251, 5846249, 7983158, 3786775, 2139622, 2515675, 2059016]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 115461782, 115461782, 109117728, 61484268, 61484268, 61484268, 115461782, 61484268, 61484268, 61484268, 121951759, 60623395, 102762391, 122674977, 175148832, 159684886, 187798051],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3397994, 3397994, 3616764, 6562864, 6562864, 6562864, 3397994, 6562864, 6562864, 6562864, 3216165, 6662178, 3846699, 3195902, 2175061, 2411266, 2022186]⟩,
⟨0,193974516797,0,0,0,0,0,[299958340, 250671239, 250671239, 299958340, 299958340, 299958340, 250671239, 202924353, 129133695, 146945235, 146945235, 192652457, 192652457, 192652457, 146945235, 192652457, 192652457, 170456466, 170456466, 183072311, 97937783, 120961585, 219052796, 159102819, 188638919],[1193215, 1445925, 1445925, 1193215, 1193215, 1193215, 1445925, 1839373, 3014949, 2623556, 2623556, 1963517, 1963517, 1963517, 2623556, 1963517, 1963517, 2231772, 2231772, 2079300, 4050781, 3243906, 1706470, 2420966, 2012023]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 87210706, 117152013, 175676553, 157808646, 187753531],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 4566235, 3350639, 2168683, 2442531, 2022724]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 115173298, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 85887171, 116681978, 175361211, 157648968, 183762035],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3406077, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 4642822, 3363808, 2172494, 2445192, 2070964]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 144035987, 131491177, 150848383, 84998135, 84998135, 84998135, 129133695, 84998135, 84998135, 84998135, 161805942, 82574201, 53813449, 105291442, 183019276, 153779421, 184996999],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2687484, 2963145, 2558515, 4695731, 4695731, 4695731, 3014949, 4695731, 4695731, 4695731, 2375922, 4839987, 7530351, 3749890, 2079941, 2509673, 2056039]⟩]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 99904384601333755 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 99904384601333755 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 99904384601333755 ≤ 102326663438269618 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1045171157856,12472940617,5360462846,0],
![0,0,0,0],
![0,144250235132,0,0],
![0,0,0,1161544435],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,885288204,0],
![0,6023769043,0,193533032],
![163584530736,525202108557,91452225820,1266833155],
![11415178975622,0,0,0],
![41088687509016,0,0,0],
![0,805388223849,61894917071,0],
![40386598359171,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222599,107198839890,25179597784,507066704]
  | some i => match i.val with
    | 1 => ![379917954012,95436317347,13952204032,451680044]
    | 3 => ![375235368612,95436317347,13952204032,457173446]
    | 4 => ![375235368612,95436317347,13952204032,457173446]
    | 5 => ![943316152906,97930827258,18092156249,645607427]
    | 7 => ![1184147856840,99012589393,18714480889,623955207]
    | 9 => ![955009734599,98320670314,18316428039,637804475]
    | 10 => ![1413858824830,99556272475,19027253284,613073111]
    | 12 => ![978219304599,99196513529,18761571434,622316907]
    | 13 => ![1064393732599,102180959517,20414337074,568909187]
    | 15 => ![3169075911430,97163099959,17584618526,665462284]
    | 16 => ![3705960192610,192468073228,51134020659,585846027]
    | 17 => ![2538828434599,97933801533,18093869522,645547743]
    | 18 => ![2485190710870,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 115699550, 115699550, 161639452, 192827340],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 115173298, 58375513, 44113891, 115699550, 115699550, 161625512, 192827340],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3406077, 6921502, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 115699550, 115699550, 161625512, 192827340],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 118892079, 119989656, 162710065, 193569320],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3301888, 3271137, 2360856, 1952436]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 139970548, 74535343, 74535343, 74535343, 145117572, 72139318, 59046131, 120634552, 120634552, 163427018, 194059812],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 2776819, 5377724, 5377724, 5377724, 2663717, 5568582, 6844137, 3253069, 3253069, 2348909, 1946508]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 129133695, 73302981, 73302981, 73302981, 142803311, 70988876, 53392025, 118994550, 120222062, 162744876, 193593136],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 3014949, 5475889, 5475889, 5475889, 2714571, 5660221, 7590544, 3299017, 3264626, 2360276, 1952148]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 129133695, 129133695, 133998390, 75503680, 75503680, 75503680, 129133695, 75503680, 75503680, 75503680, 115173298, 73043285, 64714366, 120958668, 120958668, 164110865, 194527655],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3014949, 3014949, 2908051, 5308335, 5308335, 5308335, 3014949, 5308335, 5308335, 5308335, 3406077, 5496575, 6227561, 3243988, 3243988, 2337513, 1940853]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 115173298, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 119197940, 120683350, 162813971, 193640406],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 3406077, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3293318, 3251702, 2359124, 1951577]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 146945235, 77660311, 77660311, 77660311, 129133695, 77052197, 56091132, 119953100, 122396061, 163070511, 193815914],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 2623556, 5159057, 5159057, 5159057, 3014949, 5201149, 7215574, 3272161, 3203717, 2354849, 1949455]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 133401582, 133401582, 126071825, 71037318, 71037318, 71037318, 133401582, 71037318, 71037318, 71037318, 138548606, 68873821, 108025256, 119463710, 119463710, 169336125, 196863356],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2921166, 2921166, 3100733, 5656363, 5656363, 5656363, 2921166, 5656363, 5656363, 5656363, 2808064, 5839705, 3654774, 3285872, 3285872, 2250441, 1912625]⟩,
⟨0,192467286670,0,0,0,0,0,[297290763, 297290763, 297290763, 250671239, 297290763, 297290763, 202924353, 202924353, 170456466, 115173298, 146945235, 174905436, 174905436, 174905436, 146945235, 170456466, 174905436, 174905436, 146945235, 165837410, 121273152, 143101589, 154229930, 170934423, 199195886],[1206893, 1206893, 1206893, 1445925, 1206893, 1206893, 1839373, 1839373, 2231772, 3406077, 2623556, 2178003, 2178003, 2178003, 2623556, 2231772, 2178003, 2178003, 2623556, 2308743, 3235177, 2708017, 2502166, 2225996, 1884434]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 136362344, 72613947, 72613947, 72613947, 141509368, 70345644, 92473571, 119991431, 119991431, 167459885, 196818836],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 2856106, 5530775, 5530775, 5530775, 2743004, 5711459, 4300248, 3271087, 3271087, 2281706, 1913163]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 129133695, 134593130, 127197903, 71671826, 71671826, 71671826, 134593130, 71671826, 71671826, 71671826, 129133695, 69466151, 91150036, 119676090, 119676090, 167300207, 196709594],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3014949, 2894982, 3069184, 5605820, 5605820, 5605820, 2894982, 5605820, 5605820, 5605820, 3014949, 5785906, 4367140, 3279922, 3279922, 2284367, 1914483]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 146945235, 160725003, 139549319, 82113908, 82113908, 82113908, 170456466, 82113908, 82113908, 82113908, 146945235, 82113908, 59076314, 121013247, 127334155, 163430660, 194062304],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2623556, 2393934, 2786075, 4867381, 4867381, 4867381, 2231772, 4867381, 4867381, 4867381, 2623556, 4867381, 6840655, 3242459, 3065366, 2348848, 1946478]⟩]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 105583546517309502 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 105583546517309502 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 105583546517309502 ≤ 108005825354245365 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013808,7791901190,3824732767,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12178928880,6300369399,46358142],
![0,0,0,0],
![0,0,0,0],
![0,46798805265,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,0],
![0,0,0,317422821],
![422650337782,1425911191828,145437955346,960104731],
![9834383786842,0,0,533287269],
![39640817872296,0,0,0],
![0,0,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933419,130304503910,26410401024,432325707]
  | some i => match i.val with
    | 1 => ![379917954012,113882716459,9823266047,451680260]
    | 3 => ![375235368612,113882716459,9823266047,457173631]
    | 4 => ![375235368612,113882716459,9823266047,457173631]
    | 5 => ![1826965659232,121996596998,21647719565,545309158]
    | 7 => ![1962443050780,123679672425,22808244393,505448868]
    | 9 => ![1833410278390,122087294478,21724081419,543412933]
    | 10 => ![2088561803920,124512055795,23298508747,494675191]
    | 12 => ![1835623589380,122118443129,21750306835,542761558]
    | 13 => ![2019322836244,125579039640,23926958794,488713838]
    | 15 => ![4298205937419,119584600529,19438252609,598773719]
    | 16 => ![5585548176922,302738985647,59244214074,451252415]
    | 17 => ![3405964386538,122784771582,22281150415,517030719]
    | 18 => ![3331082255419,122469146819,22045552334,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 100018779, 171384672, 151988213, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 99977745, 171384672, 151974273, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 99977745, 171384672, 151974273, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 105894103, 179674538, 153984154, 185137064],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 3728922, 2120365, 2506262, 2054346]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 107081313, 180877154, 154387469, 185412985],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 3687616, 2105830, 2499541, 2051011]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 105950578, 179753669, 154003340, 185150189],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 3726957, 2119408, 2505942, 2054187]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 108186513, 181385200, 154762923, 185669846],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 3649163, 2099690, 2493284, 2047907]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 105969973, 179780846, 154009929, 185154697],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 3726282, 2119080, 2505832, 2054133]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 115173298, 87362170, 60256948, 107579761, 182036444, 154556799, 185528830],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 3406077, 4558580, 6704453, 3670274, 2091819, 2496719, 2049611]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 115173298, 74389031, 116489563, 127549992, 177384935, 161341006, 190170140],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 3406077, 5389378, 3369199, 3059319, 2148036, 2383669, 1993517]⟩,
⟨0,302738205304,0,0,0,0,0,[202924353, 202924353, 202924353, 250671239, 202924353, 146945235, 202924353, 202924353, 170456466, 146945235, 250671239, 202924353, 146945235, 202924353, 202924353, 202924353, 202924353, 170456466, 250671239, 189435162, 148255403, 138831188, 218634636, 165173409, 192792018],[1839373, 1839373, 1839373, 1445925, 1839373, 2623556, 1839373, 1839373, 2231772, 2623556, 1445925, 1839373, 2623556, 1839373, 1839373, 1839373, 1839373, 2231772, 1445925, 2002400, 2601724, 2801855, 1709916, 2319807, 1961830]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 146945235, 82605499, 94473045, 119731132, 180330943, 158684814, 188352947],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 2623556, 4838124, 4199194, 3278380, 2112431, 2427931, 2015479]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 155746740, 87758217, 87758217, 87758217, 164801783, 87758217, 87758217, 87758217, 146945235, 81924578, 92625288, 119074926, 180086800, 158461891, 188200438],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2476890, 4538564, 4538564, 4538564, 2326000, 4538564, 4538564, 4538564, 2623556, 4878648, 4292580, 3296765, 2115382, 2431646, 2017323]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 101271682, 101271682, 101271682, 146945235, 101271682, 101271682, 101271682, 129133695, 94539749, 65428714, 109416441, 184609959, 155180749, 185955696],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 3909756, 3909756, 3909756, 2623556, 3909756, 3909756, 3909756, 3014949, 4195822, 6154177, 3606371, 2060716, 2486322, 2044452]⟩]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 111520118674666435 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 111520118674666435 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 111520118674666435 ≤ 113942397511602298 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19720108820,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95543664417,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,0],
![0,0,0,281020712],
![0,160790070147,5492391638,668991932],
![11317857007827,378851934002,83740106378,601357990],
![1323523193509,0,0,0],
![39765164315508,566458894463,61894917071,0],
![40386598359171,235943336340,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425417,126403604691,24412618378,501368852]
  | some i => match i.val with
    | 1 => ![379918035608,113882886744,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965659231,121996596998,21647719678,556653702]
    | 7 => ![1962443050778,123679672425,22808244369,524555872]
    | 9 => ![1833410278388,122087294478,21724081426,555127072]
    | 10 => ![2088561803918,124512055795,23298508750,494675612]
    | 12 => ![1835623589378,122118443129,21750306898,554603077]
    | 13 => ![2019322836243,125579039640,23926958968,511079647]
    | 15 => ![3491641414328,119584637022,19438252471,598774022]
    | 16 => ![4411594040417,156382399280,52433445316,383865567]
    | 17 => ![2723486940417,122784770365,22281150503,517030719]
    | 18 => ![2658945127128,122469146819,22045552021,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 115729013, 115729013, 161639452, 192836877],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3390507, 3390507, 2378696, 1961288]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 115699550, 115699550, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 115699550, 115699550, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 176372332, 94087693, 94087693, 94087693, 170456466, 87833309, 63174770, 121615908, 123961384, 163635393, 194202369],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2160274, 4218669, 4218669, 4218669, 2231772, 4534769, 6385722, 3225574, 3159861, 2345436, 1944785]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 183435247, 97680649, 97680649, 97680649, 170456466, 91187427, 66517743, 122803118, 125164000, 164038708, 194478290],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2074914, 4061657, 4061657, 4061657, 2231772, 4365250, 6053699, 3192312, 3126168, 2338716, 1941450]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 176816296, 176816296, 167399448, 94324108, 94324108, 94324108, 146945235, 94324108, 94324108, 94324108, 170456466, 88054008, 63333794, 121672383, 124040515, 163654579, 194215494],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2154909, 2154909, 2282713, 4206721, 4206721, 4206721, 2623556, 4206721, 4206721, 4206721, 2231772, 4523614, 6369385, 3223992, 3157644, 2345117, 1944626]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 146945235, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 123908318, 125672046, 164414162, 194735151],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2623556, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3161348, 3111934, 2332459, 1938346]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 170456466, 170456466, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 170456466, 88129804, 63388408, 121691778, 124067692, 163661168, 194220002],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2231772, 2231772, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 2231772, 4519784, 6363775, 3223449, 3156883, 2345007, 1944572]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 189623722, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 123301566, 126323290, 164208038, 194594135],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2000121, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3178347, 3093688, 2335894, 1940050]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 104251505, 120058002, 120058002, 168591113, 197592747],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 3786071, 3269222, 3269222, 2262856, 1903810]⟩,
⟨0,156381596082,0,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189399538, 189399538, 189399538, 146945235, 189399538, 189399538, 170456466, 202924353, 176809395, 126951810, 144265436, 155863690, 171329800, 199466378],[1839373, 2231772, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 2002831, 2002831, 2002831, 2623556, 2002831, 2002831, 2231772, 1839373, 2154992, 3076078, 2682442, 2474942, 2221217, 1881165]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 170456466, 96048779, 96048779, 96048779, 180370747, 89664034, 85296894, 124617789, 124617789, 166304326, 196028278],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2231772, 4130686, 4130686, 4130686, 2111950, 4442243, 4677951, 3141471, 3141471, 2300962, 1922717]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170456466, 170456466, 169165770, 95319373, 95319373, 95319373, 146945235, 95319373, 95319373, 95319373, 129133695, 88983114, 83704295, 124373645, 124373645, 166112186, 195896828],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2231772, 2231772, 2253280, 4161540, 4161540, 4161540, 2623556, 4161540, 4161540, 4161540, 3014949, 4476657, 4772732, 3148311, 3148311, 2304164, 1924306]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 192447324, 192447324, 146945235, 102647751, 102647751, 102647751, 170456466, 102647751, 102647751, 102647751, 129133695, 95824346, 68932669, 123660745, 126826564, 164330057, 194677613],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 1965996, 1965996, 2623556, 3851548, 3851548, 3851548, 2231772, 3851548, 3851548, 3851548, 3014949, 4140179, 5834361, 3168284, 3079587, 2333861, 1939041]⟩]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 113905992043903954 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 113905992043903954 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 113905992043903954 ≤ 116244125823011965 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,75738223015,5415395506,8305455],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1395681300],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605456106,0,352400204],
![641767065332,276324513016,147456257493,683775509],
![9834383786842,386542589340,0,639917757],
![9484392785211,0,0,0],
![30156425087086,756497625872,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1580129184669,115996730756,22720478210,507377286]
  | some i => match i.val with
    | 1 => ![379918035611,110417206036,10598993397,451680157]
    | 3 => ![375235368612,110550752684,10569040762,457173630]
    | 4 => ![375235368612,110550752684,10569040762,457173630]
    | 5 => ![1391689655269,111436925522,20010930014,580211479]
    | 7 => ![1581402726269,112900858553,20923696360,554638519]
    | 9 => ![1401735781419,111668598236,20155381434,576164319]
    | 10 => ![1761091541269,113556114083,21332253032,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,570026671]
    | 13 => ![1551577506489,115165749346,22309936928,516398103]
    | 15 => ![2905029773499,109209166141,18127726284,644369887]
    | 16 => ![3131008055269,176543811104,51615189952,383865567]
    | 17 => ![2256361026609,111986443543,20353552052,570612331]
    | 18 => ![2202628568884,111557847773,20086325024,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 100018779, 171415711, 151988213, 183771572],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 3962754, 2220179, 2539521, 2070849]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 99977745, 171384672, 151974273, 183762035],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 99977745, 171384672, 151974273, 183762035],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 121772928, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 104569102, 179152816, 153534030, 184829119],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3221175, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 3775021, 2126670, 2513762, 2058068]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 137632572, 76124493, 56460738, 106231589, 180098688, 154098804, 185215500],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 2828193, 5265363, 7167995, 3717180, 2115238, 2504351, 2053398]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 104657138, 179302507, 153563938, 184849579],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 3771958, 2124861, 2513264, 2057820]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 146945235, 77305293, 60894653, 107806232, 180522063, 154633735, 185581465],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 2623556, 5183630, 6630884, 3662394, 2110122, 2495437, 2048975]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 104790651, 179529525, 153609294, 184880609],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 3767313, 2122117, 2512508, 2057445]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 129133695, 80130969, 55724787, 105970227, 181535207, 154010015, 185154756],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 3014949, 4988041, 7262735, 3726273, 2097877, 2505831, 2054132]⟩,
⟨42118,109208382724,5611666356,0,0,0,0,[105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 136878544, 136878544, 129357744, 72888868, 72888868, 72888868, 136878544, 72888868, 72888868, 72888868, 136878544, 68043655, 89121919, 117830753, 177201310, 158039226, 187911278],[3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 2844763, 2844763, 3010025, 5508875, 5508875, 5508875, 2844763, 5508875, 5508875, 5508875, 2844763, 5915106, 4469642, 3331623, 2150255, 2438689, 2020817]⟩,
⟨0,176543028000,0,0,0,0,0,[250671239, 250671239, 261746183, 261746183, 261746183, 250671239, 170456466, 170456466, 202924353, 202924353, 250671239, 176565227, 176565227, 176565227, 250671239, 176565227, 176565227, 176565227, 170456466, 164828232, 94698049, 119811038, 202924353, 158711960, 188371519],[1445925, 1445925, 1389140, 1389140, 1389140, 1445925, 2231772, 2231772, 1839373, 1839373, 1445925, 2157943, 2157943, 2157943, 1445925, 2157943, 2157943, 2157943, 2231772, 2325559, 4187822, 3276141, 1839373, 2427479, 2015255]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 149819392, 149819392, 141587557, 79779970, 79779970, 79779970, 149819392, 79779970, 79779970, 79779970, 149819392, 74476677, 73115682, 112146361, 179507865, 156108147, 186590160],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2575662, 2575662, 2741286, 5012337, 5012337, 5012337, 2575662, 5012337, 5012337, 5012337, 2575662, 5382397, 5490808, 3511391, 2122379, 2470868, 2036784]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 115173298, 148265746, 140119276, 78952642, 78952642, 78952642, 129133695, 78952642, 78952642, 78952642, 146945235, 73704345, 71789809, 111675496, 179230946, 155948186, 183762035],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3406077, 2601551, 2773550, 5069603, 5069603, 5069603, 3014949, 5069603, 5069603, 5069603, 2623556, 5443918, 5596422, 3527773, 2125726, 2473534, 2070964]⟩,
⟨58839,115995938667,17827357793,0,0,0,0,[132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 129898259, 137526116, 137394970, 87107915, 87107915, 87107915, 137526116, 87107915, 87107915, 87107915, 137526116, 81317504, 56429315, 106220430, 181960638, 154095013, 185212906],[2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2998148, 2830533, 2833415, 4571430, 4571430, 4571430, 2830533, 4571430, 4571430, 4571430, 2830533, 4914777, 7172040, 3717568, 2092735, 2504414, 2053429]⟩]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 102144337080241769 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 102144337080241769 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 102144337080241769 ≤ 104482470859349780 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![490317647931,15092252933,7068345374,0],
![0,93118096235,0,0],
![0,0,0,0],
![0,0,0,1201328630],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,598565954,0],
![0,6527493526,0,245033621],
![331480792216,1130187718397,91535619791,758758087],
![10687274786762,0,0,589544911],
![9423229529110,0,60838179880,0],
![32098957609263,0,0,0],
![40239267319450,236362438519,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864858,113247230306,21139659480,548587903]
  | some i => match i.val with
    | 1 => ![379918035610,110417161109,10598993078,451680121]
    | 3 => ![375235368612,110550744118,10569040605,457173505]
    | 4 => ![375235368612,110550744118,10569040605,457173505]
    | 5 => ![1391689655268,111436925522,20010929890,580211479]
    | 7 => ![1581402726268,112900858553,20923696340,554638519]
    | 9 => ![1401735781418,111668598236,20155381675,576164319]
    | 10 => ![1761091541268,113556125721,21332253215,543191919]
    | 12 => ![1416971394231,112019964097,20374454142,570026671]
    | 13 => ![1551577506488,115165749346,22309937175,516398892]
    | 15 => ![2365550610165,109209166141,18127726570,644369887]
    | 16 => ![2845896848918,163917779662,41038696740,477487995]
    | 17 => ![1799878611273,111986443543,20353552145,570612331]
    | 18 => ![1753062706778,111557847773,20086325310,578099233]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 113923387, 113923387, 107763495, 60721193, 60721193, 60721193, 113923387, 60721193, 60721193, 60721193, 103936881, 58414773, 41806058, 108501210, 178844786, 160470644, 191737192],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3449564, 3449564, 3663881, 6650895, 6650895, 6650895, 3449564, 6650895, 6650895, 6650895, 3797018, 6916973, 9747562, 3638214, 2130393, 2398173, 1974578]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 108460176, 178813747, 160456704, 191727655],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 113531938, 113531938, 107598921, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58328205, 41690515, 108460176, 178813747, 160456704, 191727655],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3463184, 3463184, 3669607, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6927593, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 157332149, 157332149, 148787160, 83836695, 83836695, 83836695, 146945235, 83836695, 83836695, 83836695, 129133695, 79993695, 54618959, 113051533, 186581892, 162016461, 192794739],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2450472, 2450472, 2592863, 4764852, 4764852, 4764852, 2623556, 4764852, 4764852, 4764852, 3014949, 4997543, 7415299, 3479898, 2036884, 2372414, 1961797]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 162744357, 162744357, 153802360, 86662597, 86662597, 86662597, 162744357, 86662597, 86662597, 86662597, 166224392, 82631748, 59300227, 114714020, 187527764, 162581235, 193181120],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2360284, 2360284, 2509291, 4596674, 4596674, 4596674, 2360284, 4596674, 4596674, 4596674, 2302294, 4836562, 6814824, 3422056, 2025452, 2363002, 1957127]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 158171983, 158171983, 149580849, 84283913, 84283913, 84283913, 129133695, 84283913, 84283913, 84283913, 115173298, 80411185, 54866852, 113139569, 186731583, 162046369, 192815199],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2436477, 2436477, 2579637, 4738237, 4738237, 4738237, 3014949, 4738237, 4738237, 4738237, 3406077, 4968715, 7379892, 3476835, 2035075, 2371915, 1961550]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 165119687, 165119687, 156047177, 87927479, 87927479, 87927479, 165119687, 87927479, 87927479, 87927479, 168599722, 83812548, 63734142, 116288663, 187951139, 163116166, 193547085],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2320703, 2320703, 2471884, 4530009, 4530009, 4530009, 2320703, 4530009, 4530009, 4530009, 2262712, 4766289, 6328258, 3374828, 2020336, 2354089, 1952704]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 159445662, 159445662, 150784546, 84962157, 84962157, 84962157, 159445662, 84962157, 84962157, 84962157, 129133695, 81044343, 55242802, 113273082, 186958601, 162091725, 192846229],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2415253, 2415253, 2559579, 4697872, 4697872, 4697872, 2415253, 4697872, 4697872, 4697872, 3014949, 4931034, 7326194, 3472190, 2032331, 2371160, 1961175]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 146945235, 170698469, 161419067, 90954364, 90954364, 90954364, 170698469, 90954364, 90954364, 90954364, 146945235, 86638224, 58564276, 114452658, 188964283, 162492446, 193120376],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2623556, 2228847, 2382369, 4377029, 4377029, 4377029, 2228847, 4377029, 4377029, 4377029, 2623556, 4598124, 6899726, 3431150, 2008091, 2364482, 1957862]⟩,
⟨42118,109208382724,5611666356,0,0,0,0,[105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 105393686, 146488717, 146488717, 138439887, 78006343, 78006343, 78006343, 146488717, 78006343, 78006343, 78006343, 149968752, 74550910, 78649483, 121585640, 184630386, 164915634, 194778162],[3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 3746332, 2633588, 2633588, 2810453, 5135105, 5135105, 5135105, 2633588, 5135105, 5135105, 5135105, 2573173, 5376484, 5090588, 3226422, 2060469, 2324103, 1937826]⟩,
⟨0,163916995952,0,0,0,0,0,[170456466, 146945235, 202924353, 170456466, 202924353, 146945235, 170456466, 237911443, 146945235, 202924353, 146945235, 148938139, 148938139, 148938139, 250671239, 148938139, 148938139, 148938139, 202924353, 140767587, 90502273, 125794993, 208372324, 166345619, 195756464],[2231772, 2623556, 1839373, 2231772, 1839373, 2623556, 2231772, 1551069, 2623556, 1839373, 2623556, 2590347, 2590347, 2590347, 1445925, 2590347, 2590347, 2590347, 1839373, 2759304, 4399878, 3108489, 1794480, 2300274, 1926002]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 159429565, 159429565, 150669699, 84897445, 84897445, 84897445, 159429565, 84897445, 84897445, 84897445, 162909600, 80983932, 64691235, 116628562, 186936941, 163231635, 193626081],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2415521, 2415521, 2561493, 4701723, 4701723, 4701723, 2415521, 4701723, 4701723, 4701723, 2357531, 4934629, 6229937, 3365305, 2032593, 2352164, 1951750]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 157875919, 123372335, 84070116, 84070116, 84070116, 129133695, 84070116, 84070116, 84070116, 161355954, 80211600, 63536028, 116218306, 186660022, 163092265, 191727655],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2441410, 3176365, 4750960, 4750960, 4750960, 3014949, 4750960, 4750960, 4750960, 2383420, 4982460, 6348610, 3376799, 2035940, 2354487, 1974694]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 163894529, 146945235, 154988970, 87331213, 87331213, 87331213, 163894529, 87331213, 87331213, 87331213, 163894529, 83255919, 56555967, 113739435, 187751560, 162250153, 192954615],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 2341118, 2623556, 2489518, 4560145, 4560145, 4560145, 2341118, 4560145, 4560145, 4560145, 2341118, 4799416, 7155736, 3455964, 2022748, 2368520, 1959865]⟩]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 104056038126259388 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 104056038126259388 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 104056038126259388 ≤ 106331681198794131 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![265704626256,4908508121,2274817346,0],
![0,0,0,0],
![0,0,0,0],
![0,93071350914,0,1538930563],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1116276021,191933282],
![0,2929704719,0,0],
![729768195346,273873247293,1017691831,1351873045],
![9834383786842,324708585908,84508274297,0],
![39640817872296,52594503135,62517059947,0],
![0,765641656241,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579220,99780076594,19155999607,608593887]
  | some i => match i.val with
    | 1 => ![379918035611,95398057054,13960787258,451680220]
    | 3 => ![375235372764,95436172701,13952204117,457173446]
    | 4 => ![375235372764,95436172701,13952204117,457173446]
    | 5 => ![943316152906,97930827258,18092156407,645607427]
    | 7 => ![1184147856840,99012589393,18714480492,623955207]
    | 9 => ![955009734599,98320670314,18316427600,637804475]
    | 10 => ![1413858824830,99556272475,19027253353,613073111]
    | 12 => ![978219304599,99196513529,18761571371,622316907]
    | 13 => ![1064393732599,102181057776,20414336729,571505376]
    | 15 => ![1768805557346,97214907941,17623084764,663834955]
    | 16 => ![1810903783816,139982252185,37617224393,477487995]
    | 17 => ![1354943569930,97933801533,18093869567,645547743]
    | 18 => ![1319243726950,97439130651,17789564678,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95396977240,13959778985,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 94392995, 94392995, 89206567, 50264976, 50264976, 50264976, 94392995, 50264976, 50264976, 50264976, 94713540, 50149894, 38966569, 100018779, 171393566, 151988213, 183771572],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 4203239, 4203239, 4465364, 8071968, 8071968, 8071968, 4203239, 8071968, 8071968, 8071968, 4187167, 8090113, 10470719, 3962754, 2220446, 2539521, 2070849]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 99977745, 171384672, 151974273, 183762035],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 94191405, 94191405, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50125087, 38851026, 99977745, 171384672, 151974273, 183762035],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 4213428, 4213428, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8094167, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 118412583, 118412583, 111906397, 63055592, 63055592, 63055592, 118412583, 63055592, 63055592, 63055592, 124902560, 62090267, 47840619, 103170274, 175674778, 153058826, 184504015],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3315322, 3315322, 3519740, 6397965, 6397965, 6397965, 3315322, 6397965, 6397965, 6397965, 3133492, 6497132, 8490562, 3829445, 2168705, 2521681, 2061997]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 122030748, 122030748, 115325762, 64982293, 64982293, 64982293, 122030748, 64982293, 64982293, 64982293, 115173298, 63888892, 53783266, 105280722, 176319673, 153775779, 184994507],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3213952, 3213952, 3401805, 6200037, 6200037, 6200037, 3213952, 6200037, 6200037, 6200037, 3406077, 6312361, 7534662, 3750263, 2160911, 2509734, 2056069]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 119716487, 119716487, 113138658, 63749931, 63749931, 63749931, 115173298, 63749931, 63749931, 63749931, 126206464, 62738450, 48129160, 103272745, 175907183, 153093637, 184527831],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3278790, 3278790, 3476867, 6326636, 6326636, 6326636, 3406077, 6326636, 6326636, 6326636, 3096961, 6430544, 8439919, 3825111, 2165896, 2521101, 2061709]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 123849194, 123849194, 117044293, 65950630, 65950630, 65950630, 123849194, 65950630, 65950630, 65950630, 129133695, 64792860, 59451501, 107293717, 176643790, 154459626, 185462350],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3163004, 3163004, 3353657, 6105208, 6105208, 6105208, 3163004, 6105208, 6105208, 6105208, 3014949, 6219497, 6797372, 3680226, 2156994, 2498339, 2050415]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 122304532, 122304532, 115584503, 65128085, 65128085, 65128085, 122304532, 65128085, 65128085, 65128085, 128794509, 64024993, 48701868, 103476135, 176368472, 153162732, 184575101],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3206281, 3206281, 3394556, 6185060, 6185060, 6185060, 3206281, 6185060, 6185060, 6185060, 3024452, 6298379, 8340710, 3816507, 2160321, 2519950, 2061138]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 131913633, 131913633, 124665631, 70245006, 70245006, 70245006, 131913633, 70245006, 70245006, 70245006, 138403610, 68801771, 50828267, 104231295, 178081182, 153419272, 184750609],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2953862, 2953862, 3140130, 5719475, 5719475, 5719475, 2953862, 5719475, 5719475, 5719475, 2811251, 5846249, 7983158, 3786775, 2139622, 2515675, 2059016]⟩,
⟨42118,97214123709,8213511232,0,0,0,0,[102459742, 102459742, 102459742, 102459742, 102459742, 102459742, 102459742, 102459742, 115685424, 115685424, 109329082, 61603359, 61603359, 61603359, 115685424, 61603359, 61603359, 61603359, 122175401, 60734569, 68209997, 110404175, 175188693, 155516298, 186185256],[3859501, 3859501, 3859501, 3859501, 3859501, 3859501, 3859501, 3859501, 3391729, 3391729, 3609411, 6549125, 6549125, 6549125, 3391729, 6549125, 6549125, 6549125, 3209899, 6649352, 5899998, 3572006, 2174579, 2480730, 2041678]⟩,
⟨0,139981463724,0,0,0,0,0,[201929498, 201929498, 201929498, 201929498, 201929498, 201929498, 201929498, 201929498, 170456466, 170456466, 146945235, 123504720, 123504720, 123504720, 115173298, 123504720, 123504720, 123504720, 146945235, 118521100, 69248792, 110773089, 195908009, 155641624, 186270996],[1851397, 1851397, 1851397, 1851397, 1851397, 1851397, 1851397, 1851397, 2231772, 2231772, 2623556, 3172656, 3172656, 3172656, 3406077, 3172656, 3172656, 3172656, 2623556, 3312281, 5805648, 3559170, 1924171, 2478642, 2040641]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 118422544, 118422544, 111915811, 63060897, 63060897, 63060897, 118422544, 63060897, 63060897, 63060897, 124912521, 62095219, 57997737, 106777433, 175676553, 154284236, 185342360],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3315043, 3315043, 3519412, 6397420, 6397420, 6397420, 3315043, 6397420, 6397420, 6397420, 3133213, 6496623, 6970134, 3698188, 2168683, 2501261, 2051865]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 116653330, 116653330, 110243807, 62118776, 62118776, 62118776, 116653330, 62118776, 62118776, 62118776, 123143307, 61215725, 57116823, 106464589, 170456466, 154177958, 185269651],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3364611, 3364611, 3577585, 6494203, 6494203, 6494203, 3364611, 6494203, 6494203, 6494203, 3182781, 6593844, 7083536, 3709073, 2231772, 2503032, 2052743]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 115173298, 124597719, 117751691, 66349225, 66349225, 66349225, 124597719, 66349225, 66349225, 66349225, 131087696, 65164959, 49209328, 103656352, 176777206, 153223955, 184616985],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3406077, 3142033, 3333838, 6069005, 6069005, 6069005, 3142033, 6069005, 6069005, 6069005, 2972011, 6181272, 8252803, 3808884, 2155381, 2518929, 2060631]⟩]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 93876567269857607 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 93876567269857607 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 93876567269857607 ≤ 96152210342392350 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![353895769618,131739425988,3940171526,0],
![307932248583,0,0,0],
![0,0,0,0],
![0,0,0,1297260911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1256331871,0],
![0,3132886866,0,165615440],
![448717934616,213677245571,153406674044,620839324],
![10687274786762,1147744889852,0,716822391],
![41522187138372,0,0,0],
![0,0,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![905069142599,96858703522,17358602348,675022867]
  | some i => match i.val with
    | 1 => ![379917954011,95436549443,13952204006,451680044]
    | 3 => ![375235371010,95436549443,13952204006,457173505]
    | 4 => ![375235371010,95436549443,13952204006,457173505]
    | 5 => ![943316152905,97930827258,18092156203,645607427]
    | 7 => ![1184147856839,99012589393,18714480544,623955207]
    | 9 => ![955009734599,98320670314,18316427616,637804475]
    | 10 => ![1413858824829,99556272475,19027253328,613073111]
    | 12 => ![978219304599,99196513529,18761571458,622316907]
    | 13 => ![1064393732599,102180958248,20414336729,568909540]
    | 15 => ![1715510371659,97163099959,17584618491,665462075]
    | 16 => ![1980525100599,138315889520,34161636306,477487995]
    | 17 => ![1308888293469,97933801533,18093869623,645547743]
    | 18 => ![1273886247599,97439130651,17789564671,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41806058, 108501210, 178813747, 160470644, 191727655],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9747562, 3638214, 2130768, 2398173, 1974694]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 108460176, 178813747, 160456704, 191727655],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 104025386, 104025386, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111329641, 55343019, 41690515, 108460176, 178813747, 160456704, 191727655],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3793939, 3793939, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3539807, 7311880, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 128094875, 128094875, 121056695, 68211470, 68211470, 68211470, 128094875, 68211470, 68211470, 68211470, 135399130, 67308199, 50680108, 111652705, 183103853, 161541257, 192469635],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3044053, 3044053, 3241242, 5899864, 5899864, 5899864, 3044053, 5899864, 5899864, 5899864, 2877271, 5981905, 8006517, 3528566, 2078919, 2380332, 1965726]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 131713040, 131713040, 124476060, 70138171, 70138171, 70138171, 131713040, 70138171, 70138171, 70138171, 139017295, 69106824, 56622755, 113763153, 183748749, 162258210, 192960127],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2958270, 2958270, 3145442, 5727985, 5727985, 5727985, 2958270, 5727985, 5727985, 5727985, 2797765, 5818543, 7147138, 3455139, 2071125, 2368385, 1959798]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 129398779, 129398779, 122288956, 68905809, 68905809, 68905809, 129398779, 68905809, 68905809, 68905809, 136703034, 67956382, 50968649, 111755176, 183336259, 161576068, 192493451],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3009124, 3009124, 3206718, 5836800, 5836800, 5836800, 3009124, 5836800, 5836800, 5836800, 2848619, 5923033, 7961024, 3525001, 2076110, 2379752, 1965438]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 133531486, 133531486, 126194591, 71106508, 71106508, 71106508, 133531486, 71106508, 71106508, 71106508, 140835741, 70010791, 62290990, 115776148, 184072866, 162942057, 193427970],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2918311, 2918311, 3097293, 5650851, 5650851, 5650851, 2918311, 5650851, 5650851, 5650851, 2757807, 5738132, 6476512, 3389187, 2067208, 2356990, 1954144]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 131986824, 131986824, 124734801, 70283963, 70283963, 70283963, 131986824, 70283963, 70283963, 70283963, 139291079, 69242925, 51541357, 111958566, 183797548, 161645163, 192540721],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2952254, 2952254, 3138192, 5716372, 5716372, 5716372, 2952254, 5716372, 5716372, 5716372, 2791749, 5806181, 7870729, 3517925, 2070535, 2378601, 1964867]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 141595925, 141595925, 133815929, 75400884, 75400884, 75400884, 141595925, 75400884, 75400884, 75400884, 148900180, 74019703, 53667756, 112713726, 185510258, 161901703, 192716229],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2741102, 2741102, 2912061, 5315450, 5315450, 5315450, 2741102, 5315450, 5315450, 5315450, 2590979, 5418797, 7551161, 3491651, 2049836, 2374326, 1962746]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 125144074, 125144074, 118268026, 66640146, 66640146, 66640146, 125144074, 66640146, 66640146, 66640146, 132448329, 65841327, 69734397, 118419571, 182577907, 163840070, 194042332],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3126726, 3126726, 3319372, 6042582, 6042582, 6042582, 3126726, 6042582, 6042582, 6042582, 2942113, 6115136, 5761543, 3315126, 2085275, 2342026, 1946719]⟩,
⟨0,138315100518,0,0,0,0,0,[198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 198614111, 146945235, 170456466, 146945235, 117962183, 117962183, 117962183, 129133695, 117962183, 117962183, 117962183, 129133695, 113751783, 76273770, 120741938, 199756164, 164629015, 194582077],[1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 1891466, 2623556, 2231772, 2623556, 3327941, 3327941, 3327941, 3014949, 3327941, 3327941, 3327941, 3014949, 3455535, 5255031, 3250060, 1877663, 2328879, 1940196]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 128104836, 128104836, 121066109, 68216775, 68216775, 68216775, 128104836, 68216775, 68216775, 68216775, 115173298, 67313150, 59700787, 114856274, 183105629, 162629561, 193214181],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3043774, 3043774, 3240978, 5899383, 5899383, 5899383, 3043774, 5899383, 5899383, 5899383, 3406077, 5981455, 6768614, 3417107, 2078897, 2362197, 1956728]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103936881, 115173298, 119394104, 67274654, 67274654, 67274654, 126335622, 67274654, 67274654, 67274654, 133639877, 66433657, 58837091, 114549544, 182790287, 162525360, 193142894],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3797018, 3406077, 3287823, 5984952, 5984952, 5984952, 3093342, 5984952, 5984952, 5984952, 2915929, 6061336, 6868253, 3427779, 2082708, 2363934, 1957589]⟩,
⟨45487,96857914461,12256954019,0,0,0,0,[100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 100922053, 103936881, 123830027, 117026179, 65940406, 65940406, 65940406, 115173298, 65940406, 65940406, 65940406, 131134282, 65188101, 49736339, 111317539, 182343694, 161427396, 192391739],[3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3924546, 3797018, 3163541, 3354165, 6106137, 6106137, 6106137, 3406077, 6106137, 6106137, 6106137, 2970988, 6178895, 8161509, 3540228, 2088106, 2382230, 1966668]⟩]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 97599437386538315 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 97599437386538315 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 97599437386538315 ≤ 99875080459073058 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![64958243600,9960603697,5415395506,0],
![0,0,0,0],
![0,0,0,0],
![0,65777619319,0,1403986754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605456106,0,352400204],
![0,0,0,0],
![641767065332,276324513016,0,1314767014],
![9834383786842,1143040215211,147456257493,0],
![39640817872296,0,0,0],
![0,0,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345186063269,110584804672,19342262058,606077911]
  | some i => match i.val with
    | 1 => ![379918035611,110417206036,10598993397,451680158]
    | 3 => ![375235368612,110550752683,10569040762,457173444]
    | 4 => ![375235368612,110550752683,10569040762,457173444]
    | 5 => ![1391689655269,111436925522,20010930014,586254653]
    | 7 => ![1581402726269,112900858553,20923696360,554638519]
    | 9 => ![1401735781420,111668598236,20155381434,581972193]
    | 10 => ![1761091541269,113556114539,21332253032,543191919]
    | 12 => ![1416971394232,112019964097,20374454240,575477705]
    | 13 => ![1551577506490,115165749346,22309936928,524703864]
    | 15 => ![2217510411269,109348377463,18250631525,640093795]
    | 16 => ![2450581287898,146983209993,42047932965,383865567]
    | 17 => ![1677678988269,111986443543,20353552012,570612331]
    | 18 => ![1632714496156,111557847773,20086325024,578099233]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 78364166, 78364166, 78364166, 55603719, 55603719, 55603719, 78364166, 55603719, 55603719, 55603719, 78364166, 51907518, 38966569, 100018779, 171415711, 151988213, 183771572],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5110337, 5110337, 5110337, 7278320, 7278320, 7278320, 5110337, 7278320, 7278320, 7278320, 5110337, 7812998, 10470719, 3962754, 2220179, 2539521, 2070849]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 99977745, 171384672, 151974273, 183762035],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 77972717, 77972717, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51820950, 38851026, 99977745, 171384672, 151974273, 183762035],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5137432, 5137432, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7826647, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 121772928, 121772928, 121772928, 78719221, 78719221, 78719221, 115173298, 78719221, 78719221, 78719221, 121772928, 73486440, 51779470, 104569102, 179152816, 153534030, 184829119],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3221175, 3221175, 3221175, 5085760, 5085760, 5085760, 3406077, 5085760, 5085760, 5085760, 3221175, 5461275, 7833187, 3775021, 2126670, 2513762, 2058068]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 137632572, 137632572, 137632572, 81545123, 81545123, 81545123, 137632572, 81545123, 81545123, 81545123, 129133695, 76124493, 56460738, 106231589, 180098688, 154098804, 185215500],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2828193, 2828193, 2828193, 4901231, 4901231, 4901231, 2828193, 4901231, 4901231, 4901231, 3014949, 5265363, 7167995, 3717180, 2115238, 2504351, 2053398]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 122612762, 122612762, 122612762, 79166439, 79166439, 79166439, 122612762, 79166439, 79166439, 79166439, 122612762, 73903930, 52027363, 104657138, 179302507, 153563938, 184849579],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3197645, 3197645, 3197645, 5054805, 5054805, 5054805, 3197645, 5054805, 5054805, 5054805, 3197645, 5428020, 7794103, 3771958, 2124861, 2513264, 2057820]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 152654209, 152654209, 146965035, 82810004, 82810004, 82810004, 152654209, 82810004, 82810004, 82810004, 146945235, 77305293, 60894653, 107806232, 180522063, 154633735, 185581465],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2528423, 2528423, 2623226, 4825954, 4825954, 4825954, 2528423, 4825954, 4825954, 4825954, 2623556, 5183630, 6630884, 3662394, 2110122, 2495437, 2048975]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 123886441, 123886441, 123886441, 79844683, 79844683, 79844683, 123886441, 79844683, 79844683, 79844683, 123886441, 74537088, 52403313, 104790651, 179529525, 153609294, 184880609],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3161961, 3161961, 3161961, 5007858, 5007858, 5007858, 3161961, 5007858, 5007858, 5007858, 3161961, 5377585, 7734829, 3767313, 2122117, 2512508, 2057445]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 135139248, 135139248, 135139248, 85836889, 85836889, 85836889, 135139248, 85836889, 85836889, 85836889, 135139248, 80130969, 55724787, 105970227, 181535207, 154010015, 185154756],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2882982, 2882982, 2882982, 4645814, 4645814, 4645814, 2882982, 4645814, 4645814, 4645814, 2882982, 4988041, 7262735, 3726273, 2097877, 2505831, 2054132]⟩,
⟨42118,109347589900,5581468953,0,0,0,0,[106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 106108250, 137593107, 137593107, 130033046, 73269379, 73269379, 73269379, 137593107, 73269379, 73269379, 73269379, 137593107, 68398871, 72157026, 111805908, 177328673, 155992489, 186511035],[3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 3721471, 2829061, 2829061, 2995186, 5478565, 5478565, 5478565, 2829061, 5478565, 5478565, 5478565, 2829061, 5882843, 5567171, 3523236, 2148716, 2472795, 2037740]⟩,
⟨0,146982424589,0,0,0,0,0,[204863840, 204863840, 204863840, 204863840, 204863840, 204863840, 204863840, 170456466, 202924353, 210294223, 210294223, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 129133695, 137177199, 77908171, 113848347, 201989089, 156686338, 186985721],[1823391, 1823391, 1823391, 1823391, 1823391, 1823391, 1823391, 2231772, 1839373, 1778643, 1778643, 2623556, 2623556, 2623556, 1839373, 2623556, 2623556, 2623556, 3014949, 2838200, 5141900, 3452175, 1850676, 2461233, 2032003]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 145681082, 145681082, 141587557, 79779970, 79779970, 79779970, 145681082, 79779970, 79779970, 79779970, 145681082, 74476677, 58836405, 107075274, 179507865, 154385417, 185411582],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2651335, 2651335, 2741286, 5012337, 5012337, 5012337, 2651335, 5012337, 5012337, 5012337, 2651335, 5382397, 6868332, 3687826, 2122379, 2499575, 2051028]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 141922146, 141922146, 123372335, 78952642, 78952642, 78952642, 129133695, 78952642, 78952642, 78952642, 141922146, 73704345, 57726885, 106681244, 179230946, 151974273, 183762035],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2733934, 2733934, 3176365, 5069603, 5069603, 5069603, 3014949, 5069603, 5069603, 5069603, 2733934, 5443918, 7005001, 3701535, 2125726, 2539754, 2070964]⟩,
⟨45487,110584015489,9473736627,0,0,0,0,[112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 112454941, 117885324, 117885324, 117885324, 76649041, 76649041, 76649041, 117885324, 76649041, 76649041, 76649041, 117885324, 71553874, 50631972, 104161584, 178459896, 153395590, 184734407],[3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3500655, 3330094, 3330094, 3330094, 5229055, 5229055, 5229055, 3330094, 5229055, 5229055, 5229055, 3330094, 5615216, 8014106, 3789200, 2135045, 2516069, 2059212]⟩]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 99298926156934365 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 99298926156934365 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 99298926156934365 ≤ 101574569229469108 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![733255172568,19314811243,8742632945,0],
![0,0,0,0],
![0,0,0,0],
![0,95948961994,0,1004658965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9892303178,0,0],
![0,0,0,281020712],
![0,160790070147,810640720,668991932],
![11317857007827,378851934002,88421857296,601357990],
![41088687509016,0,0,0],
![0,802402230803,44318775126,0],
![40386598359171,0,17576141946,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896431448,123719668398,22831799295,532978392]
  | some i => match i.val with
    | 1 => ![379918035609,113882886744,9823265946,451680206]
    | 3 => ![375235374035,114009576172,9794834088,457173444]
    | 4 => ![375235374035,114009576172,9794834088,457173444]
    | 5 => ![1826965659231,121996596998,21647719678,556653702]
    | 7 => ![1962443050779,123679672425,22808244369,524555872]
    | 9 => ![1833410278389,122087294478,21724081426,555127072]
    | 10 => ![2088561803919,124512055795,23298508750,494675612]
    | 12 => ![1835623589379,122118443129,21750306898,554603077]
    | 13 => ![2019322836243,125579039946,23926958968,511079647]
    | 15 => ![2904233917779,119584637022,19438252471,598774022]
    | 16 => ![3774172963959,234768964497,44854040043,334766689]
    | 17 => ![2226449628828,122784770365,22281150503,517030719]
    | 18 => ![2169438854619,122469146819,22045552021,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 130184903, 130184903, 123330220, 69492530, 69492530, 69492530, 130184903, 69492530, 69492530, 69492530, 130184903, 64873084, 46630904, 115729013, 115729013, 161639452, 192836877],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2991849, 2991849, 3177544, 5783510, 5783510, 5783510, 2991849, 5783510, 5783510, 5783510, 2991849, 6211256, 8719835, 3390507, 3390507, 2378696, 1961288]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 115699550, 115699550, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 129862327, 129862327, 123174001, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64790911, 46515361, 115699550, 115699550, 161625512, 192827340],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2998938, 2998938, 3181921, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219697, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 176372332, 176372332, 166979878, 94087693, 94087693, 94087693, 146945235, 94087693, 94087693, 94087693, 170456466, 87833309, 63174770, 121615908, 123961384, 163635393, 194202369],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2160274, 2160274, 2289705, 4218669, 4218669, 4218669, 2623556, 4218669, 4218669, 4218669, 2231772, 4534769, 6385722, 3225574, 3159861, 2345436, 1944785]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 183435247, 183435247, 173356388, 97680649, 97680649, 97680649, 170456466, 97680649, 97680649, 97680649, 183435247, 91187427, 66517743, 122803118, 125164000, 164038708, 194478290],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2074914, 2074914, 2196724, 4061657, 4061657, 4061657, 2231772, 4061657, 4061657, 4061657, 2074914, 4365250, 6053699, 3192312, 3126168, 2338716, 1941450]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 170456466, 170456466, 146945235, 94324108, 94324108, 94324108, 170456466, 94324108, 94324108, 94324108, 170456466, 88054008, 63333794, 121672383, 124040515, 163654579, 194215494],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2231772, 2231772, 2623556, 4206721, 4206721, 4206721, 2231772, 4206721, 4206721, 4206721, 2231772, 4523614, 6369385, 3223992, 3157644, 2345117, 1944626]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 186285621, 186285621, 176050148, 99198496, 99198496, 99198496, 186285621, 99198496, 99198496, 99198496, 186285621, 92604376, 69629789, 123908318, 125672046, 164414162, 194735151],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2040465, 2040465, 2164168, 3997452, 3997452, 3997452, 2040465, 3997452, 3997452, 3997452, 2040465, 4293637, 5771044, 3161348, 3111934, 2332459, 1938346]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 170456466, 176968769, 167543544, 94405301, 94405301, 94405301, 176968769, 94405301, 94405301, 94405301, 115173298, 88129804, 63388408, 121691778, 124067692, 163661168, 194220002],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2231772, 2153066, 2280312, 4202617, 4202617, 4202617, 2153066, 4202617, 4202617, 4202617, 3406077, 4519784, 6363775, 3223449, 3156883, 2345007, 1944572]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 189623722, 189623722, 179503169, 101144161, 101144161, 101144161, 189623722, 101144161, 101144161, 101144161, 189623722, 94420705, 67921283, 123301566, 126323290, 164208038, 194594135],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2000121, 2000121, 2122436, 3915150, 3915150, 3915150, 2000121, 3915150, 3915150, 3915150, 2000121, 4201839, 5926221, 3178347, 3093688, 2335894, 1940050]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 163842271, 163842271, 154839949, 87247238, 87247238, 87247238, 163842271, 87247238, 87247238, 87247238, 163842271, 81447566, 89756920, 120058002, 120058002, 166842408, 196396398],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2341989, 2341989, 2492001, 4564389, 4564389, 4564389, 2341989, 4564389, 4564389, 4564389, 2341989, 4907037, 4437549, 3269222, 3269222, 2291996, 1918268]⟩,
⟨0,234768184154,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671239, 202924353, 165933887, 165933887, 165933887, 170456466, 165933887, 165933887, 165933887, 202924353, 154903599, 111223118, 138679610, 148009384, 169432206, 198168168],[1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1445925, 1839373, 2307135, 2307135, 2307135, 2231772, 2307135, 2307135, 2307135, 1839373, 2490940, 3543513, 2805186, 2605823, 2248840, 1896855]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 180370747, 180370747, 170460267, 96048779, 96048779, 96048779, 180370747, 96048779, 96048779, 96048779, 180370747, 89664034, 73032245, 124617789, 124617789, 164824652, 195015982],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2111950, 2111950, 2231726, 4130686, 4130686, 4130686, 2111950, 4130686, 4130686, 4130686, 2111950, 4442243, 5497455, 3141471, 3141471, 2325619, 1934952]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 179000989, 170456466, 169165770, 95319373, 95319373, 95319373, 129133695, 95319373, 95319373, 95319373, 129133695, 88983114, 71625474, 124373645, 124373645, 164654932, 194899870],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2128505, 2231772, 2253280, 4161540, 4161540, 4161540, 3014949, 4161540, 4161540, 4161540, 3014949, 4476657, 5609512, 3148311, 3148311, 2328447, 1936355]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 183256516, 183256516, 173485810, 97753575, 97753575, 97753575, 183256516, 97753575, 97753575, 97753575, 146945235, 91255505, 65640615, 122491618, 125188409, 163932886, 194405894],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2077074, 2077074, 2195160, 4058573, 4058573, 4058573, 2077074, 4058573, 4058573, 4058573, 2623556, 4361809, 6133366, 3201040, 3125484, 2340479, 1942325]⟩]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 111518200781513515 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 111518200781513515 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 111518200781513515 ≤ 113793843854048258 := by decide +kernel
end pk2_13_1_0_0_v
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

namespace pk2_13_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1045171157856,12472940617,5360462846,0],
![0,0,0,0],
![0,144250235132,0,0],
![0,0,0,1161544435],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,885288204,0],
![0,6023769043,0,193533032],
![163584530736,525202108557,91452225820,1238704207],
![11415178975622,0,0,0],
![41088687509016,0,0,0],
![0,805388223849,61894917072,0],
![40386598359171,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1081207630630,102855438937,20736818844,559874562]
  | some i => match i.val with
    | 1 => ![379917954012,95436317347,13952204032,451680044]
    | 3 => ![375235368612,95436317347,13952204032,457173446]
    | 4 => ![375235368612,95436317347,13952204032,457173446]
    | 5 => ![943316152906,97930827258,18092156249,645607427]
    | 7 => ![1184147856840,99012589393,18714480889,623955207]
    | 9 => ![955009734599,98320670314,18316428039,637804475]
    | 10 => ![1413858824830,99556272475,19027253284,613073111]
    | 12 => ![978219304599,99196513529,18761571434,622316907]
    | 13 => ![1064393732599,102180959517,20414337074,568909187]
    | 15 => ![2253232883599,97163099959,17584618526,665462284]
    | 16 => ![2712139889800,154265053300,39316763308,585846027]
    | 17 => ![1763884120432,97933801533,18093869522,645547743]
    | 18 => ![1721988139002,97439130651,17789565059,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 115699550, 115699550, 161639452, 192827340],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 115173298, 58375513, 44113891, 115699550, 115699550, 161625512, 192827340],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3406077, 6921502, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 115699550, 115699550, 161625512, 192827340],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 118892079, 119989656, 162710065, 193569320],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3301888, 3271137, 2360856, 1952436]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 139970548, 74535343, 74535343, 74535343, 145117572, 72139318, 59046131, 120634552, 120634552, 163427018, 194059812],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 2776819, 5377724, 5377724, 5377724, 2663717, 5568582, 6844137, 3253069, 3253069, 2348909, 1946508]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 129133695, 73302981, 73302981, 73302981, 142803311, 70988876, 53392025, 118994550, 120222062, 162744876, 193593136],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 3014949, 5475889, 5475889, 5475889, 2714571, 5660221, 7590544, 3299017, 3264626, 2360276, 1952148]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 129133695, 129133695, 133998390, 75503680, 75503680, 75503680, 129133695, 75503680, 75503680, 75503680, 115173298, 73043285, 64714366, 120958668, 120958668, 164110865, 194527655],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3014949, 3014949, 2908051, 5308335, 5308335, 5308335, 3014949, 5308335, 5308335, 5308335, 3406077, 5496575, 6227561, 3243988, 3243988, 2337513, 1940853]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 115173298, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 119197940, 120683350, 162813971, 193640406],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 3406077, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3293318, 3251702, 2359124, 1951577]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 146945235, 77660311, 77660311, 77660311, 129133695, 77052197, 56091132, 119953100, 122396061, 163070511, 193815914],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 2623556, 5159057, 5159057, 5159057, 3014949, 5201149, 7215574, 3272161, 3203717, 2354849, 1949455]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 133401582, 133401582, 126071825, 71037318, 71037318, 71037318, 133401582, 71037318, 71037318, 71037318, 138548606, 68873821, 85426354, 119463710, 119463710, 166609671, 196237175],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2921166, 2921166, 3100733, 5656363, 5656363, 5656363, 2921166, 5656363, 5656363, 5656363, 2808064, 5839705, 4670246, 3285872, 3285872, 2295874, 1920193]⟩,
⟨0,154264271997,0,0,0,0,0,[228585779, 228585779, 228585779, 228585779, 228585779, 228585779, 202924353, 202924353, 170456466, 115173298, 146945235, 138319500, 138319500, 138319500, 146945235, 138319500, 138319500, 138319500, 146945235, 131683488, 96750121, 134392575, 141984067, 167975832, 197171812],[1627915, 1627915, 1627915, 1627915, 1627915, 1627915, 1839373, 1839373, 2231772, 3406077, 2623556, 2813099, 2813099, 2813099, 2623556, 2813099, 2813099, 2813099, 2623556, 2958919, 4101019, 2899389, 2732573, 2273109, 1908897]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 136362344, 72613947, 72613947, 72613947, 141509368, 70345644, 73351423, 119991431, 119991431, 165152886, 195240538],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 2856106, 5530775, 5530775, 5530775, 2743004, 5711459, 5472030, 3271087, 3271087, 2320149, 1932238]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 129133695, 134593130, 127197903, 71671826, 71671826, 71671826, 134593130, 71671826, 71671826, 71671826, 129133695, 69466151, 72317618, 119676090, 119676090, 165028162, 195155210],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3014949, 2894982, 3069184, 5605820, 5605820, 5605820, 2894982, 5605820, 5605820, 5605820, 3014949, 5785906, 5554379, 3279922, 3279922, 2322228, 1933269]⟩,
⟨58839,102854653324,20483649965,0,0,0,0,[120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 120562845, 146945235, 151314741, 129133695, 78279294, 78279294, 78279294, 151728327, 78279294, 78279294, 78279294, 146945235, 77984225, 56506027, 120100445, 122730239, 163120566, 193850158],[3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 3255078, 2623556, 2550744, 3014949, 5116211, 5116211, 5116211, 2543852, 5116211, 5116211, 5116211, 2623556, 5136636, 7162164, 3268033, 3194354, 2354015, 1949042]⟩]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 101677376250710129 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 101677376250710129 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 101677376250710129 ≤ 104015510029818140 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![592945973884,19692881735,8488514127,0],
![305648641667,0,0,0],
![0,0,0,0],
![0,112638269644,0,1051198860],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8763970945,365664708,0],
![0,0,0,258574456],
![21413560372,531873127534,90281331593,717807352],
![11415178975623,0,0,553739522],
![888245891765,0,0,0],
![40200441617252,569419242331,44318775126,0],
![40386598359171,235943336340,17576141945,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1470188864857,113247230306,21139659319,548588361]
  | some i => match i.val with
    | 1 => ![379918035608,110417248581,10598993059,451680282]
    | 3 => ![375235368612,110550746442,10569040605,457173641]
    | 4 => ![375235368612,110550746442,10569040605,457173641]
    | 5 => ![1391689655266,111437005462,20010929887,580211479]
    | 7 => ![1581402726266,112900858553,20923696330,554638519]
    | 9 => ![1401735781417,111668634772,20155381355,576164319]
    | 10 => ![1761091541266,113556114083,21332252981,543191919]
    | 12 => ![1416971394231,112020017902,20374454139,570026671]
    | 13 => ![1551577506487,115165749346,22309936961,529305731]
    | 15 => ![2371415576167,110755841854,17928728675,651294276]
    | 16 => ![3054937078131,156770996680,38521921511,518572011]
    | 17 => ![1799878589989,111986518408,20353551995,570612331]
    | 18 => ![1753062706777,111557872186,20086324967,578099147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 122285609, 122285609, 115566620, 65117986, 65117986, 65117986, 122285609, 65117986, 65117986, 65117986, 124411567, 61846168, 44229434, 115699550, 115699550, 161639452, 192836877],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 3206811, 3206811, 3395057, 6186097, 6186097, 6186097, 3206811, 6186097, 6186097, 6186097, 3147248, 6522208, 9202093, 3391333, 3391333, 2378696, 1961288]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 115699550, 115699550, 161625512, 192827340],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 122111467, 122111467, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 115699550, 115699550, 161625512, 192827340],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 3211690, 3211690, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 165694371, 165694371, 156590285, 84313213, 84313213, 84313213, 146945235, 84313213, 84313213, 84313213, 167820329, 83425090, 57042335, 120156278, 120156278, 163185269, 193894424],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2311126, 2311126, 2462834, 4736493, 4736493, 4736493, 2623556, 4736493, 4736493, 4736493, 2275700, 4789348, 7093125, 3266469, 3266469, 2352937, 1948507]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 171001152, 170456466, 161605485, 91059390, 91059390, 91059390, 171001152, 91059390, 91059390, 91059390, 173127110, 86063143, 61723603, 121953394, 124413566, 163750043, 194280805],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2225189, 2231772, 2379262, 4371721, 4371721, 4371721, 2225189, 4371721, 4371721, 4371721, 2199495, 4632349, 6535253, 3216119, 3147192, 2343526, 1943837]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 166534205, 166534205, 157383974, 84683044, 84683044, 84683044, 166534205, 84683044, 84683044, 84683044, 168660163, 83842580, 57290228, 120378943, 121168542, 163215177, 193914884],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2297131, 2297131, 2449608, 4714483, 4714483, 4714483, 2297131, 4714483, 4714483, 4714483, 2261705, 4764502, 7061213, 3260230, 3238108, 2352439, 1948259]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 173376482, 170456466, 163850302, 92324271, 92324271, 92324271, 170456466, 92324271, 92324271, 92324271, 170456466, 87243943, 66157518, 123528037, 124836941, 164284974, 194646770],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2196481, 2231772, 2341855, 4307794, 4307794, 4307794, 2231772, 4307794, 4307794, 4307794, 2231772, 4564555, 6086417, 3172002, 3135331, 2334612, 1939414]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 167807884, 167807884, 158587671, 85243925, 85243925, 85243925, 146945235, 85243925, 85243925, 85243925, 169933842, 84475738, 57666178, 120512456, 122703726, 163260533, 193945914],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2275907, 2275907, 2429550, 4681103, 4681103, 4681103, 2623556, 4681103, 4681103, 4681103, 2240481, 4726821, 7012816, 3256490, 3195097, 2351683, 1947884]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 179060691, 179060691, 169222192, 90199236, 90199236, 90199236, 179060691, 90199236, 90199236, 90199236, 181186649, 90069619, 60987652, 121692032, 125850085, 163661254, 194220061],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 2127783, 2127783, 2252340, 4415194, 4415194, 4415194, 2127783, 4415194, 4415194, 4415194, 2102090, 4421745, 6620156, 3223442, 3106945, 2345005, 1944571]⟩,
⟨42118,110754961144,5276176091,0,0,0,0,[104236724, 104236724, 104236724, 104236724, 104236724, 104236724, 104236724, 104236724, 153588550, 153588550, 145149619, 81787044, 81787044, 81787044, 153588550, 81787044, 81787044, 81787044, 155714508, 77407167, 81217581, 117180016, 117180016, 166101902, 195889792],[3786586, 3786586, 3786586, 3786586, 3786586, 3786586, 3786586, 3786586, 2512854, 2512854, 2663013, 4886833, 4886833, 4886833, 2512854, 4886833, 4886833, 4886833, 2477428, 5176579, 4920724, 3349855, 3349855, 2304335, 1924391]⟩,
⟨0,156770214316,0,0,0,0,0,[223964589, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 129133695, 170456466, 146945235, 145543059, 145543059, 145543059, 250671239, 145543059, 145543059, 145543059, 202924353, 136925066, 98083828, 134866222, 142650069, 168136737, 197281893],[1665995, 1839373, 2231772, 2231772, 1839373, 1839373, 1839373, 2231772, 3014949, 2231772, 2623556, 2654368, 2654368, 2654368, 1445925, 2654368, 2654368, 2654368, 1839373, 2843740, 4044603, 2888982, 2717938, 2270427, 1907566]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 146945235, 167686360, 158472824, 89294237, 89294237, 89294237, 167686360, 89294237, 89294237, 89294237, 169812318, 84415327, 67114611, 122557251, 122557251, 164400443, 194725766],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2623556, 2277932, 2431464, 4460933, 4460933, 4460933, 2277932, 4460933, 4460933, 4460933, 2242506, 4730416, 5999488, 3199201, 3199201, 2332688, 1938459]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 166132714, 157004543, 88466909, 88466909, 88466909, 146945235, 88466909, 88466909, 88466909, 168258672, 83642995, 65959404, 120684619, 120684619, 164261073, 192827340],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2303822, 2455931, 4502746, 4502746, 4502746, 2623556, 4502746, 4502746, 4502746, 2268395, 4776380, 6104411, 3251666, 3251666, 2335010, 1961403]⟩,
⟨52591,113246443560,13966007059,0,0,0,0,[122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 122904925, 129133695, 129133695, 146945235, 87203038, 87203038, 87203038, 172256751, 87203038, 87203038, 87203038, 170456466, 86687314, 58979343, 120978809, 124637362, 163418961, 194054300],[3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3189460, 3014949, 3014949, 2623556, 4566623, 4566623, 4566623, 2210014, 4566623, 4566623, 4566623, 2231772, 4595203, 6851842, 3243424, 3140922, 2349043, 1946574]⟩]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 105792058164879065 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 105792058164879065 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 105792058164879065 ≤ 108067701237413808 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![427949098442,156723175749,5360462846,0],
![0,0,0,0],
![0,0,0,0],
![617222059415,0,0,1153888472],
![0,0,0,0],
![0,0,0,752287533],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,885288204,0],
![0,6023769043,0,0],
![163584530736,525202108557,91452225820,0],
![11415178975622,0,0,658414116],
![41088687509016,0,0,0],
![0,805388223849,44332227021,0],
![40386598359171,0,17562690051,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998784579219,99780076594,19155999670,608593887]
  | some i => match i.val with
    | 1 => ![379917954011,95436317347,13952204164,451680044]
    | 3 => ![375235368612,95436317347,13952204032,457173641]
    | 4 => ![375235368612,95436317347,13952204032,457173641]
    | 5 => ![943316152905,97930827258,18092156249,645607427]
    | 7 => ![1184147856839,99012589393,18714480889,623955207]
    | 9 => ![955009734598,98320670314,18316428039,637804475]
    | 10 => ![1413858824829,99556272475,19027253281,613073111]
    | 12 => ![978219304598,99196513529,18761571434,622316907]
    | 13 => ![1064393732598,102180958248,20414337074,593049635]
    | 15 => ![1759623218598,97657025927,17934642506,651087691]
    | 16 => ![2187697640598,135157363728,33080756584,518572011]
    | 17 => ![1354943569929,97933801533,18093869522,645547743]
    | 18 => ![1319243726949,97439130651,17789565059,656792939]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44229434, 115699550, 115699550, 161639452, 192827340],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9202093, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 115699550, 115699550, 161625512, 192827340],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 112282893, 112282893, 106113504, 59791453, 59791453, 59791453, 112282893, 59791453, 59791453, 59791453, 117429918, 58375513, 44113891, 115699550, 115699550, 161625512, 192827340],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 3506641, 3506641, 3721288, 6758154, 6758154, 6758154, 3506641, 6758154, 6758154, 6758154, 3342853, 6921502, 9225959, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 136352383, 136352383, 128860493, 72608642, 72608642, 72608642, 136352383, 72608642, 72608642, 72608642, 141499407, 70340693, 53103484, 118892079, 119989656, 162710065, 193569320],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2856324, 2856324, 3022603, 5531197, 5531197, 5531197, 2856324, 5531197, 5531197, 5531197, 2743223, 5711853, 7631757, 3301888, 3271137, 2360856, 1952436]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 139970548, 139970548, 132279858, 74535343, 74535343, 74535343, 139970548, 74535343, 74535343, 74535343, 145117572, 72139318, 59046131, 120634552, 120634552, 163427018, 194059812],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2776819, 2776819, 2945815, 5377724, 5377724, 5377724, 2776819, 5377724, 5377724, 5377724, 2663717, 5568582, 6844137, 3253069, 3253069, 2348909, 1946508]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 137656287, 137656287, 130092754, 73302981, 73302981, 73302981, 129133695, 73302981, 73302981, 73302981, 129133695, 70988876, 53392025, 118994550, 120222062, 162744876, 193593136],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2827672, 2827672, 2993874, 5475889, 5475889, 5475889, 3014949, 5475889, 5475889, 5475889, 3014949, 5660221, 7590544, 3299017, 3264626, 2360276, 1952148]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 141788994, 115173298, 129133695, 75503680, 75503680, 75503680, 141788994, 75503680, 75503680, 75503680, 146936018, 73043285, 64714366, 120958668, 120958668, 164110865, 194527655],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2736860, 3406077, 3014949, 5308335, 5308335, 5308335, 2736860, 5308335, 5308335, 5308335, 2623759, 5496575, 6227561, 3243988, 3243988, 2337513, 1940853]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 140244332, 140244332, 132538599, 74487935, 74487935, 74487935, 140244332, 74487935, 74487935, 74487935, 145391356, 72275419, 53964733, 119197940, 120683350, 162813971, 193640406],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2770802, 2770802, 2940129, 5381500, 5381500, 5381500, 2770802, 5381500, 5381500, 5381500, 2657701, 5557740, 7508743, 3293318, 3251702, 2359124, 1951577]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 149853433, 149853433, 141619728, 77660311, 77660311, 77660311, 146945235, 77660311, 77660311, 77660311, 129133695, 77052197, 56091132, 119953100, 122396061, 163070511, 193815914],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2575095, 2575095, 2740579, 5159057, 5159057, 5159057, 2623556, 5159057, 5159057, 5159057, 3014949, 5201149, 7215574, 3272161, 3203717, 2354849, 1949455]⟩,
⟨42118,97656239072,8117605717,0,0,0,0,[104271124, 104271124, 104271124, 104271124, 104271124, 104271124, 104271124, 104271124, 135436605, 135436605, 127995034, 72120984, 72120984, 72120984, 135436605, 72120984, 72120984, 72120984, 140583630, 69885451, 73246280, 119826429, 119826429, 165140201, 195231860],[3785389, 3785389, 3785389, 3785389, 3785389, 3785389, 3785389, 3785389, 2876448, 2876448, 3046850, 5570042, 5570042, 5570042, 2876448, 5570042, 5570042, 5570042, 2763347, 5748116, 5480405, 3275710, 3275710, 2320361, 1932343]⟩,
⟨0,135156576215,0,0,0,0,0,[192329927, 192329927, 192329927, 192329927, 192329927, 192329927, 170456466, 192329927, 129133695, 170456466, 146945235, 119012978, 119012978, 119012978, 146945235, 119012978, 119012978, 119012978, 146945235, 113660347, 83809235, 129796799, 135521884, 166414573, 196103702],[1967415, 1967415, 1967415, 1967415, 1967415, 1967415, 2231772, 1967415, 3014949, 2231772, 2623556, 3298501, 3298501, 3298501, 2623556, 3298501, 3298501, 3298501, 2623556, 3458716, 4766486, 3000378, 2874574, 2299125, 1921806]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 136362344, 136362344, 128869907, 72613947, 72613947, 72613947, 136362344, 72613947, 72613947, 72613947, 141509368, 70345644, 63260602, 119991431, 119991431, 163935475, 194407665],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2856106, 2856106, 3022339, 5530775, 5530775, 5530775, 2856106, 5530775, 5530775, 5530775, 2743004, 5711459, 6376904, 3271087, 3271087, 2340436, 1942304]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 115173298, 134593130, 109348142, 71671826, 71671826, 71671826, 134593130, 71671826, 71671826, 71671826, 139740154, 69466151, 62379688, 119676090, 119676090, 163829197, 194334956],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3406077, 2894982, 3608748, 5605820, 5605820, 5605820, 2894982, 5605820, 5605820, 5605820, 2781881, 5785906, 6467400, 3279922, 3279922, 2342207, 1943182]⟩,
⟨52591,99779287367,16691622650,0,0,0,0,[111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 111372037, 142537519, 129133695, 134705787, 75245014, 75245014, 75245014, 142537519, 75245014, 75245014, 75245014, 146945235, 73415385, 54472193, 119378157, 121092084, 162875194, 193682290],[3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 3538332, 2720412, 3014949, 2892507, 5326240, 5326240, 5326240, 2720412, 5326240, 5326240, 5326240, 2623556, 5466935, 7436262, 3288269, 3240250, 2358104, 1951070]⟩]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 99551391439309421 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 99551391439309421 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 99551391439309421 ≤ 101827034511844164 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013808,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![304154465581,14493490846,7326813580,0],
![0,0,0,0],
![0,0,0,0],
![0,77228122418,0,1134985966],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8615036510,0,0],
![0,0,0,300416394],
![233569003416,651801335896,151553517952,853213655],
![10687274786762,0,0,482247583],
![41522187138372,0,0,0],
![0,718019496775,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425419,126403702002,24412618182,482261943]
  | some i => match i.val with
    | 1 => ![379918035611,113882627841,9823266315,451680263]
    | 3 => ![375235368612,114009581452,9794834171,457173505]
    | 4 => ![375235368612,114009581452,9794834171,457173505]
    | 5 => ![1826965659231,121996596998,21647719516,542755863]
    | 7 => ![1962443050779,123679672425,22808244617,505448963]
    | 9 => ![1833410278389,122087294478,21724081592,540859638]
    | 10 => ![2088561803919,124512055795,23298509007,494675191]
    | 12 => ![1835623589379,122118443129,21750306745,540208263]
    | 13 => ![2019322836243,125579039640,23926958742,491972738]
    | 15 => ![3491641414329,119584600529,19438252408,598773719]
    | 16 => ![4100203804419,284762907784,56182479164,451252415]
    | 17 => ![2723486940419,122784770365,22281150280,517030719]
    | 18 => ![2658945157581,122469146819,22045552042,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 100624369, 100624369, 100624369, 65109203, 65109203, 65109203, 100624369, 65109203, 65109203, 65109203, 100624369, 60781135, 41806058, 108501210, 178843211, 160470644, 191737192],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 3937138, 3937138, 3937138, 6187000, 6187000, 6187000, 3937138, 6187000, 6187000, 6187000, 3937138, 6643980, 9747562, 3638214, 2130412, 2398173, 1974578]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60698962, 41690515, 108460176, 178813747, 160456704, 191727655],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6653460, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60698962, 41690515, 108460176, 178813747, 160456704, 191727655],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6653460, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89704366, 89704366, 89704366, 129133695, 89704366, 89704366, 89704366, 146811798, 83741359, 58349925, 114376534, 187075581, 162466585, 193102684],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4440205, 4440205, 4440205, 3014949, 4440205, 4440205, 4440205, 2626488, 4770526, 6924796, 3433798, 2030917, 2364913, 1958075]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93297322, 93297322, 93297322, 156144761, 93297322, 93297322, 93297322, 156144761, 87095477, 61692897, 115563744, 188278198, 162869900, 193378605],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4258615, 4258615, 4258615, 2470258, 4258615, 4258615, 4258615, 2470258, 4572059, 6538796, 3395138, 2016383, 2358192, 1954741]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 147255762, 89940781, 89940781, 89940781, 147255762, 89940781, 89940781, 89940781, 146945235, 83962058, 58508948, 114433009, 187154713, 162485771, 193115809],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2618382, 4428256, 4428256, 4428256, 2618382, 4428256, 4428256, 4428256, 2623556, 4757391, 6906109, 3431833, 2029961, 2364593, 1957917]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94815169, 94815169, 94815169, 164833023, 94815169, 94815169, 94815169, 164833023, 88512426, 64804944, 116668944, 188786244, 163245354, 193635466],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4182868, 4182868, 4182868, 2325479, 4182868, 4182868, 4182868, 2325479, 4500446, 6218256, 3364173, 2010243, 2351936, 1951636]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90021974, 90021974, 90021974, 147408235, 90021974, 90021974, 90021974, 147408235, 84037854, 58563562, 114452404, 187181889, 162492360, 193120317],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4424153, 4424153, 4424153, 2615841, 4424153, 4424153, 4424153, 2615841, 4752880, 6899808, 3431158, 2029633, 2364483, 1957862]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96760834, 96760834, 96760834, 146945235, 96760834, 96760834, 96760834, 160063188, 90328756, 63096437, 116062192, 189437487, 163039230, 193494450],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4100566, 4100566, 4100566, 2623556, 4100566, 4100566, 4100566, 2404962, 4408648, 6393769, 3381173, 2002372, 2355371, 1953341]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155610763, 155610763, 147060721, 82863911, 82863911, 82863911, 155610763, 82863911, 82863911, 82863911, 155610763, 77355616, 99426659, 128964365, 184785978, 167422305, 196493062],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2479156, 2479156, 2621632, 4822746, 4822746, 4822746, 2479156, 4822746, 4822746, 4822746, 2479156, 5180147, 3987801, 3019693, 2058589, 2282332, 1917100]⟩,
⟨0,284762127441,0,0,0,0,0,[202924353, 170456466, 250671239, 170456466, 202924353, 146945235, 170456466, 250671239, 170456466, 250671239, 250671239, 196623127, 196623127, 196623127, 170456466, 196623127, 196623127, 196623127, 202924353, 183552803, 114443247, 134297297, 222862897, 169233987, 197732497],[1839373, 2231772, 1445925, 2231772, 1839373, 2623556, 2231772, 1445925, 2231772, 1445925, 1445925, 1915528, 1915528, 1915528, 2231772, 1915528, 1915528, 1915528, 1839373, 2073493, 3431477, 2901483, 1675074, 2252143, 1902121]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172139239, 172139239, 162681039, 91665452, 91665452, 91665452, 172139239, 91665452, 91665452, 91665452, 172139239, 85572084, 80472048, 122232898, 187731986, 165135518, 194928593],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2211434, 2211434, 2361339, 4341091, 4341091, 4341091, 2211434, 4341091, 4341091, 4341091, 2211434, 4661574, 4965093, 3208288, 2022984, 2320439, 1936008]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170769481, 170769481, 161386543, 90936046, 90936046, 90936046, 170456466, 90936046, 90936046, 90936046, 146945235, 84891164, 78879449, 121667309, 187487843, 164943378, 194797143],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2227989, 2227989, 2382910, 4377955, 4377955, 4377955, 2231772, 4377955, 4377955, 4377955, 2623556, 4702097, 5074670, 3224134, 2025935, 2323640, 1937597]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 162886790, 162886790, 162886790, 98264424, 98264424, 98264424, 162886790, 98264424, 98264424, 98264424, 129133695, 91732396, 64107823, 116421371, 189940761, 163161249, 193577928],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2357911, 2357911, 2357911, 4036964, 4036964, 4036964, 2357911, 4036964, 4036964, 4036964, 3014949, 4337707, 6289870, 3371110, 1996290, 2353337, 1952332]⟩]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 112106275022330569 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 112106275022330569 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 112106275022330569 ≤ 114444408801438580 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013808,7791901190,3824732768,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12178928880,6300369399,0],
![0,0,0,0],
![0,0,0,46358142],
![0,46798805265,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,317422821],
![0,0,0,0],
![422650337782,607687732767,90526559219,1493392000],
![9834383786842,0,0,0],
![10846339299177,818223459062,54911396127,0],
![28794478573120,0,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425418,126403600726,24412618246,476654233]
  | some i => match i.val with
    | 1 => ![379917954011,113882716458,9823266046,451680260]
    | 3 => ![375235368612,113882716458,9823266046,457173444]
    | 4 => ![375235368612,113882716458,9823266046,457173444]
    | 5 => ![1826965659232,121996596998,21647719565,545309158]
    | 7 => ![1962443050779,123679672425,22808244393,505448868]
    | 9 => ![1833410278389,122087294478,21724081419,543412933]
    | 10 => ![2088561803919,124512055795,23298508747,494675191]
    | 12 => ![1835623589379,122118443129,21750306835,542761558]
    | 13 => ![2019322836244,125579039640,23926958794,488713838]
    | 15 => ![3491641414329,119584600529,19438252771,598773719]
    | 16 => ![3845899683418,295508996399,59244214074,451252415]
    | 17 => ![2723486940418,122784771582,22281150415,517030719]
    | 18 => ![2658945157582,122469146819,22045552334,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 100018779, 171384672, 151988213, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 99977745, 171384672, 151974273, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 99977745, 171384672, 151974273, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 125858749, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 105894103, 179674538, 153984154, 185137064],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3106703, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 3728922, 2120365, 2506262, 2054346]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 135191712, 84128892, 58853408, 107081313, 180877154, 154387469, 185412985],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 2881829, 4747462, 6866371, 3687616, 2105830, 2499541, 2051011]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 105950578, 179753669, 154003340, 185150189],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 3726957, 2119408, 2505942, 2054187]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 129133695, 85545841, 61965455, 108186513, 181385200, 154762923, 185669846],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 3014949, 4663135, 6509953, 3649163, 2099690, 2493284, 2047907]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 105969973, 179780846, 154009929, 185154697],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 3726282, 2119080, 2505832, 2054133]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 139110139, 87362170, 60256948, 107579761, 182036444, 154556799, 185528830],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 2795725, 4558580, 6704453, 3670274, 2091819, 2496719, 2049611]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 129133695, 74389031, 96587170, 120481934, 177384935, 158939874, 188527442],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 3014949, 5389378, 4107912, 3257345, 2148036, 2423681, 2013371]⟩,
⟨0,295508216056,0,0,0,0,0,[250671239, 202924353, 146945235, 202924353, 202924353, 170456466, 146945235, 250671239, 202924353, 146945235, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 250671239, 189435162, 105328673, 123586357, 218634636, 159994496, 189248946],[1445925, 1839373, 2623556, 1839373, 1839373, 2231772, 2623556, 1445925, 1839373, 2623556, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 1445925, 2002400, 3748594, 3170368, 1709916, 2406107, 2004651]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 166171541, 166171541, 157041236, 88487624, 88487624, 88487624, 166171541, 88487624, 88487624, 88487624, 146945235, 82605499, 77632559, 113750467, 180330943, 156653087, 186962973],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2303175, 2303175, 2455319, 4501699, 4501699, 4501699, 2303175, 4501699, 4501699, 4501699, 2623556, 4838124, 5160977, 3455580, 2112431, 2461787, 2032278]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 164801783, 164801783, 155746740, 87758217, 87758217, 87758217, 129133695, 87758217, 87758217, 87758217, 129133695, 81924578, 76039960, 113184878, 180086800, 156460947, 183762035],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2326000, 2326000, 2476890, 4538564, 4538564, 4538564, 3014949, 4538564, 4538564, 4538564, 3014949, 4878648, 5271215, 3475259, 2115382, 2464989, 2070964]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 95086596, 95086596, 95086596, 141933741, 95086596, 95086596, 95086596, 141933741, 88765810, 61268334, 107938940, 182539718, 154678818, 185612308],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 4171386, 4171386, 4171386, 2733679, 4171386, 4171386, 4171386, 2733679, 4487640, 6587775, 3657777, 2085737, 2494686, 2048602]⟩]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 108009705388276079 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 108009705388276079 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 108009705388276079 ≤ 110347839167384090 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![304154465580,14493490846,7326813580,0],
![0,0,0,0],
![0,0,0,0],
![0,77228122418,0,1134985966],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8615036510,0,0],
![0,0,0,300416394],
![233569003416,221974565805,151553517952,853213655],
![10687274786762,343347145991,0,482247583],
![9672080011006,804499120874,0,0],
![31850107127367,0,0,0],
![40239267319451,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896430172,123719668398,22831799302,513870518]
  | some i => match i.val with
    | 1 => ![379918035609,113882627842,9823266315,451680263]
    | 3 => ![375235368612,114009581816,9794834171,457173505]
    | 4 => ![375235368612,114009581816,9794834171,457173505]
    | 5 => ![1826965659232,121996596998,21647719516,542755863]
    | 7 => ![1962443050779,123679672425,22808244617,505448963]
    | 9 => ![1833410278389,122087294478,21724081592,540859638]
    | 10 => ![2088561803919,124512055795,23298509007,494675191]
    | 12 => ![1835623589379,122118443129,21750306745,540208263]
    | 13 => ![2019322836244,125579039640,23926958742,491972738]
    | 15 => ![2904233917779,119584700588,19438252408,598773719]
    | 16 => ![3535245456418,244865293244,47730647736,451252415]
    | 17 => ![2226449674162,122784770365,22281150280,517030719]
    | 18 => ![2169438890332,122469146819,22045552042,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 100624369, 100624369, 100624369, 65109203, 65109203, 65109203, 100624369, 65109203, 65109203, 65109203, 100624369, 60781135, 41806058, 108501210, 178843211, 160470644, 191737192],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 3937138, 3937138, 3937138, 6187000, 6187000, 6187000, 3937138, 6187000, 6187000, 6187000, 3937138, 6643980, 9747562, 3638214, 2130412, 2398173, 1974578]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60698962, 41690515, 108460176, 178813747, 160456704, 191727655],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6653460, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 100301793, 100301793, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60698962, 41690515, 108460176, 178813747, 160456704, 191727655],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 3950783, 3950783, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6653460, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 146811798, 146811798, 146811798, 89704366, 89704366, 89704366, 146811798, 89704366, 89704366, 89704366, 115173298, 83741359, 58349925, 114376534, 187075581, 162466585, 193102684],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2626488, 2626488, 2626488, 4440205, 4440205, 4440205, 2626488, 4440205, 4440205, 4440205, 3406077, 4770526, 6924796, 3433798, 2030917, 2364913, 1958075]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 156144761, 156144761, 156144761, 93297322, 93297322, 93297322, 156144761, 93297322, 93297322, 93297322, 156144761, 87095477, 61692897, 115563744, 188278198, 162869900, 193378605],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2470258, 2470258, 2470258, 4258615, 4258615, 4258615, 2470258, 4258615, 4258615, 4258615, 2470258, 4572059, 6538796, 3395138, 2016383, 2358192, 1954741]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 147255762, 147255762, 146945235, 89940781, 89940781, 89940781, 146945235, 89940781, 89940781, 89940781, 146945235, 83962058, 58508948, 114433009, 187154713, 162485771, 193115809],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2618382, 2618382, 2623556, 4428256, 4428256, 4428256, 2623556, 4428256, 4428256, 4428256, 2623556, 4757391, 6906109, 3431833, 2029961, 2364593, 1957917]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 164833023, 164833023, 164833023, 94815169, 94815169, 94815169, 164833023, 94815169, 94815169, 94815169, 164833023, 88512426, 64804944, 116668944, 188786244, 163245354, 193635466],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2325479, 2325479, 2325479, 4182868, 4182868, 4182868, 2325479, 4182868, 4182868, 4182868, 2325479, 4500446, 6218256, 3364173, 2010243, 2351936, 1951636]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 147408235, 147408235, 147408235, 90021974, 90021974, 90021974, 147408235, 90021974, 90021974, 90021974, 147408235, 84037854, 58563562, 114452404, 187181889, 162492360, 193120317],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2615841, 2615841, 2615841, 4424153, 4424153, 4424153, 2615841, 4424153, 4424153, 4424153, 2615841, 4752880, 6899808, 3431158, 2029633, 2364483, 1957862]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 160063188, 160063188, 160063188, 96760834, 96760834, 96760834, 160063188, 96760834, 96760834, 96760834, 160063188, 90328756, 63096437, 116062192, 189437487, 163039230, 193494450],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2404962, 2404962, 2404962, 4100566, 4100566, 4100566, 2404962, 4100566, 4100566, 4100566, 2404962, 4408648, 6393769, 3381173, 2002372, 2355371, 1953341]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 155610763, 155610763, 147060721, 82863911, 82863911, 82863911, 155610763, 82863911, 82863911, 82863911, 155610763, 77355616, 84932074, 123816814, 184785978, 165673600, 195296713],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2479156, 2479156, 2621632, 4822746, 4822746, 4822746, 2479156, 4822746, 4822746, 4822746, 2479156, 5180147, 4699663, 3163912, 2058589, 2311472, 1931559]⟩,
⟨0,244864512901,0,0,0,0,0,[170456466, 202924353, 146945235, 170456466, 243541285, 170456466, 243541285, 243541285, 202924353, 250671239, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 146945235, 159125545, 100502609, 129346473, 214104522, 167552113, 196581869],[2231772, 1839373, 2623556, 2231772, 1504678, 2231772, 1504678, 1504678, 1839373, 1445925, 1839373, 2231772, 2231772, 2231772, 1839373, 2231772, 2231772, 2231772, 2623556, 2420587, 3942288, 3010273, 1747245, 2280169, 1916027]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 172139239, 172139239, 162681039, 91665452, 91665452, 91665452, 172139239, 91665452, 91665452, 91665452, 172139239, 85572084, 68207399, 117877279, 187731986, 163655844, 193916297],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2211434, 2211434, 2361339, 4341091, 4341091, 4341091, 2211434, 4341091, 4341091, 4341091, 2211434, 4661574, 5900234, 3330319, 2022984, 2345096, 1948242]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 170404609, 170404609, 161386543, 90936046, 90936046, 90936046, 170404609, 90936046, 90936046, 90936046, 146945235, 84891164, 66800629, 117377684, 187487843, 163486124, 191727655],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2232636, 2232636, 2382910, 4377955, 4377955, 4377955, 2232636, 4377955, 4377955, 4377955, 2623556, 4702097, 6028006, 3344317, 2025935, 2347924, 1974694]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 153695982, 153695982, 153695982, 93370248, 93370248, 93370248, 153695982, 93370248, 93370248, 93370248, 153695982, 87163555, 60815769, 115252244, 188302607, 162764078, 193306209],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2511064, 2511064, 2511064, 4254929, 4254929, 4254929, 2511064, 4254929, 4254929, 4254929, 2511064, 4568618, 6639985, 3403865, 2016088, 2359956, 1955616]⟩]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 109718480670321983 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 109718480670321983 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 109718480670321983 ≤ 111994123742856726 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7791901190,3824732767,415576691],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9278269957,6300369399,0],
![0,0,0,0],
![0,0,0,46358142],
![0,49699464188,0,1195932000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,317422821],
![0,6587587198,0,0],
![422650337782,282979146860,777324105,1493392000],
![9834383786842,1142932044969,144660631242,0],
![10002115557800,0,0,0],
![29638702314497,0,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896430172,123719668398,22831799593,515907538]
  | some i => match i.val with
    | 1 => ![379917954010,113882716458,9823266046,451680260]
    | 3 => ![375235368612,113882716458,9823266046,457173444]
    | 4 => ![375235368612,113882716458,9823266046,457173444]
    | 5 => ![1826965659232,121996596998,21647719565,545309158]
    | 7 => ![1962443050779,123679672425,22808244393,505448868]
    | 9 => ![1833410278389,122087294478,21724081419,543412933]
    | 10 => ![2088561803919,124512055795,23298508747,494675191]
    | 12 => ![1835623589379,122118443129,21750306835,542761558]
    | 13 => ![2019322836244,125579039640,23926958793,488713838]
    | 15 => ![2904233917779,119584600969,19438252608,598773719]
    | 16 => ![3449990671418,248467891450,48757086331,451252415]
    | 17 => ![2226449674162,122784770365,22281150415,517030719]
    | 18 => ![2169438890332,122469146819,22045552333,523207583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79671320, 79671320, 79671320, 61759600, 61759600, 61759600, 79671320, 61759600, 61759600, 61759600, 79671320, 57654193, 38966569, 100018779, 171384672, 151988213, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5019858, 5019858, 5019858, 6531101, 6531101, 6531101, 5019858, 6531101, 6531101, 6531101, 5019858, 7014359, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 99977745, 171384672, 151974273, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 61759600, 61759600, 61759600, 79348744, 61759600, 61759600, 61759600, 79348744, 57654193, 38851026, 99977745, 171384672, 151974273, 183762035],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 6531101, 6531101, 6531101, 5042186, 6531101, 6531101, 6531101, 5042186, 7014359, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 86526538, 86526538, 86526538, 115173298, 86526538, 86526538, 86526538, 125858749, 80774774, 55510436, 105894103, 179674538, 153984154, 185137064],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 4604771, 4604771, 4604771, 3406077, 4604771, 4604771, 4604771, 3106703, 4947077, 7290328, 3728922, 2120365, 2506262, 2054346]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 135191712, 135191712, 135191712, 90119494, 90119494, 90119494, 135191712, 90119494, 90119494, 90119494, 129133695, 84128892, 58853408, 107081313, 180877154, 154387469, 185412985],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2881829, 2881829, 2881829, 4419224, 4419224, 4419224, 2881829, 4419224, 4419224, 4419224, 3014949, 4747462, 6866371, 3687616, 2105830, 2499541, 2051011]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 86762952, 86762952, 86762952, 126302713, 86762952, 86762952, 86762952, 126302713, 80995473, 55669459, 105950578, 179753669, 154003340, 185150189],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 4590701, 4590701, 4590701, 3094264, 4590701, 4590701, 4590701, 3094264, 4933942, 7269857, 3726957, 2119408, 2505942, 2054187]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 143879974, 143879974, 143879974, 91637340, 91637340, 91637340, 143879974, 91637340, 91637340, 91637340, 143879974, 85545841, 61965455, 108186513, 181385200, 154762923, 185669846],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2690912, 2690912, 2690912, 4342511, 4342511, 4342511, 2690912, 4342511, 4342511, 4342511, 2690912, 4663135, 6509953, 3649163, 2099690, 2493284, 2047907]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 86844145, 86844145, 86844145, 126455186, 86844145, 86844145, 86844145, 126455186, 81071269, 55724073, 105969973, 179780846, 154009929, 185154697],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 4585869, 4585869, 4585869, 3089992, 4585869, 4585869, 4585869, 3089992, 4929431, 7262827, 3726282, 2119080, 2505832, 2054133]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 93583006, 93583006, 93583006, 139110139, 93583006, 93583006, 93583006, 115173298, 87362170, 60256948, 107579761, 182036444, 154556799, 185528830],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 4244177, 4244177, 4244177, 2795725, 4244177, 4244177, 4244177, 3406077, 4558580, 6704453, 3670274, 2091819, 2496719, 2049611]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 149643065, 149643065, 141420918, 79686083, 79686083, 79686083, 149643065, 79686083, 79686083, 79686083, 129133695, 74389031, 82092585, 115334383, 177384935, 157191169, 187331093],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2578600, 2578600, 2744948, 5018836, 5018836, 5018836, 2578600, 5018836, 5018836, 5018836, 3014949, 5389378, 4868650, 3401564, 2148036, 2452821, 2027829]⟩,
⟨0,248467111107,0,0,0,0,0,[202924353, 202924353, 170456466, 146945235, 237668126, 202924353, 146945235, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 237668126, 170456466, 170456466, 170456466, 202924353, 159125545, 95559414, 120116940, 207767146, 158815880, 188442614],[1839373, 1839373, 2231772, 2623556, 1553074, 1839373, 2623556, 1839373, 1839373, 1839373, 2231772, 2231772, 2231772, 2231772, 1553074, 2231772, 2231772, 2231772, 1839373, 2420587, 4151386, 3267571, 1799467, 2425747, 2014396]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 153379003, 153379003, 153379003, 88487624, 88487624, 88487624, 153379003, 88487624, 88487624, 88487624, 129133695, 82605499, 65367910, 109394848, 180330943, 155173413, 185950677],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 2516346, 2516346, 2516346, 4501699, 4501699, 4501699, 2516346, 4501699, 4501699, 4501699, 3014949, 4838124, 6160423, 3607123, 2112431, 2486444, 2044513]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 149451559, 149451559, 149451559, 87758217, 87758217, 87758217, 149451559, 87758217, 87758217, 87758217, 146945235, 81924578, 63961140, 108895253, 180086800, 155003693, 185834565],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 2581791, 2581791, 2581791, 4538564, 4538564, 4538564, 2581791, 4538564, 4538564, 4538564, 2623556, 4878648, 6304939, 3624505, 2115382, 2489272, 2045916]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 90192419, 90192419, 90192419, 132742933, 90192419, 90192419, 90192419, 129133695, 84196969, 57976280, 106769813, 180901564, 154281647, 185340589],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 4415538, 4415538, 4415538, 2935639, 4415538, 4415538, 4415538, 3014949, 4743411, 6972896, 3698454, 2105535, 2501304, 2051886]⟩]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 105622241821462595 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 105622241821462595 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 105622241821462595 ≤ 107897884893997338 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1204359363448,20739559481,5368559976,324031346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1129846456820,123135119261,10991474196,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,816660194],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,240230394],
![0,0,0,0],
![0,419023774609,82991242335,109405905],
![6769390769857,0,0,1441747699],
![37375201195254,0,0,0],
![0,727209486885,28355084214,0],
![37615316822010,230460374469,17302666793,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2978084804139,142830571354,28641852687,395141543]
  | some i => match i.val with
    | 1 => ![379917954011,113882685133,9823265928,451680227]
    | 3 => ![375235369144,113882685133,9823265928,457173444]
    | 4 => ![375235369144,113882685133,9823265928,457173444]
    | 5 => ![2475287326119,134841968236,23806179896,496425029]
    | 7 => ![2629926517809,136737481065,25293427528,450938789]
    | 9 => ![2473890948249,134824936310,25430284520,496851559]
    | 10 => ![2692105969059,137825673999,25891440932,440973523]
    | 12 => ![2450175539059,134535878692,25261055282,504098709]
    | 13 => ![2709564732429,138131224780,26059350923,438175599]
    | 15 => ![4825256245509,132422203552,21588602725,557078174]
    | 16 => ![7007277636059,328903165118,67643402697,383865567]
    | 17 => ![4155748649949,136130948356,24823104863,464115864]
    | 18 => ![3082299741059,135885225016,24629215742,470276424]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 151762675, 151762675, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113134153, 113134187, 139497828, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 2543280, 2543280, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3477023, 3477022, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 151500848, 151500848, 143864187, 81062744, 81062744, 81062744, 146945235, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 2547643, 2547643, 2691259, 4929939, 4929939, 4929939, 2623556, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 88324464, 151500848, 151500848, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 4509945, 2547643, 2547643, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,134841161443,6214528462,0,0,0,0,[138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 138407917, 201584301, 201584301, 191195802, 107732570, 107732570, 107732570, 201584301, 107732570, 107732570, 107732570, 170456466, 100571157, 88958536, 121919729, 122060979, 142150354, 173859556],[2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 2811156, 1855569, 1855569, 1981121, 3664957, 3664957, 3664957, 1855569, 3664957, 3664957, 3664957, 2231772, 3939388, 4477899, 3217062, 3213105, 2728919, 2190643]⟩,
⟨50434,136736689061,5020191132,0,0,0,0,[147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 147054706, 210231090, 210231090, 199367492, 112337052, 112337052, 112337052, 210231090, 112337052, 112337052, 112337052, 202924353, 104869560, 92774337, 123602134, 123602168, 142610713, 174174503],[2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 2621732, 1779163, 1779163, 1882360, 3504756, 3504756, 3504756, 1779163, 3504756, 3504756, 3504756, 1839373, 3764568, 4285047, 3169926, 3169925, 2718803, 2186837]⟩,
⟨53259,134824139692,7560709454,0,0,0,0,[138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 138329841, 201506225, 201506225, 170456466, 107818852, 107818852, 107818852, 201506225, 107818852, 107818852, 107818852, 170456466, 105265101, 88924081, 121903948, 123743989, 142146197, 173856712],[2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 2812872, 1856512, 1856512, 2231772, 3661955, 3661955, 3661955, 1856512, 3661955, 3661955, 3661955, 2231772, 3750806, 4479641, 3217504, 3165952, 2729011, 2190677]⟩,
⟨49792,137824887298,5236392059,0,0,0,0,[150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 150531528, 213707912, 202924353, 202653280, 114188487, 114188487, 114188487, 170456466, 114188487, 114188487, 114188487, 213707912, 106597923, 94308648, 124221837, 124221871, 142795820, 174301142],[2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 2563795, 1750513, 1839373, 1842649, 3440341, 3440341, 3440341, 2231772, 3440341, 3440341, 3440341, 1750513, 3704434, 4207502, 3152564, 3152563, 2714736, 2185306]⟩,
⟨56174,134535034378,11444152493,0,0,0,0,[137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 137003762, 200180146, 200180146, 199189623, 107109314, 107109314, 107109314, 200180146, 107109314, 107109314, 107109314, 200180146, 104775999, 88338886, 121635917, 123568622, 142075596, 173808412],[2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 2842011, 1872539, 1872539, 1884510, 3686642, 3686642, 3686642, 1872539, 3686642, 3686642, 3686642, 1872539, 3767823, 4509217, 3225014, 3170865, 2730562, 2191261]⟩,
⟨60565,138130430635,12639526110,0,0,0,0,[151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 151507747, 214684131, 214684131, 203575861, 114708331, 114708331, 114708331, 214684131, 114708331, 114708331, 114708331, 202924353, 107083211, 94739451, 124395837, 124395871, 142847795, 174336699],[2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 2547528, 1742469, 1742469, 1834004, 3422254, 3422254, 3422254, 1742469, 3422254, 3422254, 3422254, 1839373, 3687550, 4186070, 3147689, 3147688, 2713594, 2184876]⟩,
⟨24463,132421388357,1202578793,0,0,0,0,[125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 125515026, 189418946, 170456466, 179011311, 100867006, 100867006, 100867006, 170456466, 100867006, 100867006, 100867006, 189418946, 94161974, 146945235, 119676343, 119762971, 149146183, 178645643],[3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 3116333, 2002596, 2231772, 2128380, 3926874, 3926874, 3926874, 2231772, 3926874, 3926874, 3926874, 2002596, 4214915, 2623556, 3279915, 3277488, 2586880, 2132800]⟩,
⟨0,328902384775,0,0,0,0,0,[327800809, 202924353, 327800809, 250671239, 327800809, 250671239, 327800809, 250671239, 170456466, 202924353, 327800809, 243451526, 243451526, 243451526, 170456466, 243451526, 243451526, 243451526, 202924353, 227268332, 200787736, 167488118, 167488153, 155642034, 183089679],[1050459, 1839373, 1050459, 1445925, 1050459, 1445925, 1050459, 1445925, 2231772, 1839373, 1050459, 1505417, 1505417, 1505417, 2231772, 1505417, 1505417, 1505417, 1839373, 1638772, 1865196, 2281236, 2281235, 2478635, 2079090]⟩,
⟨42357,136130143976,3228760714,0,0,0,0,[144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 144320270, 208224190, 208224190, 196783300, 110880944, 110880944, 110880944, 202924353, 110880944, 110880944, 110880944, 202924353, 103510245, 130424789, 123114753, 123114787, 147153067, 177282084],[2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 2681237, 1795701, 1795701, 1913592, 3555418, 3555418, 3555418, 1839373, 3555418, 3555418, 3555418, 1839373, 3815065, 2986578, 3183581, 3183580, 2620093, 2149279]⟩,
⟨35161,135884383781,2304731396,0,0,0,0,[143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 143193008, 146945235, 207096928, 195717976, 110280668, 110280668, 110280668, 202924353, 110280668, 110280668, 110280668, 146945235, 102949872, 103936881, 122886907, 122913866, 143957422, 175095834],[2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2706008, 2623556, 1804990, 1926468, 3576303, 3576303, 3576303, 1839373, 3576303, 3576303, 3576303, 2623556, 3838768, 3797018, 3189965, 3189209, 2689211, 2175702]⟩,
⟨66735,142829780352,17985204334,0,0,0,0,[166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 166522293, 202924353, 202924353, 217765432, 122703693, 122703693, 122703693, 202924353, 122703693, 122703693, 122703693, 229698677, 114547089, 101365324, 127072004, 127072039, 143647176, 174883583],[2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 2297330, 1839373, 1839373, 1717078, 3195098, 3195098, 3195098, 1839373, 3195098, 3195098, 3195098, 1618745, 3427864, 3905795, 3072711, 3072710, 2696028, 2178267]⟩]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 120656608344406503 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 120656608344406503 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 120656608344406503 ≤ 123078887181342366 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013808,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![897403822435,24171707812,10606281486,0],
![0,0,0,0],
![0,0,0,0],
![463395498074,118590924858,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11271238310,0,0],
![0,0,0,258555147],
![0,59083200869,85643685774,119180025],
![7253948149420,358551691501,0,1325598681],
![54418855855,0,0,0],
![41146935590348,681074372653,55257744272,0],
![39148176997450,239442976496,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933418,130304509287,26410401048,432325707]
  | some i => match i.val with
    | 1 => ![379918035610,113882774038,9823266001,451680263]
    | 3 => ![375235372409,114009587458,9794834143,457173444]
    | 4 => ![375235372409,114009587458,9794834143,457173444]
    | 5 => ![1826965633567,121996625980,21647719522,548169971]
    | 7 => ![1962443050778,123679672425,22808244342,505448456]
    | 9 => ![1833410278388,122087330178,21724081324,546137681]
    | 10 => ![2088561803918,124512055795,23298508662,494675191]
    | 12 => ![1835623589378,122118517452,21750306734,545439986]
    | 13 => ![2019322805347,125579045805,23926958968,487512001]
    | 15 => ![4298205727741,119584678460,19438252444,604452631]
    | 16 => ![5711009869358,181916291454,57733698008,406183307]
    | 17 => ![3405964319273,122784821926,22281150503,519949511]
    | 18 => ![3306713925418,122469159960,22045551910,528283251]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 113941308, 113941308, 151744844, 183545392],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3448941, 3448941, 2543577, 2073582]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 187523176, 187523176, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 187523176, 93219558, 78659747, 121786291, 122060292, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2025508, 2025508, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 2025508, 4262545, 5089877, 3220801, 3213124, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 194270413, 183596215, 99426825, 99426825, 99426825, 170456466, 99426825, 99426825, 99426825, 146945235, 96573676, 82002719, 123366422, 123376295, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 1943962, 2072968, 3987794, 3987794, 3987794, 2231772, 3987794, 3987794, 3987794, 2623556, 4108482, 4873998, 3176530, 3176254, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 177639275, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 170456466, 93440257, 78818770, 121861457, 122148881, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2144962, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2231772, 4251391, 5078870, 3218695, 3210642, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 197120787, 97990625, 85114766, 123884341, 123884341, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 1909514, 4048545, 4688790, 3162020, 3162020, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 188119613, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 121887271, 122179306, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2018300, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 3217972, 3209790, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 200774566, 99806955, 83406259, 124029837, 124535585, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 1865355, 3971714, 4790469, 3157943, 3143774, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 174677437, 174677437, 165079776, 93017028, 93017028, 93017028, 170456466, 93017028, 93017028, 93017028, 174677437, 86833815, 139638874, 119704559, 119704559, 161097637, 189939413],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2180758, 2180758, 2321368, 4272781, 4272781, 4272781, 2231772, 4272781, 4272781, 4272781, 2180758, 4586484, 2784107, 3279125, 3279125, 2387725, 1996306]⟩,
⟨0,181915486690,0,0,0,0,0,[202924353, 202924353, 250671239, 202924353, 202924353, 202924353, 250671239, 202924353, 250671239, 202924353, 170456466, 211578779, 211578779, 211578779, 170456466, 211578779, 211578779, 211578779, 250671239, 197514294, 174500546, 159568475, 159568475, 165303538, 192821361],[1839373, 1839373, 1445925, 1839373, 1839373, 1839373, 1445925, 1839373, 1445925, 1839373, 2231772, 1768058, 1768058, 1768058, 2231772, 1768058, 1768058, 1768058, 1445925, 1904758, 2182896, 2413206, 2413206, 2317639, 1961475]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 191205913, 95050283, 117622356, 122830084, 122830084, 158441445, 188126767],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 1980999, 4172922, 3337462, 3191557, 3191557, 2431987, 2018213]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 170456466, 179405597, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 146945235, 94369363, 115173298, 122521825, 122521825, 158145978, 187924628],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 2231772, 2123615, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 2623556, 4204434, 3406077, 3200193, 3200193, 2436910, 2020656]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 202924353, 210635416, 202924353, 107399266, 107399266, 107399266, 202924353, 107399266, 107399266, 107399266, 170456466, 106984534, 88578025, 126474389, 127109100, 154937380, 185729516],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 1839373, 1775832, 1839373, 3676553, 3676553, 3676553, 1839373, 3676553, 3676553, 3676553, 2231772, 3690983, 4497130, 3089454, 3071672, 2490377, 2047186]⟩]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 115721797515861567 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 115721797515861567 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 115721797515861567 ≤ 118144076352797430 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![897403822435,24171707812,10606281486,0],
![463395498074,0,0,0],
![0,0,0,0],
![0,118590924858,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11271238310,0,258555147],
![0,0,0,0],
![0,410559753015,15058863408,119180025],
![6966206255809,0,69834347632,1346357726],
![0,0,0,0],
![37375201195254,958518622014,45657751006,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2228913933418,130304503910,26410401048,432325707]
  | some i => match i.val with
    | 1 => ![379918035609,113882812877,9823266001,451680263]
    | 3 => ![375235372408,114009576172,9794834143,457173444]
    | 4 => ![375235372408,114009576172,9794834143,457173444]
    | 5 => ![1826965646330,121996596998,21647719516,543471421]
    | 7 => ![1962443050778,123679672425,22808244727,505448491]
    | 9 => ![1833410278388,122087294478,21724081702,541391846]
    | 10 => ![2088561803918,124512055795,23298508662,494675191]
    | 12 => ![1835623589378,122118443129,21750306734,540677746]
    | 13 => ![2019322818410,125579045805,23926958714,481399726]
    | 15 => ![4298205727741,119584664553,19438252444,600430546]
    | 16 => ![5493681473918,303608817753,60350259613,383865567]
    | 17 => ![3405964319273,122784771903,22281150503,520215886]
    | 18 => ![2851346903738,122469146819,22045552152,528126956]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 113163616, 113163650, 139497828, 172044872],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3475998, 3475997, 2787206, 2212575]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134187, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134187, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 187523176, 187523176, 170456466, 95373531, 95373531, 95373531, 170456466, 95373531, 95373531, 95373531, 170456466, 93219558, 78659747, 121192246, 121396021, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2025508, 2025508, 2231772, 4159249, 4159249, 4159249, 2231772, 4159249, 4159249, 4159249, 2231772, 4262545, 5089877, 3237444, 3231735, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 194270413, 194270413, 183596215, 99426825, 99426825, 99426825, 194270413, 99426825, 99426825, 99426825, 170456466, 96573676, 82002719, 122598603, 122598638, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 1943962, 1943962, 2072968, 3987794, 3987794, 3987794, 1943962, 3987794, 3987794, 3987794, 2231772, 4108482, 4873998, 3198042, 3198041, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 177639275, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 187967140, 93440257, 78818770, 121269165, 121475153, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2144962, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2020142, 4251391, 5078870, 3235289, 3229518, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 197120787, 97990625, 85114766, 123106649, 123106683, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 1909514, 4048545, 4688790, 3183808, 3183807, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 170456466, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 121295581, 121502329, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2231772, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 3234549, 3228756, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 200774566, 99806955, 83406259, 123488116, 123757927, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 1865355, 3971714, 4790469, 3173121, 3165561, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 174677437, 170456466, 165079776, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 139638874, 119085501, 119106418, 148850621, 178438893],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2180758, 2231772, 2321368, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 2784107, 3296469, 3295883, 2591805, 2135298]⟩,
⟨0,303608037410,0,0,0,0,0,[202924353, 170456466, 170456466, 250671239, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 205076610, 205076610, 205076610, 250671239, 205076610, 205076610, 205076610, 202924353, 205076610, 169137852, 161502246, 161502280, 152409538, 180878217],[1839373, 2231772, 2231772, 1445925, 2231772, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 1821638, 1821638, 1821638, 1445925, 1821638, 1821638, 1821638, 1839373, 1821638, 2253745, 2380982, 2380982, 2532501, 2105817]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 191205913, 95050283, 117622356, 122052392, 122052426, 146194429, 176626247],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 1980999, 4172922, 3337462, 3213345, 3213344, 2640054, 2157206]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 179405597, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 115173298, 94369363, 103936881, 121759779, 121808283, 144543340, 175496680],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2123615, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 3406077, 4204434, 3797018, 3221543, 3220185, 2676336, 2170857]⟩,
⟨66735,130303715712,20513948393,0,0,0,0,[153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 153548757, 170456466, 170456466, 202924353, 107399266, 107399266, 107399266, 170456466, 107399266, 107399266, 107399266, 202924353, 106984534, 88578025, 125989679, 126331442, 142690364, 174228996],[2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2513517, 2231772, 2231772, 1839373, 3676553, 3676553, 3676553, 2231772, 3676553, 3676553, 3676553, 1839373, 3690983, 4497130, 3103034, 3093459, 2717053, 2186178]⟩]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 112057110412397921 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 112057110412397921 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 112057110412397921 ≤ 114479389249333784 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,160342068844,10354807927,0],
![0,0,0,0],
![0,0,0,0],
![776035718024,0,0,897777796],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,143042389],
![0,0,0,0],
![0,0,0,0],
![0,5309137358,1294996881,0],
![0,0,0,0],
![0,71185818554,85010067185,242872366],
![7112304632097,335298948080,0,1321243742],
![39502767798654,0,0,0],
![0,706564951380,33941450943,0],
![38408058643611,239547902064,17069207564,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1719067996641,120040444272,24718260962,463477315]
  | some i => match i.val with
    | 1 => ![379918035609,110417254980,10598993238,451680121]
    | 3 => ![375235371463,110550757911,10569041043,457173444]
    | 4 => ![375235371463,110550757911,10569041043,457173444]
    | 5 => ![1391689655267,111436970066,20010929931,591333378]
    | 7 => ![1581402726267,112900922612,20923696281,554639253]
    | 9 => ![1401735781418,111668628494,20155381616,585526008]
    | 10 => ![1761091541267,113556116444,21332253156,543191919]
    | 12 => ![1416971387501,112020021506,20374454167,576719418]
    | 13 => ![1551577506488,115165749346,22309937116,516398233]
    | 15 => ![3651538268267,109189446854,18110269027,647669113]
    | 16 => ![4817425282197,170456282490,50683192321,548721521]
    | 17 => ![2887586639018,111986443543,20353552086,577558968]
    | 18 => ![2338957297267,111557883104,20086325251,588302313]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 113165192, 113165207, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3475943, 3475943, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134169, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134169, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 170456466, 166844646, 86478740, 86478740, 86478740, 176544917, 86478740, 86478740, 86478740, 170456466, 86478740, 71323728, 118524298, 120902313, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2231772, 2291958, 4607616, 4607616, 4607616, 2158188, 4607616, 4607616, 4607616, 2231772, 4607616, 5633548, 3312192, 3245567, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 181851698, 181851698, 171859846, 92154694, 92154694, 92154694, 181851698, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 119881519, 121848185, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2094052, 2094052, 2214811, 4316364, 4316364, 4316364, 2094052, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 3274167, 3219067, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 170456466, 177384751, 167638336, 86779306, 86779306, 86779306, 146945235, 86779306, 86779306, 86779306, 129133695, 86779306, 71571621, 118739088, 121052004, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2231772, 2148038, 2278733, 4589728, 4589728, 4589728, 2623556, 4589728, 4589728, 4589728, 3014949, 4589728, 5613802, 3306174, 3241373, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 184227028, 184227028, 174104663, 97530735, 97530735, 97530735, 170456466, 97530735, 97530735, 97530735, 191756079, 95323769, 80438911, 120489015, 122271560, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2065344, 2065344, 2187681, 4067999, 4067999, 4067999, 2231772, 4067999, 4067999, 4067999, 1974350, 4161354, 4967065, 3257146, 3207205, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 170456466, 178658430, 168842032, 87235138, 87235138, 87235138, 178658430, 87235138, 87235138, 87235138, 186187481, 87235138, 71947571, 119064834, 121279022, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2231772, 2132645, 2258674, 4565000, 4565000, 4565000, 2132645, 4565000, 4565000, 4565000, 2041651, 4565000, 5583855, 3297048, 3235013, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 189911237, 170456466, 179476553, 91262366, 91262366, 91262366, 170456466, 91262366, 91262366, 91262366, 170456466, 91262366, 75269045, 121295927, 123284704, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 1996646, 2231772, 2122757, 4361463, 4361463, 4361463, 2231772, 4361463, 4361463, 4361463, 2231772, 4361463, 5324576, 3234539, 3178820, 2608423, 2123976]⟩,
⟨42118,109188610000,5615955538,0,0,0,0,[105292191, 105292191, 105292191, 105292191, 105292191, 105292191, 105292191, 105292191, 165494562, 165494562, 156401455, 88127068, 88127068, 88127068, 165494562, 88127068, 88127068, 88127068, 173023614, 86011676, 127086662, 116440600, 118932716, 154104927, 183652637],[3749863, 3749863, 3749863, 3749863, 3749863, 3749863, 3749863, 3749863, 2314456, 2314456, 2465980, 4519922, 4519922, 4519922, 2314456, 4519922, 4519922, 4519922, 2200746, 4635412, 3072300, 3370571, 3300749, 2504249, 2072286]⟩,
⟨0,170455493590,0,0,0,0,0,[250671239, 250671239, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 146945235, 170456466, 129133695, 188972031, 188972031, 188972031, 202924353, 188972031, 188972031, 188972031, 202924353, 180153072, 146945235, 152687025, 152687041, 157575759, 186027152],[1445925, 1445925, 2231772, 1839373, 1839373, 1839373, 2231772, 1839373, 2623556, 2231772, 3014949, 2007997, 2007997, 2007997, 1839373, 2007997, 2007997, 2007997, 1839373, 2114581, 2623556, 2527877, 2527876, 2446412, 2043588]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95072217, 95072217, 95072217, 178536906, 95072217, 95072217, 95072217, 170456466, 92495153, 108235762, 119033754, 121257362, 151830653, 182096727],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4171994, 4171994, 4171994, 2134114, 4171994, 4171994, 4171994, 2231772, 4299157, 3647450, 3297918, 3235620, 2542147, 2091091]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 115173298, 129133695, 146945235, 129133695, 94244889, 94244889, 94244889, 129133695, 94244889, 94244889, 94244889, 146945235, 91722821, 94698049, 118636405, 120980443, 150197390, 180979356],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3406077, 3014949, 2623556, 3014949, 4210725, 4210725, 4210725, 3014949, 4210725, 4210725, 4210725, 2623556, 4338191, 4187822, 3309051, 3243378, 2569363, 2104595]⟩,
⟨66735,120039657543,22586041813,0,0,0,0,[143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 146945235, 146945235, 151564967, 96273452, 96273452, 96273452, 202924353, 96273452, 96273452, 96273452, 202924353, 96273452, 79401961, 123295002, 125780376, 148351987, 179716852],[2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2623556, 2623556, 2546574, 4121182, 4121182, 4121182, 1839373, 4121182, 4121182, 4121182, 1839373, 4121182, 5038502, 3178531, 3108899, 2600114, 2119853]⟩]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 107783359369596683 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 107783359369596683 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 107783359369596683 ≤ 110205638206532546 := by decide +kernel
end pk2_20_20_0_0_v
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

namespace pk2_20_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,24753903308,10354807927,0],
![0,135588165536,0,0],
![0,0,0,0],
![776035718024,0,0,892355758],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1294996881,148464426],
![0,5309137358,0,0],
![0,71185818554,11288958793,242872366],
![7112304632097,335298948080,73721108392,1321243742],
![0,0,0,0],
![37375201195254,962106790337,45657751006,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1719067996641,120040444272,24718261019,463477315]
  | some i => match i.val with
    | 1 => ![379918035610,110417174712,10598993238,451680121]
    | 3 => ![375235371463,110550757911,10569040675,457173444]
    | 4 => ![375235371463,110550757911,10569040675,457173444]
    | 5 => ![1391689655268,111436970066,20010929970,595905680]
    | 7 => ![1581402726268,112900922612,20923696450,554639254]
    | 9 => ![1401735781418,111668628494,20155381785,590127856]
    | 10 => ![1761091541268,113556116444,21332253325,543191919]
    | 12 => ![1416971387501,112020021506,20374454167,582140712]
    | 13 => ![1551577506488,115165749346,22309937285,516398261]
    | 15 => ![3651538268268,109189446854,18110269074,647669114]
    | 16 => ![4817425293409,162765424808,50683191881,518572011]
    | 17 => ![2887586639018,111986443543,20353552255,577558969]
    | 18 => ![2824290272347,111557883104,20086325028,588302314]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 113165192, 113165226, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3475943, 3475942, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134187, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134187, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 170456466, 166844646, 86478740, 86478740, 86478740, 176544917, 86478740, 86478740, 86478740, 115173298, 86478740, 71323728, 118524298, 120902332, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2231772, 2291958, 4607616, 4607616, 4607616, 2158188, 4607616, 4607616, 4607616, 3406077, 4607616, 5633548, 3312192, 3245567, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 181851698, 170456466, 170456466, 92154694, 92154694, 92154694, 181851698, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 119881519, 121848204, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2094052, 2231772, 2231772, 4316364, 4316364, 4316364, 2094052, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 3274167, 3219066, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 177384751, 177384751, 167638336, 86779306, 86779306, 86779306, 129133695, 86779306, 86779306, 86779306, 170456466, 86779306, 71571621, 118739088, 121052023, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2148038, 2148038, 2278733, 4589728, 4589728, 4589728, 3014949, 4589728, 4589728, 4589728, 2231772, 4589728, 5613802, 3306174, 3241373, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 170456466, 184227028, 174104663, 97530735, 97530735, 97530735, 184227028, 97530735, 97530735, 97530735, 170456466, 95323769, 80438911, 120489015, 122271579, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2231772, 2065344, 2187681, 4067999, 4067999, 4067999, 2065344, 4067999, 4067999, 4067999, 2231772, 4161354, 4967065, 3257146, 3207204, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 178658430, 178658430, 168842032, 87235138, 87235138, 87235138, 170456466, 87235138, 87235138, 87235138, 170456466, 87235138, 71947571, 119064834, 121279041, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2132645, 2132645, 2258674, 4565000, 4565000, 4565000, 2231772, 4565000, 4565000, 4565000, 2231772, 4565000, 5583855, 3297048, 3235012, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 189911237, 189911237, 170456466, 91262366, 91262366, 91262366, 189911237, 91262366, 91262366, 91262366, 170456466, 91262366, 75269045, 121295927, 123284723, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 1996646, 1996646, 2231772, 4361463, 4361463, 4361463, 1996646, 4361463, 4361463, 4361463, 2231772, 4361463, 5324576, 3234539, 3178819, 2742779, 2195858]⟩,
⟨42118,109188610000,5615955538,0,0,0,0,[105292191, 105292191, 105292191, 105292191, 105292191, 105292191, 105292191, 105292191, 165494562, 165494562, 156401455, 88127068, 88127068, 88127068, 165494562, 88127068, 88127068, 88127068, 173023614, 86011676, 127086662, 116440600, 118932735, 147771187, 177704962],[3749863, 3749863, 3749863, 3749863, 3749863, 3749863, 3749863, 3749863, 2314456, 2314456, 2465980, 4519922, 4519922, 4519922, 2314456, 4519922, 4519922, 4519922, 2200746, 4635412, 3072300, 3370571, 3300749, 2609793, 2144168]⟩,
⟨0,162764569024,0,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 146945235, 129133695, 146945235, 188972031, 188972031, 188972031, 202924353, 188972031, 188972031, 188972031, 202924353, 180153072, 155855529, 152687025, 152687059, 151242019, 180079477],[2231772, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 2231772, 2623556, 3014949, 2623556, 2007997, 2007997, 2007997, 1839373, 2007997, 2007997, 2007997, 1839373, 2114581, 2475078, 2527877, 2527876, 2551956, 2115471]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95072217, 95072217, 95072217, 178536906, 95072217, 95072217, 95072217, 186065957, 92495153, 108235762, 119033754, 121257381, 145496913, 176149052],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4171994, 4171994, 4171994, 2134114, 4171994, 4171994, 4171994, 2043120, 4299157, 3647450, 3297918, 3235619, 2655382, 2162973]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 115173298, 170456466, 146945235, 167258905, 94244889, 94244889, 94244889, 129133695, 94244889, 94244889, 94244889, 129133695, 91722821, 106673892, 118636405, 120980461, 145308480, 176020139],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3406077, 2231772, 2623556, 2285055, 4210725, 4210725, 4210725, 3014949, 4210725, 4210725, 4210725, 3014949, 4338191, 3701791, 3309051, 3243378, 2659522, 2164531]⟩,
⟨66735,120039657543,22586041813,0,0,0,0,[143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 146945235, 170456466, 170456466, 96273452, 96273452, 96273452, 203913121, 96273452, 96273452, 96273452, 202924353, 96273452, 79401961, 123295002, 125780395, 142018247, 173769177],[2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2623556, 2231772, 2231772, 4121182, 4121182, 4121182, 1831225, 4121182, 4121182, 4121182, 1839373, 4121182, 5038502, 3178531, 3108898, 2731822, 2191735]⟩]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 105921760257931297 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 105921760257931297 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 105921760257931297 ≤ 108344039094867160 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![603721531326,21519497288,8731655805,0],
![1008867332091,0,0,0],
![0,163470224893,0,0],
![0,0,0,1047381753],
![0,3623267122,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,119997748],
![0,81618870168,11794552152,1471883795],
![7287239196721,313248535383,74696130478,0],
![0,0,0,0],
![39502767798654,949774880094,35348132490,0],
![38408058643611,0,15662526017,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222597,107198839890,25179597439,507066660]
  | some i => match i.val with
    | 1 => ![379917954010,95436323747,13952204399,451680044]
    | 3 => ![375235368612,95436323747,13952204399,457173446]
    | 4 => ![375235368612,95436323747,13952204399,457173446]
    | 5 => ![943316139879,97930875560,18092156169,646183469]
    | 7 => ![1184147842607,99012612308,18714480581,623955207]
    | 9 => ![955009734597,98320731104,18316427671,637804475]
    | 10 => ![1413858824828,99556296812,19027253269,613073111]
    | 12 => ![978219304597,99196570808,18761571399,622316907]
    | 13 => ![1064393732597,102180958248,20414336759,568909187]
    | 15 => ![3169075911428,97163119118,17584618799,665462075]
    | 16 => ![4084221474597,177507772810,46579883152,518572011]
    | 17 => ![2538828434597,97933803020,18093869564,645547743]
    | 18 => ![2485190737163,97439198726,17789564607,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 131882852, 131882852, 124636542, 65709527, 65709527, 65709527, 131882852, 65709527, 65709527, 65709527, 129133695, 65560191, 54194227, 113134153, 113134169, 145831568, 177983010],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 2954538, 2954538, 3140945, 6127106, 6127106, 6127106, 2954538, 6127106, 6127106, 6127106, 3014949, 6140670, 7475964, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 155952342, 155952342, 147383532, 76469153, 76469153, 76469153, 155952342, 76469153, 76469153, 76469153, 155952342, 76469153, 63068276, 116520194, 117424274, 146902181, 178724990],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2473464, 2473464, 2616252, 5241507, 5241507, 5241507, 2473464, 5241507, 5241507, 5241507, 2473464, 5241507, 6396662, 3368341, 3343011, 2624502, 2131841]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 159570507, 159570507, 150802896, 83674505, 83674505, 83674505, 129133695, 83674505, 83674505, 83674505, 129133695, 79323996, 69010923, 117523108, 118069170, 147619134, 179215482],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2413172, 2413172, 2559273, 4774505, 4774505, 4774505, 3014949, 4774505, 4774505, 4774505, 3014949, 5043899, 5827253, 3340242, 3324943, 2612326, 2125913]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 157256246, 157256246, 148615793, 76819004, 76819004, 76819004, 146945235, 76819004, 76819004, 76819004, 157256246, 76819004, 63356817, 116881622, 117656680, 146936992, 178748806],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2451736, 2451736, 2595718, 5217290, 5217290, 5217290, 2623556, 5217290, 5217290, 5217290, 2451736, 5217290, 6367020, 3358215, 3336500, 2623737, 2131553]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 161388953, 129133695, 152521428, 85940790, 85940790, 85940790, 115173298, 85940790, 85940790, 85940790, 129133695, 80227963, 74679158, 118027160, 118393287, 148302981, 179683325],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2382870, 3014949, 2530636, 4639631, 4639631, 4639631, 3406077, 4639631, 4639631, 4639631, 3014949, 4981328, 5366268, 3326120, 3315862, 2600931, 2120258]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 159844291, 159844291, 151061637, 77513403, 77513403, 77513403, 146945235, 77513403, 77513403, 77513403, 159844291, 77513403, 63929526, 117693626, 118117969, 147006087, 178796076],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2408610, 2408610, 2554962, 5169225, 5169225, 5169225, 2623556, 5169225, 5169225, 5169225, 2408610, 5169225, 6308187, 3335465, 3323576, 2622542, 2130982]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 169453392, 169453392, 160142766, 80091622, 80091622, 80091622, 129133695, 80091622, 80091622, 80091622, 146945235, 80091622, 66055924, 118927498, 119830679, 147262627, 178971584],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2248487, 2248487, 2403636, 4990765, 4990765, 4990765, 3014949, 4990765, 4990765, 4990765, 2623556, 4990765, 6095645, 3300895, 3275591, 2618267, 2128860]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 153001541, 153001541, 144594863, 81474429, 81474429, 81474429, 153001541, 81474429, 81474429, 81474429, 153001541, 76058498, 117990048, 115808433, 116898329, 153528241, 182019026],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2522636, 2522636, 2675203, 4905438, 4905438, 4905438, 2522636, 4905438, 4905438, 4905438, 2522636, 5269931, 3327160, 3388282, 3357747, 2513859, 2092030]⟩,
⟨0,177506986930,0,0,0,0,0,[250671239, 250671239, 270813221, 270813221, 250671239, 250671239, 250671239, 202924353, 129133695, 146945235, 170456466, 170440709, 170440709, 170440709, 146945235, 170440709, 170440709, 170440709, 146945235, 159859841, 140571738, 146945219, 146945235, 156252618, 185121946],[1445925, 1445925, 1342651, 1342651, 1445925, 1445925, 1445925, 1839373, 3014949, 2623556, 2231772, 2232035, 2232035, 2232035, 2623556, 2232035, 2232035, 2232035, 2623556, 2408351, 2763608, 2623556, 2623556, 2468461, 2054529]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 155962303, 155962303, 147392945, 83051057, 83051057, 83051057, 155962303, 83051057, 83051057, 83051057, 129133695, 77530322, 102438363, 116522956, 117426050, 151652001, 181974506],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2473298, 2473298, 2616096, 4811608, 4811608, 4811608, 2473298, 4811608, 4811608, 4811608, 3014949, 5168054, 3860405, 3368263, 3342961, 2545124, 2092568]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 146945235, 129133695, 145720941, 82108937, 82108937, 82108937, 115173298, 82108937, 82108937, 82108937, 146945235, 76650828, 101114829, 116064337, 117110708, 151492323, 181865264],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2623556, 3014949, 2650459, 4867676, 4867676, 4867676, 3406077, 4867676, 4867676, 4867676, 2623556, 5228931, 3916391, 3381113, 3351796, 2547785, 2093888]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 186325517, 83711103, 83711103, 83711103, 146945235, 83711103, 83711103, 83711103, 115173298, 83711103, 69041107, 120371420, 124768773, 147622776, 179217974],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2039983, 4772326, 4772326, 4772326, 2623556, 4772326, 4772326, 4772326, 3406077, 4772326, 5824512, 3260441, 3137241, 2612266, 2125883]⟩]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 101786474892998727 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 101786474892998727 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 101786474892998727 ≤ 104208753729934590 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,160342068844,10354807927,0],
![0,0,0,0],
![0,0,0,0],
![776035718024,0,0,896597203],
![0,0,0,0],
![0,0,0,144222982],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5309137358,1294996881,0],
![0,0,0,0],
![0,71185818554,85760541919,242872366],
![7400046525708,342298513382,0,1305351548],
![41201354446202,0,0,0],
![0,684738115028,38945682399,0],
![39148176997450,239442976496,16312061874,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1719068019909,120040444272,24718261121,463477315]
  | some i => match i.val with
    | 1 => ![379918035611,110417135874,10598993238,451680121]
    | 3 => ![375235371463,110550757911,10569040675,457173444]
    | 4 => ![375235371463,110550757911,10569040675,457173444]
    | 5 => ![1391689655269,111436925522,20010929931,593294832]
    | 7 => ![1581402726269,112900890714,20923696263,554638862]
    | 9 => ![1401735781419,111668644520,20155381379,587177697]
    | 10 => ![1761091541269,113556173002,21332253036,543191919]
    | 12 => ![1416971387501,112020039252,20374454167,577900187]
    | 13 => ![1551577506489,115165806002,22309936971,516398103]
    | 15 => ![3652853177015,109420937782,18065651842,646530022]
    | 16 => ![4817425282197,170456282490,50683191881,548721521]
    | 17 => ![2887586639019,111986486906,20353552069,578785092]
    | 18 => ![2338957297269,111557919126,20086325028,590102612]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 113942884, 113942884, 151744844, 183545392],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3448886, 3448886, 2543577, 2073582]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113911845, 113911845, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113911845, 113911845, 151730904, 183535855],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 170456466, 166844646, 86478740, 86478740, 86478740, 176544917, 86478740, 86478740, 86478740, 170456466, 86478740, 71323728, 119039537, 119039537, 153290661, 184602939],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2231772, 2291958, 4607616, 4607616, 4607616, 2158188, 4607616, 4607616, 4607616, 2231772, 4607616, 5633548, 3297756, 3297756, 2517818, 2060801]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 181851698, 181851698, 171859846, 92154694, 92154694, 92154694, 181851698, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 120469327, 120469327, 153855435, 184989320],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2094052, 2094052, 2214811, 4316364, 4316364, 4316364, 2094052, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 3257698, 3257698, 2508407, 2056131]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 170456466, 177384751, 167638336, 86779306, 86779306, 86779306, 146945235, 86779306, 86779306, 86779306, 129133695, 86779306, 71571621, 119265811, 119265811, 153320569, 184623399],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2231772, 2148038, 2278733, 4589728, 4589728, 4589728, 2623556, 4589728, 4589728, 4589728, 3014949, 4589728, 5613802, 3291417, 3291417, 2517319, 2060554]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 184227028, 184227028, 174104663, 97530735, 97530735, 97530735, 170456466, 97530735, 97530735, 97530735, 191756079, 95323769, 80438911, 121109305, 121109305, 154390366, 185355285],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2065344, 2065344, 2187681, 4067999, 4067999, 4067999, 2231772, 4067999, 4067999, 4067999, 1974350, 4161354, 4967065, 3239768, 3239768, 2499493, 2051709]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 170456466, 178658430, 168842032, 87235138, 87235138, 87235138, 178658430, 87235138, 87235138, 87235138, 186187481, 87235138, 71947571, 119608975, 119608975, 153365925, 184654429],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2231772, 2132645, 2258674, 4565000, 4565000, 4565000, 2132645, 4565000, 4565000, 4565000, 2041651, 4565000, 5583855, 3281803, 3281803, 2516564, 2060179]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 189911237, 170456466, 179476553, 91262366, 91262366, 91262366, 170456466, 91262366, 91262366, 91262366, 170456466, 91262366, 75269045, 121887609, 122681390, 153766646, 184928576],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 1996646, 2231772, 2122757, 4361463, 4361463, 4361463, 2231772, 4361463, 4361463, 4361463, 2231772, 4361463, 5324576, 3217962, 3195723, 2509886, 2056866]⟩,
⟨42118,109420114531,5565736606,0,0,0,0,[105032789, 105032789, 105032789, 105032789, 105032789, 105032789, 105032789, 105032789, 165235160, 165235160, 156156305, 87988935, 87988935, 87988935, 165235160, 87988935, 87988935, 87988935, 172764212, 85882725, 127119110, 117070533, 117070533, 160022118, 189208160],[3758889, 3758889, 3758889, 3758889, 3758889, 3758889, 3758889, 3758889, 2318778, 2318778, 2470066, 4526903, 4526903, 4526903, 2318778, 4526903, 4526903, 4526903, 2203881, 4643086, 3071391, 3352922, 3352922, 2405647, 2005144]⟩,
⟨0,170455493590,0,0,0,0,0,[250671239, 250671239, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 146945235, 170456466, 129133695, 188972031, 188972031, 188972031, 202924353, 188972031, 188972031, 188972031, 202924353, 180153072, 146945235, 153464717, 153464717, 163489035, 191579997],[1445925, 1445925, 2231772, 1839373, 1839373, 1839373, 2231772, 1839373, 2623556, 2231772, 3014949, 2007997, 2007997, 2007997, 1839373, 2007997, 2007997, 2007997, 1839373, 2114581, 2623556, 2514917, 2514917, 2347875, 1976478]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95072217, 95072217, 95072217, 178536906, 95072217, 95072217, 95072217, 170456466, 92495153, 108235762, 119576233, 119576233, 157743929, 187649572],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4171994, 4171994, 4171994, 2134114, 4171994, 4171994, 4171994, 2231772, 4299157, 3647450, 3282720, 3282720, 2443610, 2023980]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 115173298, 129133695, 146945235, 129133695, 94244889, 94244889, 94244889, 129133695, 94244889, 94244889, 94244889, 146945235, 91722821, 94698049, 119157639, 119157639, 156110666, 186532201],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3406077, 3014949, 2623556, 3014949, 4210725, 4210725, 4210725, 3014949, 4210725, 4210725, 4210725, 2623556, 4338191, 4187822, 3294448, 3294448, 2470826, 2037485]⟩,
⟨66735,120039657543,22586041813,0,0,0,0,[143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 143710749, 146945235, 146945235, 151564967, 96273452, 96273452, 96273452, 202924353, 96273452, 96273452, 96273452, 202924353, 96273452, 79401961, 123841125, 126558053, 154265263, 185269697],[2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2694631, 2623556, 2623556, 2546574, 4121182, 4121182, 4121182, 1839373, 4121182, 4121182, 4121182, 1839373, 4121182, 5038502, 3163230, 3087110, 2501577, 2052743]⟩]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 109593175160240340 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 109593175160240340 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 109593175160240340 ≤ 112015453997176203 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![203768529988,0,0,616636581],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![603721531326,21519497288,8731655805,0],
![1008867332091,0,0,0],
![0,163470224893,0,0],
![0,0,0,1047381753],
![0,3623267122,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,119997748],
![0,81618870168,11794552152,1455317195],
![7574981090332,320387136704,75446605212,0],
![391160563640,0,0,0],
![40810193882563,927704082156,40303969096,0],
![39148176997450,0,14953775177,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1185371222598,107198839890,25179597784,507067105]
  | some i => match i.val with
    | 1 => ![379917954010,95436492389,13952204051,451680044]
    | 3 => ![375235368612,95436492389,13952204051,457173446]
    | 4 => ![375235368612,95436492389,13952204051,457173446]
    | 5 => ![943316139879,97930859511,18092156169,646183469]
    | 7 => ![1184147842607,99012624735,18714480581,623955207]
    | 9 => ![955009734598,98320748617,18316427671,637804475]
    | 10 => ![1413858824828,99556316787,19027253251,613073111]
    | 12 => ![978219304598,99196538317,18761571387,622316907]
    | 13 => ![1064393732598,102180958248,20414337074,568909187]
    | 15 => ![3169075911428,97163166947,17584618515,665462075]
    | 16 => ![4084748317598,177486942636,46573542599,518572011]
    | 17 => ![2538828434598,97933880967,18093869451,645547743]
    | 18 => ![2485190737163,97439192895,17789564607,656792931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95435322733,13951195966,127574842,3058623,88188923,4516796,[65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 65085460, 131882852, 131882852, 124636542, 65709527, 65709527, 65709527, 131882852, 65709527, 65709527, 65709527, 129133695, 65560191, 54194227, 113911845, 113911845, 151744844, 183535855],[6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 6189439, 2954538, 2954538, 3140945, 6127106, 6127106, 6127106, 2954538, 6127106, 6127106, 6127106, 3014949, 6140670, 7475964, 3449966, 3449966, 2543577, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113911845, 113911845, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,95435322733,13951195966,126002473,3102676,87101988,4571730,[64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 64563324, 131882852, 131882852, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113911845, 113911845, 151730904, 183535855],[6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 6243077, 2954538, 2954538, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,97930040404,14281465774,0,0,0,0,[105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 105186901, 155952342, 155952342, 147383532, 76469153, 76469153, 76469153, 155952342, 76469153, 76469153, 76469153, 155952342, 76469153, 63068276, 117064071, 117064071, 152815457, 184277835],[3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 3753527, 2473464, 2473464, 2616252, 5241507, 5241507, 5241507, 2473464, 5241507, 5241507, 5241507, 2473464, 5241507, 6396662, 3353103, 3353103, 2525736, 2064730]⟩,
⟨50434,99011808151,13301402721,0,0,0,0,[108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 108805066, 159570507, 159570507, 150802896, 83674505, 83674505, 83674505, 129133695, 83674505, 83674505, 83674505, 129133695, 79323996, 69010923, 118120608, 118120608, 153532410, 184768327],[3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 3627642, 2413172, 2413172, 2559273, 4774505, 4774505, 4774505, 3014949, 4774505, 4774505, 4774505, 3014949, 5043899, 5827253, 3323502, 3323502, 2513789, 2058802]⟩,
⟨53259,98319884784,15536865713,0,0,0,0,[106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 106490805, 157256246, 157256246, 148615793, 76819004, 76819004, 76819004, 146945235, 76819004, 76819004, 76819004, 157256246, 76819004, 63356817, 117444823, 117444823, 152850268, 184301651],[3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 3708161, 2451736, 2451736, 2595718, 5217290, 5217290, 5217290, 2623556, 5217290, 5217290, 5217290, 2451736, 5217290, 6367020, 3342436, 3342436, 2525156, 2064442]⟩,
⟨49792,99555491547,13417846179,0,0,0,0,[110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 110623512, 161388953, 129133695, 152521428, 85940790, 85940790, 85940790, 115173298, 85940790, 85940790, 85940790, 129133695, 80227963, 74679158, 118651611, 118651611, 154216257, 185236170],[3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 3564374, 2382870, 3014949, 2530636, 4639631, 4639631, 4639631, 3406077, 4639631, 4639631, 4639631, 3014949, 4981328, 5366268, 3308625, 3308625, 2502394, 2053148]⟩,
⟨56174,99195733186,18760519666,0,0,0,0,[109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 109078850, 159844291, 159844291, 151061637, 77513403, 77513403, 77513403, 146945235, 77513403, 77513403, 77513403, 159844291, 77513403, 63929526, 118300244, 118300244, 152919363, 184348921],[3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 3618117, 2408610, 2408610, 2554962, 5169225, 5169225, 5169225, 2623556, 5169225, 5169225, 5169225, 2408610, 5169225, 6308187, 3318469, 3318469, 2524005, 2063871]⟩,
⟨60565,102180171960,20333969474,0,0,0,0,[118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 118687951, 169453392, 169453392, 160142766, 80091622, 80091622, 80091622, 129133695, 80091622, 80091622, 80091622, 146945235, 80091622, 66055924, 119573158, 120608356, 153175903, 184524429],[3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 3307607, 2248487, 2248487, 2403636, 4990765, 4990765, 4990765, 3014949, 4990765, 4990765, 4990765, 2623556, 4990765, 6095645, 3282806, 3253803, 2519730, 2061750]⟩,
⟨42118,97162316544,8224749459,0,0,0,0,[102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 102236100, 153001541, 153001541, 144594863, 81474429, 81474429, 81474429, 153001541, 81474429, 81474429, 81474429, 153001541, 76058498, 117990048, 116314253, 116314253, 159441517, 187571871],[3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 3868961, 2522636, 2522636, 2675203, 4905438, 4905438, 4905438, 2522636, 4905438, 4905438, 4905438, 2522636, 5269931, 3327160, 3374111, 3374111, 2415322, 2024919]⟩,
⟨0,177486157314,0,0,0,0,0,[250671239, 250671239, 270776355, 270776355, 250671239, 250671239, 250671239, 202924353, 129133695, 146945235, 170456466, 170456466, 170456466, 170456466, 146945235, 170456466, 170456466, 170456466, 146945235, 159841515, 140584733, 147716341, 147716341, 162167462, 190675864],[1445925, 1445925, 1342840, 1342840, 1445925, 1445925, 1445925, 1839373, 3014949, 2623556, 2231772, 2231772, 2231772, 2231772, 2623556, 2231772, 2231772, 2231772, 2623556, 2408656, 2763322, 2610707, 2610707, 2369897, 1987405]⟩,
⟨46734,97933018568,11427894190,0,0,0,0,[105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 105196862, 155962303, 155962303, 147392945, 83051057, 83051057, 83051057, 155962303, 83051057, 83051057, 83051057, 129133695, 77530322, 102438363, 117066980, 117066980, 157565277, 187527351],[3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 3753180, 2473298, 2473298, 2616096, 4811608, 4811608, 4811608, 2473298, 4811608, 4811608, 4811608, 3014949, 5168054, 3860405, 3353022, 3353022, 2446587, 2025457]⟩,
⟨44896,97438341383,10375105511,0,0,0,0,[103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 103427648, 146945235, 129133695, 145720941, 82108937, 82108937, 82108937, 115173298, 82108937, 82108937, 82108937, 146945235, 76650828, 101114829, 116583840, 116583840, 157405599, 187418109],[3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 3818559, 2623556, 3014949, 2650459, 4867676, 4867676, 4867676, 3406077, 4867676, 4867676, 4867676, 2623556, 5228931, 3916391, 3366558, 3366558, 2449248, 2026778]⟩,
⟨66735,107198053529,25178486512,0,0,0,0,[132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 132177861, 186325517, 83711103, 83711103, 83711103, 146945235, 83711103, 83711103, 83711103, 115173298, 83711103, 69041107, 120984172, 125546450, 153536052, 184770819],[2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2948056, 2039983, 4772326, 4772326, 4772326, 2623556, 4772326, 4772326, 4772326, 3406077, 4772326, 5824512, 3243274, 3115452, 2513729, 2058772]⟩]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 103600261284515564 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 103600261284515564 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 103600261284515564 ≤ 106022540121451427 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1360799320508,24171707812,10606281486,0],
![0,442910487,0,0],
![0,0,0,0],
![0,118148014372,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11271238310,0,258555147],
![0,0,0,0],
![0,59083200869,8630390430,119180025],
![7253948149420,358617337792,77013295344,1328940757],
![41201354446202,0,0,0],
![0,681008726362,55257744272,0],
![39148176997450,239442976496,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425420,126403608596,24412618378,471245680]
  | some i => match i.val with
    | 1 => ![379918035611,113882774037,9823266001,451680263]
    | 3 => ![375235368612,114009598771,9794834143,457173444]
    | 4 => ![375235368612,114009587457,9794834143,457173444]
    | 5 => ![1826965633568,121996652230,21647719522,544827895]
    | 7 => ![1962443050780,123679672425,22808244342,505448239]
    | 9 => ![1833410278390,122087356428,21724081324,542795605]
    | 10 => ![2088561803920,124512055795,23298508662,494675191]
    | 12 => ![1835623589380,122118457964,21750306734,542097910]
    | 13 => ![2019322805348,125579045805,23926958968,484169925]
    | 15 => ![3491641414330,119584618972,19438252444,599376450]
    | 16 => ![4745962750278,174149174940,48407758328,383865567]
    | 17 => ![2723486940420,122784770365,22281150503,517030719]
    | 18 => ![2658945116564,122469186210,22045551910,523208035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 113941308, 113941308, 151744844, 183545392],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3448941, 3448941, 2543577, 2073582]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75153434, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5332579, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 187523176, 187523176, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 170456466, 93219558, 78659747, 121786291, 122124407, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2025508, 2025508, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 2231772, 4262545, 5089877, 3220801, 3211328, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 170456466, 183596215, 99426825, 99426825, 99426825, 194270413, 99426825, 99426825, 99426825, 129133695, 96573676, 82002719, 123366422, 123376295, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 2231772, 2072968, 3987794, 3987794, 3987794, 1943962, 3987794, 3987794, 3987794, 3014949, 4108482, 4873998, 3176530, 3176254, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 170456466, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 170456466, 93440257, 78818770, 121861457, 122212996, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2231772, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2231772, 4251391, 5078870, 3218695, 3208846, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 197120787, 97990625, 85114766, 123884341, 123884341, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 1909514, 4048545, 4688790, 3162020, 3162020, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 188119613, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 121887271, 122243421, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2018300, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 3217972, 3207993, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 200774566, 99806955, 83406259, 124029837, 124535585, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 1865355, 3971714, 4790469, 3157943, 3143774, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 174677437, 174677437, 165079776, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 119736481, 119768674, 119768674, 158696505, 188301262],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2180758, 2180758, 2321368, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 3278230, 3277328, 3277328, 2427736, 2016104]⟩,
⟨0,174148384155,0,0,0,0,0,[202924353, 202924353, 202924353, 250671239, 202924353, 250671239, 202924353, 170456466, 250671239, 202924353, 202924353, 182705901, 182705901, 182705901, 250671239, 182705901, 182705901, 182705901, 202924353, 170560711, 150687510, 149904289, 149904289, 162430604, 190855888],[1839373, 1839373, 1839373, 1445925, 1839373, 1445925, 1839373, 2231772, 1445925, 1839373, 1839373, 2083728, 2083728, 2083728, 1445925, 2083728, 2083728, 2083728, 1839373, 2230512, 2561196, 2574247, 2574247, 2365513, 1985230]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 170456466, 95050283, 100781870, 122830084, 122830084, 156409718, 186736793],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 2231772, 4172922, 3930475, 3191557, 3191557, 2465843, 2035012]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 179405597, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 129133695, 94369363, 99189271, 122585940, 122585940, 156217578, 186605343],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2123615, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 3014949, 4204434, 3997842, 3198397, 3198397, 2469045, 2036601]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 170456466, 203598168, 192411456, 102354879, 102354879, 102354879, 170456466, 102354879, 102354879, 102354879, 203598168, 101210595, 84417645, 124507891, 125038859, 154435449, 185386128],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2231772, 1833821, 1966429, 3863937, 3863937, 3863937, 2231772, 3863937, 3863937, 3863937, 1833821, 3912340, 4730278, 3144550, 3129674, 2498741, 2051336]⟩]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 112211611636347850 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 112211611636347850 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 112211611636347850 ≤ 114549745415455861 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1360799320508,24171707812,10606281486,0],
![0,442910487,0,0],
![0,0,0,0],
![0,118148014372,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11271238310,0,258555147],
![0,0,0,0],
![0,59083200869,8630390430,119180025],
![6966206255809,351528832764,76262820610,1349966737],
![39502767798654,0,0,0],
![0,702924502439,51010658506,0],
![38408058643610,239547902064,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2060310425419,126403608596,24412618204,470193571]
  | some i => match i.val with
    | 1 => ![379918035610,113882893144,9823266256,451680263]
    | 3 => ![375235368612,114009587457,9794834461,457173444]
    | 4 => ![375235368612,114009587457,9794834461,457173444]
    | 5 => ![1826965646331,121996596998,21647719522,539862410]
    | 7 => ![1962443050779,123679672425,22808244558,505448239]
    | 9 => ![1833410278389,122087294478,21724081533,537782835]
    | 10 => ![2088561803919,124512055795,23298508948,494675191]
    | 12 => ![1835623589379,122118443129,21750306734,537068735]
    | 13 => ![2019322818411,125579045805,23926958714,480865483]
    | 15 => ![3491641414329,119584600529,19438252783,598773719]
    | 16 => ![4745962750278,174149174940,48407758328,383865567]
    | 17 => ![2723486940419,122784770365,22281150503,517030719]
    | 18 => ![2658945116564,122469220284,22045551983,523208440]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 113163616, 113163632, 145831568, 177992547],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3475998, 3475998, 2648028, 2140693]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 187523176, 187523176, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 170456466, 93219558, 78659747, 121192246, 121396002, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2025508, 2025508, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 2231772, 4262545, 5089877, 3237444, 3231735, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 170456466, 183596215, 99426825, 99426825, 99426825, 194270413, 99426825, 99426825, 99426825, 129133695, 96573676, 82002719, 122598603, 122598619, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 2231772, 2072968, 3987794, 3987794, 3987794, 1943962, 3987794, 3987794, 3987794, 3014949, 4108482, 4873998, 3198042, 3198042, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 170456466, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 170456466, 93440257, 78818770, 121269165, 121475134, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2231772, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2231772, 4251391, 5078870, 3235289, 3229518, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 197120787, 97990625, 85114766, 123106649, 123106665, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 1909514, 4048545, 4688790, 3183808, 3183808, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 188119613, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 121295581, 121502310, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2018300, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 3234549, 3228757, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 200774566, 99806955, 83406259, 123488116, 123757908, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 1865355, 3971714, 4790469, 3173121, 3165562, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 174677437, 174677437, 165079776, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 119736481, 119106384, 119106399, 152783229, 182748417],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2180758, 2180758, 2321368, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 3278230, 3295884, 3295883, 2526273, 2083214]⟩,
⟨0,174148384155,0,0,0,0,0,[202924353, 202924353, 202924353, 250671239, 202924353, 250671239, 202924353, 170456466, 250671239, 202924353, 202924353, 182705901, 182705901, 182705901, 250671239, 182705901, 182705901, 182705901, 202924353, 170560711, 150687510, 149126597, 149126612, 156517328, 185303043],[1839373, 1839373, 1839373, 1445925, 1839373, 1445925, 1839373, 2231772, 1445925, 1839373, 1839373, 2083728, 2083728, 2083728, 1445925, 2083728, 2083728, 2083728, 1839373, 2230512, 2561196, 2587206, 2587206, 2464050, 2052340]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 170456466, 95050283, 100781870, 122052392, 122052407, 150496442, 181183948],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 2231772, 4172922, 3930475, 3213345, 3213345, 2564380, 2102122]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 179405597, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 129133695, 94369363, 99189271, 121808248, 121808264, 150304302, 181052498],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2123615, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 3014949, 4204434, 3997842, 3220186, 3220185, 2567582, 2103711]⟩,
⟨58839,126402814896,15723780925,0,0,0,0,[141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 141933741, 170456466, 203598168, 192411456, 102354879, 102354879, 102354879, 170456466, 102354879, 102354879, 102354879, 203598168, 101210595, 84417645, 123977319, 124261182, 148522173, 179833283],[2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2733679, 2231772, 1833821, 1966429, 3863937, 3863937, 3863937, 2231772, 3863937, 3863937, 3863937, 1833821, 3912340, 4730278, 3159415, 3151462, 2597278, 2118446]⟩]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 110405993365371937 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 110405993365371937 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 110405993365371937 ≤ 112744127144479948 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1360799320508,24171707812,10606281486,0],
![0,0,0,0],
![0,0,0,0],
![0,118590924858,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258555147],
![0,11271238310,0,0],
![0,59083200869,84893211040,119180025],
![6966206255809,351528832764,0,1349966737],
![39502767798654,0,0,0],
![0,942472404502,31539805501,0],
![38408058643610,0,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896429944,123719668398,22831799243,507615970]
  | some i => match i.val with
    | 1 => ![379918035610,113882893146,9823266256,451680263]
    | 3 => ![375235368612,114009587458,9794834461,457173444]
    | 4 => ![375235368612,114009587458,9794834461,457173444]
    | 5 => ![1826965646331,121996596998,21647719522,539862410]
    | 7 => ![1962443050779,123679672425,22808244558,505448239]
    | 9 => ![1833410278389,122087294478,21724081533,537782835]
    | 10 => ![2088561803919,124512055795,23298508948,494675191]
    | 12 => ![1835623589379,122118443129,21750306734,537068735]
    | 13 => ![2019322818411,125579045805,23926958714,480865483]
    | 15 => ![2904233917779,119584600529,19438252783,598773719]
    | 16 => ![4043134875156,169864875496,41615830241,406183307]
    | 17 => ![2226449618264,122784770365,22281150503,517030719]
    | 18 => ![2169438857244,122469220285,22045551983,523208440]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 113163616, 113163632, 145831568, 177992547],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3475998, 3475998, 2648028, 2140693]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 187523176, 187523176, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 170456466, 93219558, 78659747, 121192246, 121396002, 147827509, 179358039],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2025508, 2025508, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 2231772, 4262545, 5089877, 3237444, 3231735, 2608854, 2124190]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 194270413, 183596215, 99426825, 99426825, 99426825, 194270413, 99426825, 99426825, 99426825, 146945235, 96573676, 82002719, 122598603, 122598619, 148230824, 179633960],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 1943962, 2072968, 3987794, 3987794, 3987794, 1943962, 3987794, 3987794, 3987794, 2623556, 4108482, 4873998, 3198042, 3198042, 2602133, 2120855]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 170456466, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 170456466, 93440257, 78818770, 121269165, 121475134, 147846695, 179371164],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2231772, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2231772, 4251391, 5078870, 3235289, 3229518, 2608534, 2124031]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 146945235, 97990625, 85114766, 123106649, 123106665, 148606278, 179890821],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 2623556, 4048545, 4688790, 3183808, 3183808, 2595877, 2117751]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 170456466, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 121295581, 121502310, 147853284, 179375672],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2231772, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 3234549, 3228757, 2608425, 2123977]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 200774566, 99806955, 83406259, 123488116, 123757908, 148400154, 179749805],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 1865355, 3971714, 4790469, 3173121, 3165562, 2599312, 2119455]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 170456466, 170456466, 165079776, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 105241896, 119106384, 119106399, 151034524, 181552068],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2231772, 2231772, 2321368, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 3751613, 3295884, 3295883, 2555413, 2097673]⟩,
⟨0,169864093940,0,0,0,0,0,[241952415, 202924353, 241952415, 202924353, 170456466, 241952415, 202924353, 202924353, 170456466, 250671239, 170456466, 161678260, 161678260, 161678260, 250671239, 161678260, 161678260, 161678260, 250671239, 150930861, 133344868, 142088329, 142088345, 154425018, 183871622],[1517770, 1839373, 1517770, 1839373, 2231772, 1517770, 1839373, 1839373, 2231772, 1445925, 2231772, 2378049, 2378049, 2378049, 1445925, 2378049, 2378049, 2378049, 1445925, 2557141, 2922412, 2730282, 2730282, 2498915, 2069640]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 191205913, 95050283, 88517221, 122052392, 122052407, 149016768, 180171652],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 1980999, 4172922, 4500203, 3213345, 3213345, 2589037, 2114357]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 170456466, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 170456466, 94369363, 87110451, 121808248, 121808264, 148847048, 177983010],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2231772, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 2231772, 4204434, 4571302, 3220186, 3220185, 2591865, 2140808]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 194407360, 194407360, 183725637, 98363323, 98363323, 98363323, 194407360, 98363323, 98363323, 98363323, 194407360, 96641754, 81125591, 122384965, 122623028, 148125002, 179561564],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 1942307, 1942307, 2071404, 4032780, 4032780, 4032780, 1942307, 4032780, 4032780, 4032780, 1942307, 4105603, 4926198, 3204028, 3197358, 2603897, 2121730]⟩]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 108018451086503576 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 108018451086503576 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 108018451086503576 ≤ 110294094159038319 := by decide +kernel
end pk2_21_17_0_0_v

namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1360799320508,24171707812,10606281486,0],
![0,0,0,0],
![0,0,0,0],
![0,118590924858,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258555147],
![0,11271238310,0,0],
![0,410612033633,84893211040,119180025],
![6966206255809,0,0,1349966737],
![0,0,0,0],
![37375201195254,727976475778,45657751006,0],
![37615316822010,230489865619,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896429944,123719668398,22831799412,507615970]
  | some i => match i.val with
    | 1 => ![379918035610,113882812876,9823266001,451680263]
    | 3 => ![375235368612,114009576172,9794834143,457173444]
    | 4 => ![375235368612,114009576172,9794834143,457173444]
    | 5 => ![1826965646331,121996596998,21647719522,539862410]
    | 7 => ![1962443050779,123679672425,22808244727,505448239]
    | 9 => ![1833410278389,122087294478,21724081702,537782835]
    | 10 => ![2088561803919,124512055795,23298508662,494675191]
    | 12 => ![1835623589379,122118443129,21750306734,537068735]
    | 13 => ![2019322818411,125579045805,23926958714,480865483]
    | 15 => ![2904233917779,119584600529,19438252783,598773719]
    | 16 => ![4043134875156,150902661055,41615830317,383865567]
    | 17 => ![2226449618264,122784770365,22281150503,517030719]
    | 18 => ![2169438857244,122469220285,22045552152,523208440]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 113163616, 113163650, 139497828, 172044872],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3475998, 3475997, 2787206, 2212575]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134187, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134187, 139483888, 172035335],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 170456466, 170456466, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 170456466, 93219558, 78659747, 121192246, 121396021, 141493769, 173410364],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2231772, 2231772, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 2231772, 4262545, 5089877, 3237444, 3231735, 2743347, 2196072]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 194270413, 194270413, 183596215, 99426825, 99426825, 99426825, 194270413, 99426825, 99426825, 99426825, 194270413, 96573676, 82002719, 122598603, 122598638, 141897084, 173686285],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 1943962, 1943962, 2072968, 3987794, 3987794, 3987794, 1943962, 3987794, 3987794, 3987794, 1943962, 4108482, 4873998, 3198042, 3198041, 2734485, 2192737]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 177639275, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 170456466, 93440257, 78818770, 121269165, 121475153, 141512955, 173423489],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2144962, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2231772, 4251391, 5078870, 3235289, 3229518, 2742926, 2195913]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 197120787, 97990625, 85114766, 123106649, 123106683, 142272538, 173943146],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 1909514, 4048545, 4688790, 3183808, 3183807, 2726234, 2189633]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 188119613, 95632563, 95632563, 95632563, 170456466, 93516053, 78873384, 121295581, 121502329, 141519544, 173427997],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2018300, 4148292, 4148292, 4148292, 2231772, 4247560, 5075090, 3234549, 3228756, 2742781, 2195859]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 170456466, 101128593, 101128593, 101128593, 170456466, 99806955, 83406259, 123488116, 123757927, 142066414, 173802130],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 2231772, 3915809, 3915809, 3915809, 2231772, 3971714, 4790469, 3173121, 3165561, 2730764, 2191337]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 174677437, 174677437, 165079776, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 105241896, 119106384, 119106418, 144700784, 175604393],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2180758, 2180758, 2321368, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 3751613, 3295884, 3295883, 2672876, 2169555]⟩,
⟨0,150901855312,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 250671239, 202924353, 202924353, 161678260, 161678260, 161678260, 250671239, 161678260, 161678260, 161678260, 170456466, 150930861, 133344868, 142088329, 142088364, 148091278, 177923947],[1839373, 1839373, 1839373, 2231772, 1839373, 2231772, 2231772, 1839373, 1445925, 1839373, 1839373, 2378049, 2378049, 2378049, 1445925, 2378049, 2378049, 2378049, 2231772, 2557141, 2922412, 2730282, 2730281, 2604459, 2141522]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 191205913, 95050283, 88517221, 122052392, 122052426, 142683028, 174223977],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 1980999, 4172922, 4500203, 3213345, 3213344, 2717214, 2186239]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 179405597, 101089163, 101089163, 101089163, 115173298, 101089163, 101089163, 101089163, 146945235, 94369363, 87110451, 121808248, 121808283, 142513308, 174107865],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2123615, 3917477, 3917477, 3917477, 3406077, 3917477, 3917477, 3917477, 2623556, 4204434, 4571302, 3220186, 3220185, 2720944, 2187642]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 170456466, 194407360, 183725637, 98363323, 98363323, 98363323, 170456466, 98363323, 98363323, 98363323, 194407360, 96641754, 81125591, 122384965, 122623047, 141791262, 173613889],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2231772, 1942307, 2071404, 4032780, 4032780, 4032780, 2231772, 4032780, 4032780, 4032780, 1942307, 4105603, 4926198, 3204028, 3197357, 2736810, 2193612]⟩]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 106159818262712481 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 106159818262712481 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 106159818262712481 ≤ 108435461335247224 := by decide +kernel
end pk2_21_17_16_0_v

namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![776591013809,7664878999,3880215847,411736241],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1360799320508,24171707812,10606281486,0],
![0,0,0,0],
![0,0,0,0],
![0,118590924858,0,856573532],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258555147],
![0,11271238310,0,0],
![0,59083200869,85643685774,119180025],
![7253948149420,358617337792,0,1328940757],
![41201354446202,0,0,0],
![0,920451702858,36495642107,0],
![39148176997450,0,18762102165,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1926896444874,123719668398,22831799168,513315820]
  | some i => match i.val with
    | 1 => ![379918035611,113882574326,9823266001,451680263]
    | 3 => ![375235368612,114009587458,9794834143,457173444]
    | 4 => ![375235368612,114009587458,9794834143,457173444]
    | 5 => ![1826965633568,121996652231,21647719522,544827895]
    | 7 => ![1962443050780,123679672425,22808244342,505448239]
    | 9 => ![1833410278390,122087356429,21724081324,542795605]
    | 10 => ![2088561803920,124512055795,23298508662,494675191]
    | 12 => ![1835623589380,122118457965,21750306734,542097910]
    | 13 => ![2019322805348,125579045805,23926958968,484169925]
    | 15 => ![2904233917780,119584618973,19438252444,599376450]
    | 16 => ![4043134875156,169864875496,41615830241,406183307]
    | 17 => ![2226449618264,122784770365,22281150503,517030719]
    | 18 => ![2169438857244,122469186211,22045551910,523208035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 79671320, 141335747, 141335747, 133570047, 75262320, 75262320, 75262320, 141335747, 75262320, 75262320, 75262320, 141335747, 70259334, 62115881, 113941308, 113941308, 151744844, 183545392],[5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 5019858, 2746820, 2746820, 2917464, 5325042, 5325042, 5325042, 2746820, 5325042, 5325042, 5325042, 2746820, 5718334, 6494500, 3448941, 3448941, 2543577, 2073582]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,114008786580,9793826028,126002473,3102676,87101988,4571730,[79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 79348744, 141170446, 141170446, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 5042186, 2750452, 2750452, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,121995805615,9021885088,0,0,0,0,[125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 125858749, 187523176, 187523176, 177219705, 95373531, 95373531, 95373531, 187523176, 95373531, 95373531, 95373531, 170456466, 93219558, 78659747, 121786291, 122124407, 153740785, 184910884],[3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 3106703, 2025508, 2025508, 2150033, 4159249, 4159249, 4159249, 2025508, 4159249, 4159249, 4159249, 2231772, 4262545, 5089877, 3220801, 3211328, 2510317, 2057079]⟩,
⟨50434,123678887238,7886586391,0,0,0,0,[132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 132605986, 170456466, 194270413, 183596215, 99426825, 99426825, 99426825, 194270413, 99426825, 99426825, 99426825, 146945235, 96573676, 82002719, 123366422, 123376295, 154144100, 185186805],[2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2938648, 2231772, 1943962, 2072968, 3987794, 3987794, 3987794, 1943962, 3987794, 3987794, 3987794, 2623556, 4108482, 4873998, 3176530, 3176254, 2503596, 2053745]⟩,
⟨53259,122086509916,10343873381,0,0,0,0,[126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 126302713, 187967140, 187967140, 170456466, 95566344, 95566344, 95566344, 187967140, 95566344, 95566344, 95566344, 170456466, 93440257, 78818770, 121861457, 122212996, 153759971, 184924009],[3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 3094264, 2020142, 2020142, 2231772, 4151093, 4151093, 4151093, 2020142, 4151093, 4151093, 4151093, 2231772, 4251391, 5078870, 3218695, 3208846, 2509997, 2056921]⟩,
⟨49792,124511264651,8082655783,0,0,0,0,[135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 135456360, 197120787, 197120787, 186289975, 103200126, 103200126, 103200126, 197120787, 103200126, 103200126, 103200126, 146945235, 97990625, 85114766, 123884341, 123884341, 154519554, 185443666],[2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 2876014, 1909514, 1909514, 2040412, 3828183, 3828183, 3828183, 1909514, 3828183, 3828183, 3828183, 2623556, 4048545, 4688790, 3162020, 3162020, 2497340, 2050640]⟩,
⟨56174,122117660994,14014946480,0,0,0,0,[126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 126455186, 188119613, 188119613, 177783371, 95632563, 95632563, 95632563, 170456466, 95632563, 95632563, 95632563, 188119613, 93516053, 78873384, 121887271, 122243421, 153766560, 184928517],[3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 3089992, 2018300, 2018300, 2143221, 4148292, 4148292, 4148292, 2231772, 4148292, 4148292, 4148292, 2018300, 4247560, 5075090, 3217972, 3207993, 2509888, 2056866]⟩,
⟨60565,125578255548,15326071461,0,0,0,0,[139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 139110139, 200774566, 200774566, 189742997, 101128593, 101128593, 101128593, 200774566, 101128593, 101128593, 101128593, 200774566, 99806955, 83406259, 124029837, 124535585, 154313430, 185302650],[2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 2795725, 1865355, 1865355, 1998680, 3915809, 3915809, 3915809, 1865355, 3915809, 3915809, 3915809, 1865355, 3971714, 4790469, 3157943, 3143774, 2500775, 2052345]⟩,
⟨40914,119583816452,3363896882,0,0,0,0,[113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 113013010, 170456466, 170456466, 165079776, 93017028, 93017028, 93017028, 174677437, 93017028, 93017028, 93017028, 174677437, 86833815, 105241896, 119768674, 119768674, 156947800, 187104913],[3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 3481238, 2231772, 2231772, 2321368, 4272781, 4272781, 4272781, 2180758, 4272781, 4272781, 4272781, 2180758, 4586484, 3751613, 3277328, 3277328, 2456876, 2030563]⟩,
⟨0,169864093940,0,0,0,0,0,[241952415, 202924353, 241952415, 202924353, 170456466, 241952415, 202924353, 202924353, 170456466, 250671239, 170456466, 161678260, 161678260, 161678260, 250671239, 161678260, 161678260, 161678260, 250671239, 150930861, 133344868, 142866021, 142866021, 160338294, 189424467],[1517770, 1839373, 1517770, 1839373, 2231772, 1517770, 1839373, 1839373, 2231772, 1445925, 2231772, 2378049, 2378049, 2378049, 1445925, 2378049, 2378049, 2378049, 1445925, 2557141, 2922412, 2713193, 2713193, 2400378, 2002529]⟩,
⟨46734,122783979910,6071126063,0,0,0,0,[129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 129541486, 191205913, 191205913, 180700094, 101818570, 101818570, 101818570, 191205913, 101818570, 101818570, 101818570, 191205913, 95050283, 88517221, 122830084, 122830084, 154930044, 185724497],[3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 3005988, 1980999, 1980999, 2107970, 3886623, 3886623, 3886623, 1980999, 3886623, 3886623, 3886623, 1980999, 4172922, 4500203, 3191557, 3191557, 2490500, 2047246]⟩,
⟨44896,122468360019,5005926374,0,0,0,0,[128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 128171728, 189836155, 189836155, 170456466, 101089163, 101089163, 101089163, 146945235, 101089163, 101089163, 101089163, 170456466, 94369363, 87110451, 122585940, 122585940, 154760324, 183535855],[3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 3041900, 1997554, 1997554, 2231772, 3917477, 3917477, 3917477, 2623556, 3917477, 3917477, 3917477, 2231772, 4204434, 4571302, 3198397, 3198397, 2493328, 2073698]⟩,
⟨52591,123718879039,11846492515,0,0,0,0,[132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 132742933, 194407360, 194407360, 183725637, 98363323, 98363323, 98363323, 194407360, 98363323, 98363323, 98363323, 194407360, 96641754, 81125591, 122951828, 123400704, 154038278, 185114409],[2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 2935639, 1942307, 1942307, 2071404, 4032780, 4032780, 4032780, 1942307, 4032780, 4032780, 4032780, 1942307, 4105603, 4926198, 3188146, 3175570, 2505360, 2054620]⟩]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 109824254994289984 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 109824254994289984 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 109824254994289984 ≤ 112099898066824727 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,24753903308,10354807927,0],
![0,135588165536,0,0],
![776035718024,0,0,0],
![0,0,0,899120676],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1294996881,0],
![0,5309137358,0,141699509],
![0,71185818554,85010067185,242872366],
![7112304632097,335352522726,0,1321243742],
![0,0,0,0],
![39502767798654,706511376734,51010658507,0],
![38408058643611,239547902064,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1580129185079,115996730756,22720478267,507376875]
  | some i => match i.val with
    | 1 => ![379918035609,110417254980,10598993238,451680121]
    | 3 => ![375235371463,110550757911,10569041043,457173444]
    | 4 => ![375235371463,110550757911,10569041043,457173444]
    | 5 => ![1391689655267,111436934086,20010929931,589990098]
    | 7 => ![1581402726267,112900890058,20923696281,554638519]
    | 9 => ![1401735781418,111668676298,20155381616,584183693]
    | 10 => ![1761091541267,113556167674,21332253156,543191919]
    | 12 => ![1416971387501,112019985526,20374454167,575376138]
    | 13 => ![1551577506488,115165749346,22309937116,516398233]
    | 15 => ![2905297810267,109198890568,18118632546,646088443]
    | 16 => ![3924850182128,167304645210,42057599651,477487995]
    | 17 => ![2256361026608,111986481310,20353552086,576216653]
    | 18 => ![2202628692267,111557850550,20086325251,586959033]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 113165192, 113165207, 145831568, 177992547],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3475943, 3475943, 2648028, 2140693]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134169, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134169, 145817628, 177983010],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 176544917, 166844646, 86478740, 86478740, 86478740, 170456466, 86478740, 86478740, 86478740, 115173298, 86478740, 71323728, 118573967, 120902313, 147377385, 179050094],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2158188, 2291958, 4607616, 4607616, 4607616, 2231772, 4607616, 4607616, 4607616, 3406077, 4607616, 5633548, 3310800, 3245567, 2616355, 2127912]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 170456466, 181851698, 171859846, 92154694, 92154694, 92154694, 181851698, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 119931189, 121848185, 147942159, 179436475],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2231772, 2094052, 2214811, 4316364, 4316364, 4316364, 2094052, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 3272775, 3219067, 2606944, 2123242]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 177384751, 177384751, 167638336, 86779306, 86779306, 86779306, 115173298, 86779306, 86779306, 86779306, 115173298, 86779306, 71571621, 118788757, 121052004, 147407293, 179070554],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2148038, 2148038, 2278733, 4589728, 4589728, 4589728, 3406077, 4589728, 4589728, 4589728, 3406077, 4589728, 5613802, 3304783, 3241373, 2615856, 2127664]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 184227028, 184227028, 174104663, 97530735, 97530735, 97530735, 170456466, 97530735, 97530735, 97530735, 191756079, 95323769, 80438911, 120538685, 122271560, 148477090, 179802440],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2065344, 2065344, 2187681, 4067999, 4067999, 4067999, 2231772, 4067999, 4067999, 4067999, 1974350, 4161354, 4967065, 3255755, 3207205, 2598030, 2118819]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 170456466, 178658430, 168842032, 87235138, 87235138, 87235138, 178658430, 87235138, 87235138, 87235138, 186187481, 87235138, 71947571, 119114503, 121279022, 147452649, 179101584],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2231772, 2132645, 2258674, 4565000, 4565000, 4565000, 2132645, 4565000, 4565000, 4565000, 2041651, 4565000, 5583855, 3295656, 3235013, 2615101, 2127289]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 189911237, 189911237, 179476553, 91262366, 91262366, 91262366, 170456466, 91262366, 91262366, 91262366, 170456466, 91262366, 75269045, 121295927, 123284704, 147853370, 179375731],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 1996646, 1996646, 2122757, 4361463, 4361463, 4361463, 2231772, 4361463, 4361463, 4361463, 2231772, 4361463, 5324576, 3234539, 3178820, 2608423, 2123976]⟩,
⟨42118,109198082853,5613900647,0,0,0,0,[105340816, 105340816, 105340816, 105340816, 105340816, 105340816, 105340816, 105340816, 165543187, 165543187, 156447408, 88152962, 88152962, 88152962, 165543187, 88152962, 88152962, 88152962, 173072239, 86035848, 108672790, 116499052, 118941383, 151883378, 182132799],[3748172, 3748172, 3748172, 3748172, 3748172, 3748172, 3748172, 3748172, 2313645, 2313645, 2465215, 4518613, 4518613, 4518613, 2313645, 4518613, 4518613, 4518613, 2200158, 4633973, 3632245, 3368933, 3300506, 2541268, 2090655]⟩,
⟨0,167303855420,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 244520857, 202924353, 146945235, 146945235, 146945235, 162267411, 162267411, 162267411, 202924353, 162267411, 162267411, 162267411, 250671239, 155223614, 133830774, 143748587, 143748603, 154918574, 184209280],[1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1496606, 1839373, 2623556, 2623556, 2623556, 2368232, 2368232, 2368232, 1839373, 2368232, 2368232, 2368232, 1445925, 2485608, 2911735, 2693800, 2693799, 2490691, 2065559]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95072217, 95072217, 95072217, 178536906, 95072217, 95072217, 95072217, 186065957, 92495153, 92659940, 119083423, 121257362, 149951502, 180811135],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4171994, 4171994, 4171994, 2134114, 4171994, 4171994, 4171994, 2043120, 4299157, 4290829, 3296527, 3235620, 2573461, 2106628]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 146945235, 170456466, 146945235, 94244889, 94244889, 94244889, 170456466, 94244889, 94244889, 94244889, 170456466, 91722821, 91334068, 118686075, 120980443, 149791541, 180701701],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 2623556, 2231772, 2623556, 4210725, 4210725, 4210725, 2231772, 4210725, 4210725, 4210725, 2231772, 4338191, 4357839, 3307659, 3243378, 2576126, 2107951]⟩,
⟨58839,115995938667,17827357793,0,0,0,0,[132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 170456466, 146945235, 181732275, 92116594, 92116594, 92116594, 192298105, 92116594, 92116594, 92116594, 199827156, 92116594, 75973574, 121636704, 123710135, 147938368, 179433881],[2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2231772, 2623556, 2095495, 4318290, 4318290, 4318290, 1967799, 4318290, 4318290, 4318290, 1876805, 4318290, 5275810, 3224992, 3166900, 2607007, 2123273]⟩]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 104398094814655599 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 104398094814655599 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 104398094814655599 ≤ 106736228593763610 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![492516042658,0,1945629798,495231918],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722740197347,24753903308,10354807927,0],
![776035718024,135588165536,0,0],
![0,0,0,0],
![0,0,0,1040820184],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,1294996881,0],
![0,5309137358,0,0],
![0,406538341279,5332914848,242872366],
![7112304632096,0,79677152337,1321243742],
![37375201195254,0,0,0],
![0,962053215692,45657751006,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1580129185079,115996730756,22720478267,507376875]
  | some i => match i.val with
    | 1 => ![379918035611,110417174712,10598993238,451680121]
    | 3 => ![375235371463,110550742517,10569040675,457173444]
    | 4 => ![375235371463,110550742517,10569040675,457173444]
    | 5 => ![1391689655269,111436934087,20010929970,589990099]
    | 7 => ![1581402726269,112900890059,20923696450,554638519]
    | 9 => ![1401735781419,111668676299,20155381785,584183694]
    | 10 => ![1761091541269,113556167675,21332253325,543191919]
    | 12 => ![1416971387501,112019985527,20374454155,575376139]
    | 13 => ![1551577506489,115165749346,22309937285,516398234]
    | 15 => ![2905297810269,109198890569,18118632546,646088444]
    | 16 => ![3924850182129,145990454207,42057599820,653087879]
    | 17 => ![2256361026609,111986481311,20353552255,576216654]
    | 18 => ![2202628692269,111557850551,20086325028,586959034]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110416126222,10597985031,127574842,3058623,88188923,4516796,[72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 72933783, 133136155, 133136155, 125820981, 70895966, 70895966, 70895966, 133136155, 70895966, 70895966, 70895966, 140665206, 69925994, 58510828, 113165192, 113165226, 139497828, 172044872],[5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 5505298, 2926998, 2926998, 3107761, 5667622, 5667622, 5667622, 2926998, 5667622, 5667622, 5667622, 2761554, 5744886, 6905892, 3475943, 3475942, 2787206, 2212575]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134187, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,110549941642,10568032610,126002473,3102676,87101988,4571730,[72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 72542334, 132962013, 132962013, 125656408, 70803234, 70803234, 70803234, 132962013, 70803234, 70803234, 70803234, 140491064, 69839426, 58395284, 113134153, 113134187, 139483888, 172035335],[5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 5536479, 2930825, 2930825, 3112372, 5675009, 5675009, 5675009, 2930825, 5675009, 5675009, 5675009, 2765381, 5752003, 6919222, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,111436139532,11329703489,0,0,0,0,[116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 116342545, 176544917, 176544917, 166844646, 86478740, 86478740, 86478740, 176544917, 86478740, 86478740, 86478740, 170456466, 86478740, 71323728, 118573967, 120902332, 141043645, 173102419],[3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 3373318, 2158188, 2158188, 2291958, 4607616, 4607616, 4607616, 2158188, 4607616, 4607616, 4607616, 2231772, 4607616, 5633548, 3310800, 3245567, 2753238, 2199794]⟩,
⟨50434,112900072895,10252707638,0,0,0,0,[121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 121649326, 181851698, 181851698, 146945235, 92154694, 92154694, 92154694, 181851698, 92154694, 92154694, 92154694, 189380749, 92154694, 76004996, 119931189, 121848204, 141608419, 173488800],[3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 3224638, 2094052, 2094052, 2623556, 4316364, 4316364, 4316364, 2094052, 4316364, 4316364, 4316364, 2003058, 4316364, 5273635, 3272775, 3219066, 2740828, 2195124]⟩,
⟨53259,111667816892,12620351118,0,0,0,0,[117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 117182379, 170456466, 177384751, 167638336, 86779306, 86779306, 86779306, 115173298, 86779306, 86779306, 86779306, 146945235, 86779306, 71571621, 118788757, 121052023, 141073553, 173122879],[3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 3349788, 2231772, 2148038, 2278733, 4589728, 4589728, 4589728, 3406077, 4589728, 4589728, 4589728, 2623556, 4589728, 5613802, 3304783, 3241373, 2752581, 2199546]⟩,
⟨49792,113555333557,10424878487,0,0,0,0,[124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 124024656, 170456466, 184227028, 174104663, 97530735, 97530735, 97530735, 184227028, 97530735, 97530735, 97530735, 191756079, 95323769, 80438911, 120538685, 122271579, 142143350, 173854765],[3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 3158088, 2231772, 2065344, 2187681, 4067999, 4067999, 4067999, 2065344, 4067999, 4067999, 4067999, 1974350, 4161354, 4967065, 3255755, 3207204, 2729073, 2190701]⟩,
⟨56174,112019175123,16105656484,0,0,0,0,[118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 118456058, 170456466, 170456466, 168842032, 87235138, 87235138, 87235138, 170456466, 87235138, 87235138, 87235138, 186187481, 87235138, 71947571, 119114503, 121279041, 141118909, 173153909],[3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 3314104, 2231772, 2231772, 2258674, 4565000, 4565000, 4565000, 2231772, 4565000, 4565000, 4565000, 2041651, 4565000, 5583855, 3295656, 3235012, 2751584, 2199171]⟩,
⟨60565,115164960631,17554831724,0,0,0,0,[129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 129708865, 189911237, 189911237, 179476553, 91262366, 91262366, 91262366, 170456466, 91262366, 91262366, 91262366, 197440288, 91262366, 75269045, 121295927, 123284723, 141519630, 173428056],[3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 3002310, 1996646, 1996646, 2122757, 4361463, 4361463, 4361463, 2231772, 4361463, 4361463, 4361463, 1905652, 4361463, 5324576, 3234539, 3178819, 2742779, 2195858]⟩,
⟨42118,109198082853,5613900647,0,0,0,0,[105340816, 105340816, 105340816, 105340816, 105340816, 105340816, 105340816, 105340816, 165543187, 165543187, 156447408, 88152962, 88152962, 88152962, 165543187, 88152962, 88152962, 88152962, 146945235, 86035848, 108672790, 116499052, 118941402, 145549638, 176185124],[3748172, 3748172, 3748172, 3748172, 3748172, 3748172, 3748172, 3748172, 2313645, 2313645, 2465215, 4518613, 4518613, 4518613, 2313645, 4518613, 4518613, 4518613, 2623556, 4633973, 3632245, 3368933, 3300506, 2654223, 2162537]⟩,
⟨0,145989591500,0,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 103936881, 129133695, 146945235, 162267411, 162267411, 162267411, 170456466, 162267411, 162267411, 162267411, 250671239, 155223614, 133830774, 143748587, 143748622, 148584834, 178261605],[1839373, 1839373, 2231772, 1839373, 2231772, 1839373, 1839373, 1839373, 3797018, 3014949, 2623556, 2368232, 2368232, 2368232, 2231772, 2368232, 2368232, 2368232, 1445925, 2485608, 2911735, 2693800, 2693799, 2596234, 2137441]⟩,
⟨46734,111985651403,8398768087,0,0,0,0,[118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 118334534, 178536906, 178536906, 168727186, 95072217, 95072217, 95072217, 178536906, 95072217, 95072217, 95072217, 186065957, 92495153, 92659940, 119083423, 121257381, 143617762, 174863460],[3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 3317509, 2134114, 2134114, 2260588, 4171994, 4171994, 4171994, 2134114, 4171994, 4171994, 4171994, 2043120, 4299157, 4290829, 3296527, 3235619, 2696674, 2178510]⟩,
⟨44896,111557061225,7346504649,0,0,0,0,[116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 116780888, 129133695, 146945235, 129133695, 94244889, 94244889, 94244889, 146945235, 94244889, 94244889, 94244889, 170456466, 91722821, 91334068, 118686075, 120980461, 143457801, 174754026],[3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3361037, 3014949, 2623556, 3014949, 4210725, 4210725, 4210725, 2623556, 4210725, 4210725, 4210725, 2231772, 4338191, 4357839, 3307659, 3243378, 2700189, 2179833]⟩,
⟨58839,115995938667,17827357793,0,0,0,0,[132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 132095733, 191692807, 146945235, 146945235, 92116594, 92116594, 92116594, 192298105, 92116594, 92116594, 92116594, 199827156, 92116594, 75973574, 121636704, 123710154, 141604628, 173486206],[2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 2949861, 1975115, 2623556, 2623556, 4318290, 4318290, 4318290, 1967799, 4318290, 4318290, 4318290, 1876805, 4318290, 5275810, 3224992, 3166900, 2740911, 2195155]⟩]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 102536538561198678 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 102536538561198678 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 102536538561198678 ≤ 104874672340306689 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80

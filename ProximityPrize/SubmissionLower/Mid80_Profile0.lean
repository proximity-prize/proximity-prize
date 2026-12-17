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

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS195, ML427, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML392.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = 5313115695 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
theorem pk2_28_28_28_0_valid : pk2_28_28_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_28_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0
section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS10, ML22, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (47026114333 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0
section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = 1382517729 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0
section Prof_p_31_27_9_0_0
def p_31_27_9_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = 1534526286 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
theorem p_31_27_9_0_0_valid : p_31_27_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_9_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_9_0_0
section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS11, ML25, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = 1459811626 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0
section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = 2502972480 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0
section Prof_p_10_0_0_0_0
def p_10_0_0_0_0 : Profile := ⟨HS196, ML428, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = 1900774767 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 1520395450344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
theorem p_10_0_0_0_0_valid : p_10_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_10_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_0_0_0_0
section Prof_p_11_0_0_0_0
def p_11_0_0_0_0 : Profile := ⟨HS12, ML28, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = 1859787307 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
theorem p_11_0_0_0_0_valid : p_11_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_0_0_0_0
section Prof_p_11_11_10_0_0
def p_11_11_10_0_0 : Profile := ⟨HS197, ML429, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = 1552625614 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
theorem p_11_11_10_0_0_valid : p_11_11_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_11_10_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_10_0_0
section Prof_p_11_1_0_0_0
def p_11_1_0_0_0 : Profile := ⟨HS13, ML31, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = 1838509747 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
theorem p_11_1_0_0_0_valid : p_11_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_0_0_0
section Prof_p_11_1_1_0_0
def p_11_1_1_0_0 : Profile := ⟨HS198, ML430, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = 1812544427 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ML30.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
theorem p_11_1_1_0_0_valid : p_11_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_1_0_0
section Prof_p_11_3_1_0_0
def p_11_3_1_0_0 : Profile := ⟨HS14, ML32, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = 1684796665 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
theorem p_11_3_1_0_0_valid : p_11_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_3_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_3_1_0_0
section Prof_p_11_8_8_0_0
def p_11_8_8_0_0 : Profile := ⟨HS199, ML431, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = (38217546922 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
theorem p_11_8_8_0_0_valid : p_11_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_8_8_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_8_8_0_0
section Prof_p_11_9_1_0_0
def p_11_9_1_0_0 : Profile := ⟨HS15, ML35, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = 1798297523 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
theorem p_11_9_1_0_0_valid : p_11_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_1_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_1_0_0
section Prof_p_11_9_8_0_0
def p_11_9_8_0_0 : Profile := ⟨HS200, ML432, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = (37770718162 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
theorem p_11_9_8_0_0_valid : p_11_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_8_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_8_0_0
section Prof_p_11_9_9_0_0
def p_11_9_9_0_0 : Profile := ⟨HS16, ML38, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ML36.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = (37225446442 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
theorem p_11_9_9_0_0_valid : p_11_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_9_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_9_0_0
section Prof_p_15_0_0_0_0
def p_15_0_0_0_0 : Profile := ⟨HS201, ML433, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ML434.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = 1818791639 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ML435.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
theorem p_15_0_0_0_0_valid : p_15_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_0_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_0_0_0_0
section Prof_p_15_11_11_0_0
def p_15_11_11_0_0 : Profile := ⟨HS17, ML39, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = 1491997922 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
theorem p_15_11_11_0_0_valid : p_15_11_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_11_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_11_0_0
section Prof_p_15_11_1_0_0
def p_15_11_1_0_0 : Profile := ⟨HS202, ML436, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ML437.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = 1635425657 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ML438.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
theorem p_15_11_1_0_0_valid : p_15_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_1_0_0
section Prof_p_15_11_8_0_0
def p_15_11_8_0_0 : Profile := ⟨HS18, ML42, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = 1633361624 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
theorem p_15_11_8_0_0_valid : p_15_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_8_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_8_0_0
section Prof_p_15_15_6_0_0
def p_15_15_6_0_0 : Profile := ⟨HS203, ML439, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ML440.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = 1518578463 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ML441.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
theorem p_15_15_6_0_0_valid : p_15_15_6_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_6_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_6_0_0
section Prof_p_15_3_0_0_0
def p_15_3_0_0_0 : Profile := ⟨HS19, ML45, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = 1676798601 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
theorem p_15_3_0_0_0_valid : p_15_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_0_0_0
section Prof_p_15_3_1_0_0
def p_15_3_1_0_0 : Profile := ⟨HS204, ML442, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = 1650833281 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
theorem p_15_3_1_0_0_valid : p_15_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_1_0_0
section Prof_p_15_3_2_0_0
def p_15_3_2_0_0 : Profile := ⟨HS20, ML48, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = 1561400219 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
theorem p_15_3_2_0_0_valid : p_15_3_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_2_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_2_0_0
section Prof_p_15_8_8_0_0
def p_15_8_8_0_0 : Profile := ⟨HS205, ML443, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = 1777219018 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
theorem p_15_8_8_0_0_valid : p_15_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_8_8_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_8_8_0_0
section Prof_p_15_9_8_0_0
def p_15_9_8_0_0 : Profile := ⟨HS21, ML51, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = 1755941458 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
theorem p_15_9_8_0_0_valid : p_15_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_9_8_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_9_8_0_0
section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile := ⟨HS206, ML444, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = 2358058895 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0
section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS190, ML418, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML419.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = 2343732076 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML420.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0
section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS22, ML54, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = 2317071435 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0
section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS207, ML445, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML419.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = 2302744616 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML420.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0
section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS23, ML57, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = 2298719497 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0
section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS208, ML446, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = 1884345033 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0
section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS24, ML60, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = 1861709511 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0
section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS209, ML447, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML448.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = 1847382692 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML449.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0
section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS25, ML63, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = 1843357573 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0
section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS210, ML450, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML448.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = 1826105132 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML449.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0
section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS26, ML66, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = 1822080013 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0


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
private def vx2:Vec:=![597245532740,84294032014,253951401,441017534]
private def vx3:Vec:=![643487892871,80859221157,694637776,393372705]
private def vx4:Vec:=![442130108072,67124425878,253948307,441017534]
private def vx5:Vec:=![935473581459,110172410125,694643326,393372705]
private def vx6:Vec:=![1614577609278,113673939718,15386827296,562667710]
private def vx7:Vec:=![1294739629453,116673288390,19536075447,714398459]
private def vx8:Vec:=![247967995399,46540120715,176260917,450245449]
private def vx9:Vec:=![404182467252,53261469574,2406452918,276570525]
private def vx10:Vec:=![2094334906200,131217734240,15954821628,562667710]
private def vx11:Vec:=![1614577599855,113673927485,15573434534,562667710]
private def vx12:Vec:=![836164218609,35806620218,5866155715,104051359]
private def vx13:Vec:=![1614577599855,113673927485,15954821905,562668467]
private def vx14:Vec:=![2094334906201,131217807094,15954821643,562667710]
private def vx15:Vec:=![2094334906201,131217827473,15954821643,562667710]
private def vx16:Vec:=![2094334906201,131217796967,15954821643,562667710]
private def vx17:Vec:=![603370988661,54961492473,11187855120,342906949]
private def vx18:Vec:=![767455456987,58268899848,12751569894,270204070]
private def vx19:Vec:=![23136688578751,0,0,0]
private def vx20:Vec:=![1578100225174,122989405741,23811646811,580764674]
private def vx21:Vec:=![2094334839955,131217734240,15954821628,562667710]
private def vx22:Vec:=![163780746368,25744240805,2484131640,257139819]
private def vx23:Vec:=![0,0,0,433132300]
private def vx24:Vec:=![0,0,0,1268]
private def vx25:Vec:=![1614577599855,113673927485,15573434533,562667710]
private def vx26:Vec:=![694534653822,77586748652,1181109745,345725720]
private def vx27:Vec:=![1116245228560,0,0,0]
private def vx28:Vec:=![339162329772,51041109131,8669967027,546762869]
private def vx29:Vec:=![1614577599669,113673920819,15386827585,562667710]
private def vx30:Vec:=![1614577592871,113673907249,15954821905,562668468]
private def vx31:Vec:=![2094334906201,131217756481,15954821628,562667710]
private def vx32:Vec:=![836164218609,35795298679,5868959543,103824693]
private def vx33:Vec:=![22856032845581,0,0,0]
private def vx34:Vec:=![1614577609278,113673939718,15573434266,562667710]
private def vx35:Vec:=![2629595311671,145299649174,23037947604,367219794]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(250671290,991514)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(86442744,3161050)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(132073982,2023136)
private def rt8:Nat×Nat:=(103936890,2603729)
private def rt9:Nat×Nat:=(117258672,2295585)
private def rt10:Nat×Nat:=(327800896,720331)
private def rt11:Nat×Nat:=(105285504,2571554)
private def rt12:Nat×Nat:=(94698056,2871715)
private def rt13:Nat×Nat:=(66755472,4136398)
private def rt14:Nat×Nat:=(90499944,3017210)
private def rt15:Nat×Nat:=(50134267,5549324)
private def rt16:Nat×Nat:=(101301026,2680186)
private def rt17:Nat×Nat:=(90120330,3030366)
private def rt18:Nat×Nat:=(81751163,3352513)
private def rt19:Nat×Nat:=(52610033,5281656)
private def rt20:Nat×Nat:=(94204032,2888837)
private def rt21:Nat×Nat:=(86967603,3139630)
private def rt22:Nat×Nat:=(103762544,2608786)
private def rt23:Nat×Nat:=(66703463,4139637)
private def rt24:Nat×Nat:=(73117973,3765088)
private def rt25:Nat×Nat:=(74063528,3713439)
private def rt26:Nat×Nat:=(144712801,1832690)
private def rt27:Nat×Nat:=(68189973,4047054)
private def rt28:Nat×Nat:=(137592614,1939979)
private def rt29:Nat×Nat:=(135883716,1965730)
private def rt30:Nat×Nat:=(98097403,2773112)
private def rt31:Nat×Nat:=(119060689,2260964)
private def rt32:Nat×Nat:=(120593829,2231510)
private def rt33:Nat×Nat:=(132809729,2012049)
private def rt34:Nat×Nat:=(119357619,2255260)
private def rt35:Nat×Nat:=(120737653,2228747)
private def rt36:Nat×Nat:=(118311069,2275366)
private def rt37:Nat×Nat:=(105315254,2570844)
private def rt38:Nat×Nat:=(100945409,2690502)
private def rt39:Nat×Nat:=(101309885,2679929)
private def rt40:Nat×Nat:=(138307928,1929201)
private def rt41:Nat×Nat:=(94169884,2890020)
private def rt42:Nat×Nat:=(118679244,2268293)
private def rt43:Nat×Nat:=(149683767,1767759)
private def rt44:Nat×Nat:=(136310712,1959296)
private def rt45:Nat×Nat:=(100714904,2697188)
private def rt46:Nat×Nat:=(136305013,1959381)
private def rt47:Nat×Nat:=(105018382,2577927)
private def rt48:Nat×Nat:=(113314322,2380001)
private def rt49:Nat×Nat:=(110136041,2455829)
private def rt50:Nat×Nat:=(161159753,1636625)
private def rt51:Nat×Nat:=(59981979,4619198)
private def rt52:Nat×Nat:=(135122309,1977203)
private def rt53:Nat×Nat:=(144484006,1836138)
private def rt54:Nat×Nat:=(96525742,2818701)
private def rt55:Nat×Nat:=(98618736,2757990)
private def rt56:Nat×Nat:=(170505116,1529990)
private def rt57:Nat×Nat:=(49697842,5601166)
private def rt58:Nat×Nat:=(105176274,2574160)
private def rt59:Nat×Nat:=(75789804,3626504)
private def rt60:Nat×Nat:=(96706131,2813468)
private def rt61:Nat×Nat:=(75540385,3638343)
private def rt62:Nat×Nat:=(92739868,2939580)
private def rt63:Nat×Nat:=(129426566,2063028)
private def rt64:Nat×Nat:=(93777485,2903620)
private def rt65:Nat×Nat:=(98599991,2758534)
private def rt66:Nat×Nat:=(66983923,4122169)
private def rt67:Nat×Nat:=(80009040,3426238)
private def rt68:Nat×Nat:=(70519449,3907026)
private def rt69:Nat×Nat:=(134239718,1990502)
private def rt70:Nat×Nat:=(112971090,2388190)
private def rt71:Nat×Nat:=(118520371,2271345)
private def rt72:Nat×Nat:=(79697742,3441014)
private def rt73:Nat×Nat:=(67906497,4064709)
private def rt74:Nat×Nat:=(94654907,2873211)
private def rt75:Nat×Nat:=(73064618,3768002)
private def rt76:Nat×Nat:=(137959021,1934458)
private def rt77:Nat×Nat:=(65062510,4245901)
private def rt78:Nat×Nat:=(145902729,1814760)
private def rt79:Nat×Nat:=(129145214,2067267)
private def rt80:Nat×Nat:=(109822942,2463299)
private def rt81:Nat×Nat:=(105776182,2559847)
private def rt82:Nat×Nat:=(63399054,4363082)
private def rt83:Nat×Nat:=(65995342,4183740)
private def rt84:Nat×Nat:=(105072099,2576645)
private def rt85:Nat×Nat:=(143331600,1853503)
private def rt86:Nat×Nat:=(46389480,6010830)
private def rt87:Nat×Nat:=(60157421,4605319)
private def rt88:Nat×Nat:=(135474251,1971900)
private def rt89:Nat×Nat:=(143589300,1849620)
private def rt90:Nat×Nat:=(83063166,3298970)
private def rt91:Nat×Nat:=(79212777,3464032)
private def rt92:Nat×Nat:=(164337136,1600318)
private def rt93:Nat×Nat:=(50105167,5552780)
private def rt94:Nat×Nat:=(105361200,2569748)
private def rt95:Nat×Nat:=(136775965,1952285)
private def rt96:Nat×Nat:=(152895165,1731063)
private def rt97:Nat×Nat:=(143589371,1849618)
private def rt98:Nat×Nat:=(106925859,2532418)
private def rt99:Nat×Nat:=(107575433,2516920)
private def rt100:Nat×Nat:=(109606504,2468463)
private def rt101:Nat×Nat:=(107988107,2507075)
private def rt102:Nat×Nat:=(100567546,2701462)
private def rt103:Nat×Nat:=(136600440,1954930)
private def rt104:Nat×Nat:=(92277217,2955615)
private def rt105:Nat×Nat:=(246029110,1017745)
private def rt106:Nat×Nat:=(90851733,3005018)
private def rt107:Nat×Nat:=(157307355,1680645)
private def rt108:Nat×Nat:=(148081890,1786063)
private def rt109:Nat×Nat:=(148081961,1786062)
private def rt110:Nat×Nat:=(75674108,3631996)
private def rt111:Nat×Nat:=(125741573,2132611)
private def rt112:Nat×Nat:=(91770228,2973185)
private def rt113:Nat×Nat:=(100066168,2716005)
private def rt114:Nat×Nat:=(97783591,2782215)
private def rt115:Nat×Nat:=(167462783,1564601)
private def rt116:Nat×Nat:=(122356976,2197636)
private def rt117:Nat×Nat:=(109331436,2475025)
private def rt118:Nat×Nat:=(106236730,2548859)
private def rt119:Nat×Nat:=(88304980,3093281)
private def rt120:Nat×Nat:=(84976107,3220903)
private def rt121:Nat×Nat:=(125737578,2132688)
private def rt122:Nat×Nat:=(118538395,2270999)
private def rt123:Nat×Nat:=(143752787,1847156)
private def rt124:Nat×Nat:=(101114708,2685591)
private def rt125:Nat×Nat:=(168123450,1557052)
private def rt126:Nat×Nat:=(142889724,1860161)
private def rt127:Nat×Nat:=(143501773,1850938)
private def rt128:Nat×Nat:=(135195695,1976097)
private def rt129:Nat×Nat:=(139041993,1918140)
private def rt130:Nat×Nat:=(134636701,1984520)
private def rt131:Nat×Nat:=(138659566,1923902)
private def rt132:Nat×Nat:=(288686360,857855)
private def rt133:Nat×Nat:=(134187230,1991293)
private def rt134:Nat×Nat:=(90806630,3006581)
private def rt135:Nat×Nat:=(97410592,2793034)
private def rt136:Nat×Nat:=(137928371,1934920)
private def rt137:Nat×Nat:=(136230064,1960511)
private def rt138:Nat×Nat:=(136230135,1960510)
private def rt139:Nat×Nat:=(71758285,3839357)
private def rt140:Nat×Nat:=(277114210,898542)
private def rt141:Nat×Nat:=(145479763,1821133)
private def rt142:Nat×Nat:=(145479834,1821132)
private def rt143:Nat×Nat:=(147838192,1788848)
private def rt144:Nat×Nat:=(147838263,1788847)
private def rt145:Nat×Nat:=(90867084,3004486)
private def rt146:Nat×Nat:=(92619104,2943766)
private def rt147:Nat×Nat:=(98097275,2773116)
private def rt148:Nat×Nat:=(134677415,1983907)
private def rt149:Nat×Nat:=(93732162,2905190)
private def rt150:Nat×Nat:=(98674237,2756380)
private def rt151:Nat×Nat:=(102259176,2652394)
private def rt152:Nat×Nat:=(104947830,2579610)
private def rt153:Nat×Nat:=(55343022,5013976)
private def rt154:Nat×Nat:=(78273373,3508621)
private def rt155:Nat×Nat:=(69072218,3992105)
private def rt156:Nat×Nat:=(90551583,3015420)
private def rt157:Nat×Nat:=(138157166,1931473)
private def rt158:Nat×Nat:=(98636979,2757461)
private def rt159:Nat×Nat:=(71763047,3839097)
private def rt160:Nat×Nat:=(249810056,996380)
private def rt161:Nat×Nat:=(134697339,1983606)
private def rt162:Nat×Nat:=(65287711,4230037)
private def rt163:Nat×Nat:=(78518360,3496993)
private def rt164:Nat×Nat:=(79068428,3470884)
private def rt165:Nat×Nat:=(136871022,1950853)
private def rt166:Nat×Nat:=(134265773,1990109)
private def rt167:Nat×Nat:=(140359789,1898283)
private def rt168:Nat×Nat:=(147718954,1790210)
private def rt169:Nat×Nat:=(147719025,1790209)
private def rt170:Nat×Nat:=(99953256,2719280)
private def rt171:Nat×Nat:=(78455768,3499964)
private def rt172:Nat×Nat:=(75661076,3632614)
private def rt173:Nat×Nat:=(83122537,3296547)
private def rt174:Nat×Nat:=(83403941,3285063)
private def rt175:Nat×Nat:=(162671243,1619353)
private def rt176:Nat×Nat:=(108294469,2499766)
private def rt177:Nat×Nat:=(81142838,3377339)
private def rt178:Nat×Nat:=(59863691,4628555)
private def rt179:Nat×Nat:=(98168369,2771054)
private def rt180:Nat×Nat:=(133421246,2002835)
private def rt181:Nat×Nat:=(128503157,2079555)
private def rt182:Nat×Nat:=(119623517,2250151)
private def rt183:Nat×Nat:=(127263974,2103362)
private def rt184:Nat×Nat:=(105783082,2559683)
private def rt185:Nat×Nat:=(134598454,1985096)
private def rt186:Nat×Nat:=(147564445,1791976)
private def rt187:Nat×Nat:=(109551984,2469764)
private def rt188:Nat×Nat:=(60958789,4541924)
private def rt189:Nat×Nat:=(56692851,4894820)
private def rt190:Nat×Nat:=(63778351,4336363)
private def rt191:Nat×Nat:=(65821821,4194548)
private def rt192:Nat×Nat:=(67367097,4098304)
private def rt193:Nat×Nat:=(69263860,3980170)
private def rt194:Nat×Nat:=(73497262,3744370)
private def rt195:Nat×Nat:=(74763102,3675237)
private def rt196:Nat×Nat:=(74272439,3702028)
private def rt197:Nat×Nat:=(283510130,876054)
private def rt198:Nat×Nat:=(285107695,870437)
private def rt199:Nat×Nat:=(120025119,2242436)
private def rt200:Nat×Nat:=(140359718,1898284)
private def rt201:Nat×Nat:=(86669388,3151800)
private def rt202:Nat×Nat:=(101153269,2684472)
private def rt203:Nat×Nat:=(108514016,2494528)
private def rt204:Nat×Nat:=(95845846,2838422)
private def rt205:Nat×Nat:=(95658998,2843842)
private def rt206:Nat×Nat:=(92591074,2944737)
private def rt207:Nat×Nat:=(82759739,3311353)
private def rt208:Nat×Nat:=(73275866,3756463)
private def rt209:Nat×Nat:=(140985747,1888851)
private def rt210:Nat×Nat:=(78904127,3478683)
private def rt211:Nat×Nat:=(68293373,4040614)
private def rt212:Nat×Nat:=(73497255,3744370)
private def rt213:Nat×Nat:=(74272433,3702028)
private def rt214:Nat×Nat:=(74448482,3692412)
private def rt215:Nat×Nat:=(250433067,992860)
private def rt216:Nat×Nat:=(117980720,2281713)
private def rt217:Nat×Nat:=(121883527,2206732)
private def rt218:Nat×Nat:=(139033799,1918263)
private def rt219:Nat×Nat:=(116494680,2310263)
private def rt220:Nat×Nat:=(225715127,1132531)
private def rt221:Nat×Nat:=(248237222,1005268)
private def rt222:Nat×Nat:=(82272379,3331242)
private def rt223:Nat×Nat:=(79074942,3470575)
private def rt224:Nat×Nat:=(88182378,3097530)
private def rt225:Nat×Nat:=(89311458,3058399)
private def rt226:Nat×Nat:=(99365923,2736317)
private def rt227:Nat×Nat:=(92347407,2953182)
private def rt228:Nat×Nat:=(102197517,2654182)
private def rt229:Nat×Nat:=(171199773,1524233)
private def rt230:Nat×Nat:=(137589325,1940029)
private def rt231:Nat×Nat:=(148704623,1778947)
private def rt232:Nat×Nat:=(162472564,1621624)
private def rt233:Nat×Nat:=(237649808,1065093)
private def rt234:Nat×Nat:=(158684399,1664910)
private def rt235:Nat×Nat:=(243052032,1034567)
private def rt236:Nat×Nat:=(89395644,3055481)
private def rt237:Nat×Nat:=(150520186,1758201)
private def rt238:Nat×Nat:=(95169181,2858050)
private def rt239:Nat×Nat:=(103567086,2614456)
private def rt240:Nat×Nat:=(88992388,3069457)
private def rt241:Nat×Nat:=(139767285,1907211)
private def rt242:Nat×Nat:=(139767356,1907210)
private def rt243:Nat×Nat:=(89499546,3051881)
private def rt244:Nat×Nat:=(134132057,1992124)
private def rt245:Nat×Nat:=(93137313,2925806)
private def rt246:Nat×Nat:=(98600209,2758528)
private def rt247:Nat×Nat:=(150242275,1761377)
private def rt248:Nat×Nat:=(86172450,3172080)
private def rt249:Nat×Nat:=(99751527,2725132)
private def rt250:Nat×Nat:=(90233038,3026460)
private def rt251:Nat×Nat:=(90875947,3004178)
private def rt252:Nat×Nat:=(73040721,3769307)
private def rt253:Nat×Nat:=(90246791,3025983)
private def rt254:Nat×Nat:=(98097381,2773113)
private def rt255:Nat×Nat:=(134714647,1983346)
private def rt256:Nat×Nat:=(239483068,1054734)
private def rt257:Nat×Nat:=(54882746,5059058)
private def rt258:Nat×Nat:=(135744265,1967831)
private def rt259:Nat×Nat:=(248676375,1002786)
private def rt260:Nat×Nat:=(70484409,3908940)
private def rt261:Nat×Nat:=(73701203,3733230)
private def rt262:Nat×Nat:=(99332289,2737293)
private def rt263:Nat×Nat:=(71107420,3874909)
private def rt264:Nat×Nat:=(74002970,3716747)
private def rt265:Nat×Nat:=(68911575,4002111)
private def rt266:Nat×Nat:=(107007885,2530461)
private def rt267:Nat×Nat:=(156319077,1691938)
private def rt268:Nat×Nat:=(128902404,2071885)
private def rt269:Nat×Nat:=(135308137,1974403)
private def rt270:Nat×Nat:=(99960914,2719058)
private def rt271:Nat×Nat:=(129673831,2059302)
private def rt272:Nat×Nat:=(135835896,1966450)
private def rt273:Nat×Nat:=(139046737,1918068)
private def rt274:Nat×Nat:=(102688828,2639931)
private def rt275:Nat×Nat:=(67042661,4118511)
private def rt276:Nat×Nat:=(61088545,4531659)
private def rt277:Nat×Nat:=(47364169,5884156)
private def rt278:Nat×Nat:=(133409830,2003007)
private def rt279:Nat×Nat:=(159428572,1656407)
private def rt280:Nat×Nat:=(77670841,3537221)
private def rt281:Nat×Nat:=(108388878,2497513)
private def rt282:Nat×Nat:=(146029534,1812849)
private def rt283:Nat×Nat:=(145001048,1828347)
private def rt284:Nat×Nat:=(143481641,1851242)
private def rt285:Nat×Nat:=(100599951,2700522)
private def rt286:Nat×Nat:=(146197353,1810321)
private def rt287:Nat×Nat:=(144203887,1840359)
private def rt288:Nat×Nat:=(146197424,1810320)
private def rt289:Nat×Nat:=(143963883,1843975)
private def rt290:Nat×Nat:=(56369256,4923386)
private def rt291:Nat×Nat:=(148480612,1781507)
private def rt292:Nat×Nat:=(148480683,1781506)
private def rt293:Nat×Nat:=(162034662,1626627)
private def rt294:Nat×Nat:=(162773832,1618181)
private def rt295:Nat×Nat:=(148597824,1780167)
private def rt296:Nat×Nat:=(148597895,1780167)
private def rt297:Nat×Nat:=(64632574,4276188)
private def rt298:Nat×Nat:=(148081892,1786063)
private def rt299:Nat×Nat:=(144618621,1834109)
private def rt300:Nat×Nat:=(78512660,3497264)
private def rt301:Nat×Nat:=(174171536,1499604)
private def rt302:Nat×Nat:=(49505743,5623985)
private def rt303:Nat×Nat:=(81182734,3375711)
private def rt304:Nat×Nat:=(121989377,2204698)
private def rt305:Nat×Nat:=(281658302,882565)
private def rt306:Nat×Nat:=(119544563,2251668)
private def rt307:Nat×Nat:=(129704208,2058844)
private def rt308:Nat×Nat:=(135856678,1966137)
private def rt309:Nat×Nat:=(142330730,1868584)
private def rt310:Nat×Nat:=(143119346,1856701)
private def rt311:Nat×Nat:=(166454024,1576128)
private def rt312:Nat×Nat:=(118038752,2280598)
private def rt313:Nat×Nat:=(173161597,1507974)
private def rt314:Nat×Nat:=(174213553,1499256)
private def rt315:Nat×Nat:=(199466386,1289971)
private def rt316:Nat×Nat:=(174881860,1493717)
private def rt317:Nat×Nat:=(219745677,1166262)
private def rt318:Nat×Nat:=(172713228,1511690)
private def rt319:Nat×Nat:=(96040320,2832781)
private def rt320:Nat×Nat:=(90515723,3016663)
private def rt321:Nat×Nat:=(103412456,2618941)
private def rt322:Nat×Nat:=(155422436,1702184)
private def rt323:Nat×Nat:=(234208393,1084539)
private def rt324:Nat×Nat:=(73344316,3752724)
private def rt325:Nat×Nat:=(92647763,2942772)
private def rt326:Nat×Nat:=(70215956,3923603)
private def rt327:Nat×Nat:=(94259699,2886907)
private def rt328:Nat×Nat:=(70970726,3882376)
private def rt329:Nat×Nat:=(100247854,2710735)
private def rt330:Nat×Nat:=(73774608,3729220)
private def rt331:Nat×Nat:=(130527287,2046442)
private def rt332:Nat×Nat:=(92001008,2965187)
private def rt333:Nat×Nat:=(94597081,2875215)
private def rt334:Nat×Nat:=(109613929,2468286)
private def rt335:Nat×Nat:=(111047341,2434087)
private def rt336:Nat×Nat:=(182215017,1432943)
private def rt337:Nat×Nat:=(108794361,2487839)
private def rt338:Nat×Nat:=(65390488,4222797)
private def rt339:Nat×Nat:=(67900916,4065057)
private def rt340:Nat×Nat:=(84644836,3234422)
private def rt341:Nat×Nat:=(109834992,2463011)
private def rt342:Nat×Nat:=(88334343,3092263)
private def rt343:Nat×Nat:=(140409356,1897536)
private def rt344:Nat×Nat:=(140409427,1897535)
private def rt345:Nat×Nat:=(66624760,4144539)
private def rt346:Nat×Nat:=(67908827,4064564)
private def rt347:Nat×Nat:=(69371662,3973455)
private def rt348:Nat×Nat:=(317508632,756518)
private def rt349:Nat×Nat:=(177849202,1469125)
private def rt350:Nat×Nat:=(175771494,1486344)
private def rt351:Nat×Nat:=(227938742,1119967)
private def rt352:Nat×Nat:=(73533394,3742396)
private def rt353:Nat×Nat:=(88555155,3084610)
private def rt354:Nat×Nat:=(88658038,3081045)
private def rt355:Nat×Nat:=(106901460,2533000)
private def rt356:Nat×Nat:=(107495869,2518819)
private def rt357:Nat×Nat:=(112015867,2410980)
private def rt358:Nat×Nat:=(128651211,2076711)
private def rt359:Nat×Nat:=(108342645,2498616)
private def rt360:Nat×Nat:=(146507310,1805650)
private def rt361:Nat×Nat:=(144145889,1841233)
private def rt362:Nat×Nat:=(93230347,2922582)
private def rt363:Nat×Nat:=(146507381,1805649)
private def rt364:Nat×Nat:=(143859146,1845553)
private def rt365:Nat×Nat:=(90435654,3019438)
private def rt366:Nat×Nat:=(147838194,1788848)
private def rt367:Nat×Nat:=(147838265,1788847)
private def rt368:Nat×Nat:=(97445442,2792023)
private def rt369:Nat×Nat:=(97912762,2778468)
private def rt370:Nat×Nat:=(148480685,1781506)
private def rt371:Nat×Nat:=(103193266,2625299)
private def rt372:Nat×Nat:=(116347546,2313090)
private def rt373:Nat×Nat:=(148081963,1786062)
private def rt374:Nat×Nat:=(99225190,2740399)
private def rt375:Nat×Nat:=(101823010,2665045)
private def rt376:Nat×Nat:=(97314452,2795823)
private def rt377:Nat×Nat:=(82504833,3321756)
private def rt378:Nat×Nat:=(89881416,3038646)
private def rt379:Nat×Nat:=(100522810,2702760)
private def rt380:Nat×Nat:=(101211730,2682777)
private def rt381:Nat×Nat:=(106441024,2543985)
private def rt382:Nat×Nat:=(125446808,2138274)
private def rt383:Nat×Nat:=(99952694,2719297)
private def rt384:Nat×Nat:=(78946099,3476690)
private def rt385:Nat×Nat:=(84331448,3247212)
private def rt386:Nat×Nat:=(85360625,3205211)
private def rt387:Nat×Nat:=(87384205,3125192)
private def rt388:Nat×Nat:=(85856232,3184985)
private def rt389:Nat×Nat:=(75164523,3656183)
private def rt390:Nat×Nat:=(76333027,3600720)
private def rt391:Nat×Nat:=(77785992,3531755)
private def rt392:Nat×Nat:=(65768133,4197891)
private def rt393:Nat×Nat:=(80285455,3413118)
private def rt394:Nat×Nat:=(80830979,3390066)
private def rt395:Nat×Nat:=(87092117,3135315)
private def rt396:Nat×Nat:=(102610480,2642204)
private def rt397:Nat×Nat:=(56224555,4936159)
private def rt398:Nat×Nat:=(64645855,4275252)
private def rt399:Nat×Nat:=(61335923,4512089)
private def rt400:Nat×Nat:=(66539250,4149865)
private def rt401:Nat×Nat:=(147768663,1789642)
private def rt402:Nat×Nat:=(67988344,4059612)
private def rt403:Nat×Nat:=(67790902,4071909)
private def rt404:Nat×Nat:=(67534021,4087908)
private def rt405:Nat×Nat:=(67876382,4066585)
private def rt406:Nat×Nat:=(69648418,3956218)
private def rt407:Nat×Nat:=(73776577,3729113)
private def rt408:Nat×Nat:=(82319786,3329308)
private def rt409:Nat×Nat:=(68999883,3996611)
private def rt410:Nat×Nat:=(70914456,3885449)
private def rt411:Nat×Nat:=(70979096,3881919)
private def rt412:Nat×Nat:=(67368162,4098238)
private def rt413:Nat×Nat:=(71733830,3840693)
private def rt414:Nat×Nat:=(82199367,3334222)
private def rt415:Nat×Nat:=(85071157,3217024)
private def rt416:Nat×Nat:=(97494410,2790603)
private def rt417:Nat×Nat:=(83800078,3268897)
private def rt418:Nat×Nat:=(85235339,3210324)
private def rt419:Nat×Nat:=(81667550,3355925)
private def rt420:Nat×Nat:=(86166133,3172338)
private def rt421:Nat×Nat:=(82147925,3336321)
private def rt422:Nat×Nat:=(88418566,3089344)
private def rt423:Nat×Nat:=(101572968,2672298)
private def rt424:Nat×Nat:=(84450612,3242349)
private def rt425:Nat×Nat:=(87048431,3136829)
private def rt426:Nat×Nat:=(82539874,3320326)
private def rt427:Nat×Nat:=(84141488,3254964)
private def rt428:Nat×Nat:=(77554639,3542736)
private def rt429:Nat×Nat:=(74789508,3673984)
private def rt430:Nat×Nat:=(79136390,3467658)
private def rt431:Nat×Nat:=(80346969,3410198)
private def rt432:Nat×Nat:=(80183702,3417947)
private def rt433:Nat×Nat:=(79967426,3428213)
private def rt434:Nat×Nat:=(80255577,3414536)
private def rt435:Nat×Nat:=(81733803,3353222)
private def rt436:Nat×Nat:=(85182484,3212481)
private def rt437:Nat×Nat:=(94859867,2867022)
private def rt438:Nat×Nat:=(81192013,3375332)
private def rt439:Nat×Nat:=(84000407,3260722)
private def rt440:Nat×Nat:=(82845456,3307855)
private def rt441:Nat×Nat:=(80035996,3424958)
private def rt442:Nat×Nat:=(83475965,3282124)
private def rt443:Nat×Nat:=(82727394,3312673)
private def rt444:Nat×Nat:=(82727399,3312673)
private def rt445:Nat×Nat:=(141832325,1876094)
private def rt446:Nat×Nat:=(98748123,2754237)
private def rt447:Nat×Nat:=(143961399,1844013)
private def rt448:Nat×Nat:=(144234943,1839891)
private def rt449:Nat×Nat:=(132755461,2012867)
private def rt450:Nat×Nat:=(137372545,1943296)
private def rt451:Nat×Nat:=(168577463,1551864)
private def rt452:Nat×Nat:=(136267370,1959949)
private def rt453:Nat×Nat:=(139775163,1907092)
private def rt454:Nat×Nat:=(136544926,1955766)
private def rt455:Nat×Nat:=(135072651,1977951)
private def rt456:Nat×Nat:=(69350727,3974759)
private def rt457:Nat×Nat:=(118445457,2272784)
private def rt458:Nat×Nat:=(118509385,2271556)
private def rt459:Nat×Nat:=(60967165,4541261)
private def rt460:Nat×Nat:=(57940582,4784677)
private def rt461:Nat×Nat:=(87409312,3124322)
private def rt462:Nat×Nat:=(69859223,3943089)
private def rt463:Nat×Nat:=(113548435,2374416)
private def rt464:Nat×Nat:=(114894878,2342292)
private def rt465:Nat×Nat:=(122925039,2186722)
private def rt466:Nat×Nat:=(109610463,2468368)
private def rt467:Nat×Nat:=(70061972,3932014)
private def rt468:Nat×Nat:=(78807075,3483289)
private def rt469:Nat×Nat:=(64631246,4276281)
private def rt470:Nat×Nat:=(69180763,3985345)
private def rt471:Nat×Nat:=(64502410,4285357)
private def rt472:Nat×Nat:=(101749844,2667168)
private def rt473:Nat×Nat:=(76419129,3596633)
private def rt474:Nat×Nat:=(79851610,3433710)
private def rt475:Nat×Nat:=(74332179,3698765)
private def rt476:Nat×Nat:=(75913564,3620630)
private def rt477:Nat×Nat:=(69932307,3939097)
private def rt478:Nat×Nat:=(78660240,3490259)
private def rt479:Nat×Nat:=(64603929,4278206)
private def rt480:Nat×Nat:=(64498607,4285625)
private def rt481:Nat×Nat:=(245057255,1023236)
private def rt482:Nat×Nat:=(143934115,1844424)
private def rt483:Nat×Nat:=(135210831,1975869)
private def rt484:Nat×Nat:=(122245414,2199779)
private def rt485:Nat×Nat:=(90140528,3029666)
private def rt486:Nat×Nat:=(252724543,984295)
private def rt487:Nat×Nat:=(106895670,2533138)
private def rt488:Nat×Nat:=(106443030,2543937)
private def rt489:Nat×Nat:=(84387016,3244944)
private def rt490:Nat×Nat:=(80121078,3420920)
private def rt491:Nat×Nat:=(86681136,3151321)
private def rt492:Nat×Nat:=(86859276,3144051)
private def rt493:Nat×Nat:=(93097985,2927169)
private def rt494:Nat×Nat:=(99489113,2732744)
private def rt495:Nat×Nat:=(88041197,3102423)
private def rt496:Nat×Nat:=(91248895,2991253)
private def rt497:Nat×Nat:=(92391593,2951651)
private def rt498:Nat×Nat:=(87737714,3112941)
private def rt499:Nat×Nat:=(93364317,2917939)
private def rt500:Nat×Nat:=(105938606,2555972)
private def rt501:Nat×Nat:=(90995050,3000051)
private def rt502:Nat×Nat:=(99290990,2738490)
private def rt503:Nat×Nat:=(97008413,2804700)
private def rt504:Nat×Nat:=(113395682,2378060)
private def rt505:Nat×Nat:=(106864841,2533874)
private def rt506:Nat×Nat:=(84911832,3223526)
private def rt507:Nat×Nat:=(98835159,2751713)
private def rt508:Nat×Nat:=(91488273,2982957)
private def rt509:Nat×Nat:=(92624222,2943588)
private def rt510:Nat×Nat:=(101892975,2663016)
private def rt511:Nat×Nat:=(107126863,2527622)
private def rt512:Nat×Nat:=(99749807,2725182)
private def rt513:Nat×Nat:=(99265242,2739237)
private def rt514:Nat×Nat:=(91057581,2997884)
private def rt515:Nat×Nat:=(107163444,2526750)
private def rt516:Nat×Nat:=(126241734,2123002)
private def rt517:Nat×Nat:=(95525864,2847704)
private def rt518:Nat×Nat:=(100864824,2692839)
private def rt519:Nat×Nat:=(93586709,2910231)
private def rt520:Nat×Nat:=(91550513,2980800)
private def rt521:Nat×Nat:=(128282213,2083800)
private def rt522:Nat×Nat:=(94591906,2875394)
private def rt523:Nat×Nat:=(75637108,3633752)
private def rt524:Nat×Nat:=(176966768,1476439)
private def rt525:Nat×Nat:=(100085421,2715447)
private def rt526:Nat×Nat:=(87193699,3131794)
private def rt527:Nat×Nat:=(84090248,3257055)
private def rt528:Nat×Nat:=(89025845,3068298)
private def rt529:Nat×Nat:=(70835601,3889757)
private def rt530:Nat×Nat:=(66569663,4147970)
private def rt531:Nat×Nat:=(73655163,3735745)
private def rt532:Nat×Nat:=(74761624,3675307)
private def rt533:Nat×Nat:=(79823235,3435057)
private def rt534:Nat×Nat:=(85669099,3192622)
private def rt535:Nat×Nat:=(74486625,3690328)
private def rt536:Nat×Nat:=(79043548,3472065)
private def rt537:Nat×Nat:=(74365275,3696957)
private def rt538:Nat×Nat:=(77243909,3557485)
private def rt539:Nat×Nat:=(75050014,3661619)
private def rt540:Nat×Nat:=(71781496,3838089)
private def rt541:Nat×Nat:=(82061148,3339863)
private def rt542:Nat×Nat:=(85105702,3215614)
private def rt543:Nat×Nat:=(79825763,3434937)
private def rt544:Nat×Nat:=(81699718,3354613)
private def rt545:Nat×Nat:=(82344243,3328310)
private def rt546:Nat×Nat:=(89569641,3049451)
private def rt547:Nat×Nat:=(78337271,3505588)
private def rt548:Nat×Nat:=(77197275,3559699)
private def rt549:Nat×Nat:=(73020183,3770429)
private def rt550:Nat×Nat:=(78281478,3508237)
private def rt551:Nat×Nat:=(74763103,3675237)
private def rt552:Nat×Nat:=(83060767,3299068)
private def rt553:Nat×Nat:=(90404994,3020500)
private def rt554:Nat×Nat:=(79108847,3468966)
private def rt555:Nat×Nat:=(77551828,3542870)
private def rt556:Nat×Nat:=(77522087,3544281)
private def rt557:Nat×Nat:=(75058510,3661215)
private def rt558:Nat×Nat:=(83060738,3299069)
private def rt559:Nat×Nat:=(90404975,3020501)
private def rt560:Nat×Nat:=(79143844,3467304)
private def rt561:Nat×Nat:=(77551826,3542870)
private def rt562:Nat×Nat:=(76615190,3587327)
private def rt563:Nat×Nat:=(119038818,2261385)
private def rt564:Nat×Nat:=(94167109,2890116)
private def rt565:Nat×Nat:=(129745966,2058215)
private def rt566:Nat×Nat:=(135885246,1965707)
private def rt567:Nat×Nat:=(53031188,5240407)
private def rt568:Nat×Nat:=(72291641,3810224)
private def rt569:Nat×Nat:=(99787078,2724101)
private def rt570:Nat×Nat:=(92118244,2961124)
private def rt571:Nat×Nat:=(94010764,2895535)
private def rt572:Nat×Nat:=(248675046,1002794)
private def rt573:Nat×Nat:=(96545623,2818124)
private def rt574:Nat×Nat:=(247113556,1011617)
private def rt575:Nat×Nat:=(119866620,2245481)
private def rt576:Nat×Nat:=(73762507,3729881)
private def rt577:Nat×Nat:=(130670511,2044284)
private def rt578:Nat×Nat:=(64475597,4287246)
private def rt579:Nat×Nat:=(121370086,2216596)
private def rt580:Nat×Nat:=(79900667,3431382)
private def rt581:Nat×Nat:=(138844982,1921108)
private def rt582:Nat×Nat:=(91084913,2996936)
private def rt583:Nat×Nat:=(84349284,3246484)
private def rt584:Nat×Nat:=(104779187,2583634)
private def rt585:Nat×Nat:=(129031206,2069410)
private def rt586:Nat×Nat:=(89541111,3050440)
private def rt587:Nat×Nat:=(97882236,2779353)
private def rt588:Nat×Nat:=(102347026,2649846)
private def rt589:Nat×Nat:=(89434638,3054130)
private def rt590:Nat×Nat:=(144641643,1833763)
private def rt591:Nat×Nat:=(135210784,1975870)
private def rt592:Nat×Nat:=(122245371,2199780)
private def rt593:Nat×Nat:=(90140497,3029667)
private def rt594:Nat×Nat:=(184802707,1411498)
private def rt595:Nat×Nat:=(98051232,2774451)
private def rt596:Nat×Nat:=(120025088,2242436)
private def rt597:Nat×Nat:=(92097116,2961856)
private def rt598:Nat×Nat:=(106218613,2549292)
private def rt599:Nat×Nat:=(106962738,2531538)
private def rt600:Nat×Nat:=(108330841,2498898)
private def rt601:Nat×Nat:=(95567288,2846502)
private def rt602:Nat×Nat:=(105054820,2577058)
private def rt603:Nat×Nat:=(89798864,3041507)
private def rt604:Nat×Nat:=(79156133,3466721)
private def rt605:Nat×Nat:=(232497599,1094206)
private def rt606:Nat×Nat:=(139642193,1909096)
private def rt607:Nat×Nat:=(137497796,1941408)
private def rt608:Nat×Nat:=(139642264,1909095)
private def rt609:Nat×Nat:=(138301080,1929304)
private def rt610:Nat×Nat:=(137214085,1945683)
private def rt611:Nat×Nat:=(138301151,1929303)
private def rt612:Nat×Nat:=(94426871,2881114)
private def rt613:Nat×Nat:=(104500948,2590272)
private def rt614:Nat×Nat:=(128625348,2077207)
private def rt615:Nat×Nat:=(89773072,3042401)
private def rt616:Nat×Nat:=(97903656,2778732)
private def rt617:Nat×Nat:=(101864480,2663843)
private def rt618:Nat×Nat:=(89424143,3054494)
private def rt619:Nat×Nat:=(141887982,1875256)
private def rt620:Nat×Nat:=(128282290,2083798)
private def rt621:Nat×Nat:=(94591962,2875392)
private def rt622:Nat×Nat:=(137388786,1943051)
private def rt623:Nat×Nat:=(148710727,1778877)
private def rt624:Nat×Nat:=(67392631,4096714)
private def rt625:Nat×Nat:=(119515396,2252229)
private def rt626:Nat×Nat:=(82767260,3311046)
private def rt627:Nat×Nat:=(162249893,1624168)
private def rt628:Nat×Nat:=(281712968,882373)
private def rt629:Nat×Nat:=(154363401,1714285)
private def rt630:Nat×Nat:=(163984989,1604341)
private def rt631:Nat×Nat:=(173281081,1506984)
private def rt632:Nat×Nat:=(188292255,1382578)
private def rt633:Nat×Nat:=(151326160,1748991)
private def rt634:Nat×Nat:=(180092976,1450530)
private def rt635:Nat×Nat:=(157305492,1680667)
private def rt636:Nat×Nat:=(169077515,1546150)
private def rt637:Nat×Nat:=(157799803,1675018)
private def rt638:Nat×Nat:=(148353882,1782955)
private def rt639:Nat×Nat:=(144881106,1830154)
private def rt640:Nat×Nat:=(70846454,3889164)
private def rt641:Nat×Nat:=(148353953,1782954)
private def rt642:Nat×Nat:=(148558093,1780621)
private def rt643:Nat×Nat:=(144947754,1829150)
private def rt644:Nat×Nat:=(71898410,3831703)
private def rt645:Nat×Nat:=(148558164,1780621)
private def rt646:Nat×Nat:=(150921545,1753615)
private def rt647:Nat×Nat:=(145156148,1826010)
private def rt648:Nat×Nat:=(75187637,3655086)
private def rt649:Nat×Nat:=(153205070,1727521)
private def rt650:Nat×Nat:=(146547683,1805042)
private def rt651:Nat×Nat:=(97151243,2800557)
private def rt652:Nat×Nat:=(153205141,1727521)
private def rt653:Nat×Nat:=(148871281,1777043)
private def rt654:Nat×Nat:=(144990096,1828512)
private def rt655:Nat×Nat:=(72566717,3795199)
private def rt656:Nat×Nat:=(148871352,1777042)
private def rt657:Nat×Nat:=(149110140,1774313)
private def rt658:Nat×Nat:=(145178096,1825679)
private def rt659:Nat×Nat:=(75534059,3638643)
private def rt660:Nat×Nat:=(149110211,1774313)
private def rt661:Nat×Nat:=(148137236,1785431)
private def rt662:Nat×Nat:=(144852699,1830582)
private def rt663:Nat×Nat:=(70398085,3913655)
private def rt664:Nat×Nat:=(148137306,1785430)
private def rt665:Nat×Nat:=(80134167,3420299)
private def rt666:Nat×Nat:=(68342922,4037528)
private def rt667:Nat×Nat:=(90807712,3006543)
private def rt668:Nat×Nat:=(91086283,2996889)
private def rt669:Nat×Nat:=(104211675,2597173)
private def rt670:Nat×Nat:=(121877041,2206856)
private def rt671:Nat×Nat:=(90234485,3026410)
private def rt672:Nat×Nat:=(99100709,2744010)
private def rt673:Nat×Nat:=(90801275,3006766)
private def rt674:Nat×Nat:=(92404505,2951203)
private def rt675:Nat×Nat:=(104595770,2588010)
private def rt676:Nat×Nat:=(149464351,1770266)
private def rt677:Nat×Nat:=(94688416,2872049)
private def rt678:Nat×Nat:=(112050620,2410151)
private def rt679:Nat×Nat:=(93999081,2895940)
private def rt680:Nat×Nat:=(89415835,3054782)
private def rt681:Nat×Nat:=(90926529,3002425)
private def rt682:Nat×Nat:=(148480614,1781507)
private def rt683:Nat×Nat:=(107996680,2506870)
private def rt684:Nat×Nat:=(144729260,1832442)
private def rt685:Nat×Nat:=(137023728,1948552)
private def rt686:Nat×Nat:=(138838117,1921212)
private def rt687:Nat×Nat:=(137648252,1939141)
private def rt688:Nat×Nat:=(159954079,1650402)
private def rt689:Nat×Nat:=(138838188,1921211)
private def rt690:Nat×Nat:=(137791596,1936981)
private def rt691:Nat×Nat:=(137298234,1944415)
private def rt692:Nat×Nat:=(54632824,5083536)
private def rt693:Nat×Nat:=(150752924,1755542)
private def rt694:Nat×Nat:=(137791667,1936980)
private def rt695:Nat×Nat:=(105647555,2562916)
private def rt696:Nat×Nat:=(139886523,1905414)
private def rt697:Nat×Nat:=(139886594,1905413)
private def rt698:Nat×Nat:=(102780788,2637264)
private def rt699:Nat×Nat:=(142693186,1863122)
private def rt700:Nat×Nat:=(138115324,1932103)
private def rt701:Nat×Nat:=(67529557,4088186)
private def rt702:Nat×Nat:=(142693256,1863121)
private def rt703:Nat×Nat:=(140528943,1895734)
private def rt704:Nat×Nat:=(140529014,1895733)
private def rt705:Nat×Nat:=(107943150,2508147)
private def rt706:Nat×Nat:=(129579233,2060727)
private def rt707:Nat×Nat:=(140130221,1901742)
private def rt708:Nat×Nat:=(140130291,1901741)
private def rt709:Nat×Nat:=(104964991,2579201)
private def rt710:Nat×Nat:=(108245047,2500945)
private def rt711:Nat×Nat:=(103153521,2626452)
private def rt712:Nat×Nat:=(90733078,3009130)
private def rt713:Nat×Nat:=(92285380,2955332)
private def rt714:Nat×Nat:=(104068230,2600596)
private def rt715:Nat×Nat:=(146892805,1799841)
private def rt716:Nat×Nat:=(94316172,2884950)
private def rt717:Nat×Nat:=(113150569,2383908)
private def rt718:Nat×Nat:=(92760055,2938881)
private def rt719:Nat×Nat:=(89498585,3051914)
private def rt720:Nat×Nat:=(103154641,2626420)
private def rt721:Nat×Nat:=(141269102,1884581)
private def rt722:Nat×Nat:=(93594716,2909954)
private def rt723:Nat×Nat:=(112989346,2387754)
private def rt724:Nat×Nat:=(92872310,2934990)
private def rt725:Nat×Nat:=(151041960,1752239)
private def rt726:Nat×Nat:=(75338257,3647937)
private def rt727:Nat×Nat:=(82017762,3341633)
private def rt728:Nat×Nat:=(89863534,3039266)
private def rt729:Nat×Nat:=(92639413,2943062)
private def rt730:Nat×Nat:=(98097379,2773113)
private def rt731:Nat×Nat:=(134094745,1992686)
private def rt732:Nat×Nat:=(93976156,2896734)
private def rt733:Nat×Nat:=(98564769,2759556)
private def rt734:Nat×Nat:=(86968932,3139584)
private def rt735:Nat×Nat:=(93970512,2896930)
private def rt736:Nat×Nat:=(104539965,2589341)
private def rt737:Nat×Nat:=(120698197,2229505)
private def rt738:Nat×Nat:=(89789335,3041837)
private def rt739:Nat×Nat:=(97904612,2778704)
private def rt740:Nat×Nat:=(102384875,2648748)
private def rt741:Nat×Nat:=(89453919,3053462)
private def rt742:Nat×Nat:=(89339606,3057424)
private def rt743:Nat×Nat:=(90812843,3006365)
private def rt744:Nat×Nat:=(107721613,2513433)
private def rt745:Nat×Nat:=(149630353,1768369)
private def rt746:Nat×Nat:=(95168891,2858058)
private def rt747:Nat×Nat:=(103584178,2613960)
private def rt748:Nat×Nat:=(88990188,3069533)
private def rt749:Nat×Nat:=(138120527,1932025)
private def rt750:Nat×Nat:=(138120598,1932024)
private def rt751:Nat×Nat:=(97175181,2799863)
private def rt752:Nat×Nat:=(131915894,2025518)
private def rt753:Nat×Nat:=(91615183,2978559)
private def rt754:Nat×Nat:=(97718119,2784114)
private def rt755:Nat×Nat:=(147768592,1789643)
private def rt756:Nat×Nat:=(90901607,3003289)
private def rt757:Nat×Nat:=(91206119,2992736)
private def rt758:Nat×Nat:=(121826232,2207833)
private def rt759:Nat×Nat:=(96463763,2820498)
private def rt760:Nat×Nat:=(167150669,1568168)
private def rt761:Nat×Nat:=(161196553,1636204)
private def rt762:Nat×Nat:=(87891641,3107606)
private def rt763:Nat×Nat:=(97175202,2799862)
private def rt764:Nat×Nat:=(128588155,2077922)
private def rt765:Nat×Nat:=(93066219,2928270)
private def rt766:Nat×Nat:=(97705948,2784467)
private def rt767:Nat×Nat:=(87725345,3113369)
private def rt768:Nat×Nat:=(107996286,2506880)
private def rt769:Nat×Nat:=(90908757,3003041)
private def rt770:Nat×Nat:=(91215251,2992419)
private def rt771:Nat×Nat:=(116975850,2301019)
private def rt772:Nat×Nat:=(91506803,2982315)
private def rt773:Nat×Nat:=(88522918,3085728)
private def rt774:Nat×Nat:=(99236670,2740066)
private def rt775:Nat×Nat:=(94271945,2886483)
private def rt776:Nat×Nat:=(81656912,3356360)
private def rt777:Nat×Nat:=(89088134,3066139)
private def rt778:Nat×Nat:=(112827763,2391610)
private def rt779:Nat×Nat:=(119028952,2261574)
private def rt780:Nat×Nat:=(134224847,1990726)
private def rt781:Nat×Nat:=(92734872,2939754)
private def rt782:Nat×Nat:=(98557303,2759772)
private def rt783:Nat×Nat:=(112727871,2393993)
private def rt784:Nat×Nat:=(81656837,3356363)
private def rt785:Nat×Nat:=(89088142,3066139)
private def rt786:Nat×Nat:=(134224794,1990727)
private def rt787:Nat×Nat:=(92719863,2940274)
private def rt788:Nat×Nat:=(98557295,2759772)
private def rt789:Nat×Nat:=(140449490,1896931)
private def rt790:Nat×Nat:=(103701329,2610562)
private def rt791:Nat×Nat:=(205798789,1245071)
private def rt792:Nat×Nat:=(67405038,4095941)
private def rt793:Nat×Nat:=(82770970,3310895)
private def rt794:Nat×Nat:=(98487424,2761799)
private def rt795:Nat×Nat:=(182186695,1433178)
private def rt796:Nat×Nat:=(157793206,1675094)
private def rt797:Nat×Nat:=(107693298,2514108)
private def rt798:Nat×Nat:=(94521129,2877847)
private def rt799:Nat×Nat:=(121574330,2212672)
private def rt800:Nat×Nat:=(133855920,1996285)
private def rt801:Nat×Nat:=(107576929,2516885)
private def rt802:Nat×Nat:=(184194578,1416538)
private def rt803:Nat×Nat:=(135820214,1966686)
private def rt804:Nat×Nat:=(131178100,2036635)
private def rt805:Nat×Nat:=(142020727,1873255)
private def rt806:Nat×Nat:=(128538997,2078866)
private def rt807:Nat×Nat:=(135059517,1978149)
private def rt808:Nat×Nat:=(114138797,2360331)
private def rt809:Nat×Nat:=(127498772,2098851)
private def rt810:Nat×Nat:=(138892685,1920390)
private def rt811:Nat×Nat:=(128050520,2088251)
private def rt812:Nat×Nat:=(134725333,1983184)
private def rt813:Nat×Nat:=(111624861,2420309)
private def rt814:Nat×Nat:=(208050042,1232350)
private def rt815:Nat×Nat:=(136183340,1961215)
private def rt816:Nat×Nat:=(138381649,1928090)
private def rt817:Nat×Nat:=(148144945,1785342)
private def rt818:Nat×Nat:=(129495361,2061991)
private def rt819:Nat×Nat:=(135713798,1968290)
private def rt820:Nat×Nat:=(138548958,1925569)
private def rt821:Nat×Nat:=(147198213,1796161)
private def rt822:Nat×Nat:=(129793262,2057502)
private def rt823:Nat×Nat:=(153746901,1721330)
private def rt824:Nat×Nat:=(165252613,1589857)
private def rt825:Nat×Nat:=(132166909,2021736)
private def rt826:Nat×Nat:=(137541497,1940750)
private def rt827:Nat×Nat:=(137080722,1947693)
private def rt828:Nat×Nat:=(139865195,1905736)
private def rt829:Nat×Nat:=(148514409,1781121)
private def rt830:Nat×Nat:=(129553056,2061122)
private def rt831:Nat×Nat:=(135753270,1967695)
private def rt832:Nat×Nat:=(140836006,1891107)
private def rt833:Nat×Nat:=(150231558,1761499)
private def rt834:Nat×Nat:=(129821208,2057081)
private def rt835:Nat×Nat:=(135936722,1964931)
private def rt836:Nat×Nat:=(137284525,1944622)
private def rt837:Nat×Nat:=(147212206,1796001)
private def rt838:Nat×Nat:=(129349703,2064186)
private def rt839:Nat×Nat:=(135614149,1969792)
private def rt840:Nat×Nat:=(77102692,3564188)
private def rt841:Nat×Nat:=(90589946,3014090)
private def rt842:Nat×Nat:=(90813343,3006348)
private def rt843:Nat×Nat:=(130654359,2044527)
private def rt844:Nat×Nat:=(124065515,2164811)
private def rt845:Nat×Nat:=(120593006,2231525)
private def rt846:Nat×Nat:=(77543771,3543252)
private def rt847:Nat×Nat:=(41046386,6810686)
private def rt848:Nat×Nat:=(107381001,2521559)
private def rt849:Nat×Nat:=(67310530,4101827)
private def rt850:Nat×Nat:=(149957806,1764627)
private def rt851:Nat×Nat:=(187837330,1386348)
private def rt852:Nat×Nat:=(149311051,1772018)
private def rt853:Nat×Nat:=(64221906,4305117)
private def rt854:Nat×Nat:=(110311408,2451645)
private def rt855:Nat×Nat:=(134033703,1993606)
private def rt856:Nat×Nat:=(121181161,2220226)
private def rt857:Nat×Nat:=(89355776,3056863)
private def rt858:Nat×Nat:=(194331602,1332526)
private def rt859:Nat×Nat:=(143294990,1854054)
private def rt860:Nat×Nat:=(122094569,2202677)
private def rt861:Nat×Nat:=(135990678,1964118)
private def rt862:Nat×Nat:=(139432723,1912252)
private def rt863:Nat×Nat:=(143293598,1854075)
private def rt864:Nat×Nat:=(141629557,1879150)
private def rt865:Nat×Nat:=(69940493,3938650)
private def rt866:Nat×Nat:=(152119376,1739927)
private def rt867:Nat×Nat:=(69437992,3969324)
private def rt868:Nat×Nat:=(36577389,7658193)
private def rt869:Nat×Nat:=(198713126,1296214)
private def rt870:Nat×Nat:=(98129909,2772169)
private def rt871:Nat×Nat:=(162773790,1618182)
private def rt872:Nat×Nat:=(88203298,3096805)
private def rt873:Nat×Nat:=(152846116,1731623)
private def rt874:Nat×Nat:=(110986906,2435529)
private def rt875:Nat×Nat:=(113341149,2379361)
private def rt876:Nat×Nat:=(201318939,1274618)
private def rt877:Nat×Nat:=(176309012,1481890)
private def rt878:Nat×Nat:=(156424051,1690739)
private def rt879:Nat×Nat:=(168130111,1556976)
private def rt880:Nat×Nat:=(197053295,1309970)
private def rt881:Nat×Nat:=(131368837,2033761)
private def rt882:Nat×Nat:=(248283617,1005006)
private def rt883:Nat×Nat:=(150921616,1753614)
private def rt884:Nat×Nat:=(92701956,2940894)
private def rt885:Nat×Nat:=(79122848,3468301)
private def rt886:Nat×Nat:=(79772689,3437456)
private def rt887:Nat×Nat:=(63553244,4352221)
private def rt888:Nat×Nat:=(177093258,1475390)
private def rt889:Nat×Nat:=(117379301,2293267)
private def rt890:Nat×Nat:=(115926271,2321183)
private def rt891:Nat×Nat:=(117399578,2292878)
private def rt892:Nat×Nat:=(115943530,2320852)
private def rt893:Nat×Nat:=(130626597,2044945)
private def rt894:Nat×Nat:=(113711020,2370537)
private def rt895:Nat×Nat:=(121600226,2212175)
private def rt896:Nat×Nat:=(115579143,2327852)
private def rt897:Nat×Nat:=(114579964,2349805)
private def rt898:Nat×Nat:=(150052601,1763544)
private def rt899:Nat×Nat:=(121708050,2210103)
private def rt900:Nat×Nat:=(118201897,2277464)
private def rt901:Nat×Nat:=(117237437,2295993)
private def rt902:Nat×Nat:=(120730686,2228880)
private def rt903:Nat×Nat:=(114928848,2341482)
private def rt904:Nat×Nat:=(115035379,2338940)
private def rt905:Nat×Nat:=(157557896,1677783)
private def rt906:Nat×Nat:=(48790017,5709005)
private def rt907:Nat×Nat:=(121917924,2206071)
private def rt908:Nat×Nat:=(138549191,1925565)
private def rt909:Nat×Nat:=(188178907,1383517)
private def rt910:Nat×Nat:=(130745507,2043154)
private def rt911:Nat×Nat:=(136569066,1955403)
private def rt912:Nat×Nat:=(153905019,1719523)
private def rt913:Nat×Nat:=(189105001,1375842)
private def rt914:Nat×Nat:=(151774991,1743863)
private def rt915:Nat×Nat:=(142681042,1863305)
private def rt916:Nat×Nat:=(173455389,1505539)
private def rt917:Nat×Nat:=(135666506,1969003)
private def rt918:Nat×Nat:=(165580346,1586112)
private def rt919:Nat×Nat:=(153875161,1719864)
private def rt920:Nat×Nat:=(73393759,3750023)
private def rt921:Nat×Nat:=(82559105,3319541)
private def rt922:Nat×Nat:=(110314467,2451572)
private def rt923:Nat×Nat:=(87713335,3113785)
private def rt924:Nat×Nat:=(143934065,1844425)
private def rt925:Nat×Nat:=(123120095,2182975)
private def rt926:Nat×Nat:=(204402989,1252958)
private def rt927:Nat×Nat:=(137590254,1940015)
private def rt928:Nat×Nat:=(148775632,1778136)
private def rt929:Nat×Nat:=(167369760,1565664)
private def rt930:Nat×Nat:=(76399343,3597573)
private def rt931:Nat×Nat:=(137303511,1944336)
private def rt932:Nat×Nat:=(139741300,1907602)
private def rt933:Nat×Nat:=(137983586,1934088)
private def rt934:Nat×Nat:=(75210042,3654023)
private def rt935:Nat×Nat:=(161168207,1636528)
private def rt936:Nat×Nat:=(138019422,1933548)
private def rt937:Nat×Nat:=(75954166,3618703)
private def rt938:Nat×Nat:=(241747318,1041940)
private def rt939:Nat×Nat:=(155422367,1702185)
private def rt940:Nat×Nat:=(137660088,1938963)
private def rt941:Nat×Nat:=(140528599,1895739)
private def rt942:Nat×Nat:=(137784297,1937091)
private def rt943:Nat×Nat:=(140528669,1895738)
private def rt944:Nat×Nat:=(141003107,1888589)
private def rt945:Nat×Nat:=(137765088,1937381)
private def rt946:Nat×Nat:=(141003178,1888588)
private def rt947:Nat×Nat:=(137745354,1937678)
private def rt948:Nat×Nat:=(141171019,1886059)
private def rt949:Nat×Nat:=(137926590,1934947)
private def rt950:Nat×Nat:=(141171089,1886058)
private def rt951:Nat×Nat:=(141656818,1878739)
private def rt952:Nat×Nat:=(137923986,1934986)
private def rt953:Nat×Nat:=(141656889,1878738)
private def rt954:Nat×Nat:=(151042049,1752238)
private def rt955:Nat×Nat:=(104269056,2595804)
private def rt956:Nat×Nat:=(98802790,2752651)
private def rt957:Nat×Nat:=(147101209,1797269)
private def rt958:Nat×Nat:=(145734218,1817299)
private def rt959:Nat×Nat:=(145081581,1827133)
private def rt960:Nat×Nat:=(88186354,3097392)
private def rt961:Nat×Nat:=(91823879,2971326)
private def rt962:Nat×Nat:=(178157778,1466568)
private def rt963:Nat×Nat:=(96351161,2823765)
private def rt964:Nat×Nat:=(249508294,998085)
private def rt965:Nat×Nat:=(100325469,2708484)
private def rt966:Nat×Nat:=(94104664,2892281)
private def rt967:Nat×Nat:=(97986309,2776335)
private def rt968:Nat×Nat:=(186563087,1396908)
private def rt969:Nat×Nat:=(239545482,1054381)
private def rt970:Nat×Nat:=(181083492,1442321)
private def rt971:Nat×Nat:=(149342241,1771661)
private def rt972:Nat×Nat:=(149342312,1771660)
private def rt973:Nat×Nat:=(145006747,1828261)
private def rt974:Nat×Nat:=(72829536,3780843)
private def rt975:Nat×Nat:=(217590283,1178442)
private def rt976:Nat×Nat:=(250037283,995096)
private def rt977:Nat×Nat:=(155422405,1702184)
private def rt978:Nat×Nat:=(155006996,1706931)
private def rt979:Nat×Nat:=(146517780,1805492)
private def rt980:Nat×Nat:=(155007066,1706930)
private def rt981:Nat×Nat:=(148711482,1778869)
private def rt982:Nat×Nat:=(144760977,1831964)
private def rt983:Nat×Nat:=(148711553,1778868)
private def rt984:Nat×Nat:=(149666643,1767954)
private def rt985:Nat×Nat:=(145027521,1827948)
private def rt986:Nat×Nat:=(149666714,1767953)
private def rt987:Nat×Nat:=(148008946,1786896)
private def rt988:Nat×Nat:=(144564930,1834918)
private def rt989:Nat×Nat:=(148009017,1786896)
private def rt990:Nat×Nat:=(238534405,1060095)
private def rt991:Nat×Nat:=(142500067,1866032)
private def rt992:Nat×Nat:=(138075304,1932706)
private def rt993:Nat×Nat:=(66897888,4127528)
private def rt994:Nat×Nat:=(142500138,1866031)
private def rt995:Nat×Nat:=(142877323,1860348)
private def rt996:Nat×Nat:=(138402373,1927778)
private def rt997:Nat×Nat:=(72060251,3822863)
private def rt998:Nat×Nat:=(142877394,1860347)
private def rt999:Nat×Nat:=(145191373,1825479)
private def rt1000:Nat×Nat:=(139773158,1907122)
private def rt1001:Nat×Nat:=(93696334,2906432)
private def rt1002:Nat×Nat:=(145191444,1825478)
private def rt1003:Nat×Nat:=(141208792,1885490)
private def rt1004:Nat×Nat:=(138213688,1930621)
private def rt1005:Nat×Nat:=(69082092,3991490)
private def rt1006:Nat×Nat:=(174818019,1494246)
private def rt1007:Nat×Nat:=(141208862,1885489)
private def rt1008:Nat×Nat:=(141150051,1886375)
private def rt1009:Nat×Nat:=(138421500,1927490)
private def rt1010:Nat×Nat:=(72362148,3806373)
private def rt1011:Nat×Nat:=(141150122,1886374)
private def rt1012:Nat×Nat:=(140185566,1900908)
private def rt1013:Nat×Nat:=(138098919,1932350)
private def rt1014:Nat×Nat:=(67270622,4104313)
private def rt1015:Nat×Nat:=(171801036,1519250)
private def rt1016:Nat×Nat:=(140185637,1900907)
private def rt1017:Nat×Nat:=(114165743,2359688)
private def rt1018:Nat×Nat:=(187292045,1390867)
private def rt1019:Nat×Nat:=(141887898,1875257)
private def rt1020:Nat×Nat:=(81636706,3357184)
private def rt1021:Nat×Nat:=(67725881,4075958)
private def rt1022:Nat×Nat:=(147437366,1793428)
private def rt1023:Nat×Nat:=(81940271,3344796)
private def rt1024:Nat×Nat:=(147437436,1793427)
private def rt1025:Nat×Nat:=(39886208,7013073)
private def rt1026:Nat×Nat:=(54874740,5059842)
private def rt1027:Nat×Nat:=(48983605,5686009)
private def rt1028:Nat×Nat:=(96017846,2833433)
private def rt1029:Nat×Nat:=(58244673,4757833)
private def rt1030:Nat×Nat:=(60823822,4552601)
private def rt1031:Nat×Nat:=(60015202,4616569)
private def rt1032:Nat×Nat:=(63778482,4336354)
private def rt1033:Nat×Nat:=(73885389,3723169)
private def rt1034:Nat×Nat:=(141983006,1873824)
private def rt1035:Nat×Nat:=(83469658,3282381)
private def rt1036:Nat×Nat:=(141983076,1873823)
private def rt1037:Nat×Nat:=(147001429,1798409)
private def rt1038:Nat×Nat:=(144053431,1842626)
private def rt1039:Nat×Nat:=(147001500,1798408)
private def rt1040:Nat×Nat:=(145660316,1818413)
private def rt1041:Nat×Nat:=(143769720,1846901)
private def rt1042:Nat×Nat:=(145660387,1818412)
private def rt1043:Nat×Nat:=(144215723,1840180)
private def rt1044:Nat×Nat:=(147887834,1788280)
private def rt1045:Nat×Nat:=(144339932,1838309)
private def rt1046:Nat×Nat:=(147887905,1788280)
private def rt1047:Nat×Nat:=(144300989,1838896)
private def rt1048:Nat×Nat:=(148530254,1780940)
private def rt1049:Nat×Nat:=(148530325,1780939)
private def rt1050:Nat×Nat:=(149282307,1772346)
private def rt1051:Nat×Nat:=(144836069,1830833)
private def rt1052:Nat×Nat:=(149282378,1772345)
private def rt1053:Nat×Nat:=(148199693,1784717)
private def rt1054:Nat×Nat:=(144426636,1837002)
private def rt1055:Nat×Nat:=(148199764,1784716)
private def rt1056:Nat×Nat:=(149567522,1769087)
private def rt1057:Nat×Nat:=(144596283,1834446)
private def rt1058:Nat×Nat:=(149567593,1769086)
private def rt1059:Nat×Nat:=(149873324,1765593)
private def rt1060:Nat×Nat:=(144660975,1833471)
private def rt1061:Nat×Nat:=(149873395,1765592)
private def rt1062:Nat×Nat:=(194919124,1327657)
private def rt1063:Nat×Nat:=(96843551,2809482)
private def rt1064:Nat×Nat:=(148271547,1783896)
private def rt1065:Nat×Nat:=(144624713,1834018)
private def rt1066:Nat×Nat:=(76985250,3569762)
private def rt1067:Nat×Nat:=(148271618,1783895)
private def rt1068:Nat×Nat:=(102725322,2638873)
private def rt1069:Nat×Nat:=(138842975,1921139)
private def rt1070:Nat×Nat:=(137647343,1939155)
private def rt1071:Nat×Nat:=(125631775,2134720)
private def rt1072:Nat×Nat:=(138843046,1921138)
private def rt1073:Nat×Nat:=(137408248,1942758)
private def rt1074:Nat×Nat:=(119346527,2255473)
private def rt1075:Nat×Nat:=(81573750,3359753)
private def rt1076:Nat×Nat:=(140478956,1896487)
private def rt1077:Nat×Nat:=(140479027,1896486)
private def rt1078:Nat×Nat:=(138257799,1929956)
private def rt1079:Nat×Nat:=(143593390,1849558)
private def rt1080:Nat×Nat:=(138301875,1929292)
private def rt1081:Nat×Nat:=(142837846,1860943)
private def rt1082:Nat×Nat:=(143593461,1849557)
private def rt1083:Nat×Nat:=(141121447,1886806)
private def rt1084:Nat×Nat:=(138600517,1924792)
private def rt1085:Nat×Nat:=(150688436,1756278)
private def rt1086:Nat×Nat:=(140722654,1892815)
private def rt1087:Nat×Nat:=(140722725,1892814)
private def rt1088:Nat×Nat:=(141753691,1877279)
private def rt1089:Nat×Nat:=(140778000,1891981)
private def rt1090:Nat×Nat:=(138297064,1929365)
private def rt1091:Nat×Nat:=(142711385,1862848)
private def rt1092:Nat×Nat:=(140778071,1891980)
private def rt1093:Nat×Nat:=(81573675,3359756)
private def rt1094:Nat×Nat:=(298427300,823607)
private def rt1095:Nat×Nat:=(169227761,1544433)
private def rt1096:Nat×Nat:=(167031921,1569525)
private def rt1097:Nat×Nat:=(143310544,1853820)
private def rt1098:Nat×Nat:=(143789670,1846600)
private def rt1099:Nat×Nat:=(143482038,1851236)
private def rt1100:Nat×Nat:=(143906995,1844832)
private def rt1101:Nat×Nat:=(143962038,1844003)
private def rt1102:Nat×Nat:=(146630576,1803793)
private def rt1103:Nat×Nat:=(146061019,1812375)
private def rt1104:Nat×Nat:=(143629986,1849006)
private def rt1105:Nat×Nat:=(144008211,1843307)
private def rt1106:Nat×Nat:=(124402478,2158338)
private def rt1107:Nat×Nat:=(187292156,1390866)
private def rt1108:Nat×Nat:=(257923561,966015)
private def rt1109:Nat×Nat:=(159307787,1657787)
private def rt1110:Nat×Nat:=(135788009,1967172)
private def rt1111:Nat×Nat:=(139447215,1912034)
private def rt1112:Nat×Nat:=(136268009,1959939)
private def rt1113:Nat×Nat:=(139775600,1907086)
private def rt1114:Nat×Nat:=(138936547,1919729)
private def rt1115:Nat×Nat:=(141601239,1879576)
private def rt1116:Nat×Nat:=(135935957,1964942)
private def rt1117:Nat×Nat:=(139548431,1910509)
private def rt1118:Nat×Nat:=(122431429,2196206)
private def rt1119:Nat×Nat:=(118512227,2271502)
private def rt1120:Nat×Nat:=(196480095,1314721)
private def rt1121:Nat×Nat:=(121356921,2216849)
private def rt1122:Nat×Nat:=(130775883,2042696)
private def rt1123:Nat×Nat:=(136589848,1955089)
private def rt1124:Nat×Nat:=(169650450,1539603)
private def rt1125:Nat×Nat:=(139058555,1917890)
private def rt1126:Nat×Nat:=(147472637,1793025)
private def rt1127:Nat×Nat:=(129390372,2063573)
private def rt1128:Nat×Nat:=(135641972,1969372)
private def rt1129:Nat×Nat:=(166744538,1572809)
private def rt1130:Nat×Nat:=(203675349,1257070)
private def rt1131:Nat×Nat:=(134030484,1993655)
private def rt1132:Nat×Nat:=(138244832,1930152)
private def rt1133:Nat×Nat:=(133542007,2001015)
private def rt1134:Nat×Nat:=(137910648,1935187)
private def rt1135:Nat×Nat:=(134986848,1979244)
private def rt1136:Nat×Nat:=(138899113,1920293)
private def rt1137:Nat×Nat:=(135284749,1974755)
private def rt1138:Nat×Nat:=(139102918,1917222)
private def rt1139:Nat×Nat:=(119784456,2247059)
private def rt1140:Nat×Nat:=(137658396,1938988)
private def rt1141:Nat×Nat:=(140726812,1892752)
private def rt1142:Nat×Nat:=(135044543,1978375)
private def rt1143:Nat×Nat:=(138938585,1919698)
private def rt1144:Nat×Nat:=(135312695,1974334)
private def rt1145:Nat×Nat:=(139122037,1916934)
private def rt1146:Nat×Nat:=(134841190,1981439)
private def rt1147:Nat×Nat:=(138799464,1921794)
private def rt1148:Nat×Nat:=(135917603,1965219)
private def rt1149:Nat×Nat:=(75272815,3651043)

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨vx1,![405211970651,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,141404127790,12952069680,0],
vx0,
![0,0,467977469,0],
![0,0,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,267293517,146191221],
![7342357999136,306898207272,123546988055,1928637649],
![0,332749395,497693027,0],
![33804119729130,739699483684,50204707544,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![339162332107,51041099754,8669967027,546762934]
    | 3 => ![693339279802,59411799342,14014070269,259534836]
    | 4 => ![594651716802,55292408863,12524991394,305435323]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![1387678259926,118380345744,21126235757,669985324]
    | 10 => vx7
    | 12 => ![1411822016453,118836372446,21497582523,658446579]
    | 13 => vx7
    | 15 => ![1501512495453,121000168540,22919300516,615585924]
    | 16 => ![1955037902453,135334493252,29585367329,462496920]
    | 17 => vx7
    | 18 => ![1377991248154,118197380104,20950723077,674614594]
    | 23 => vx20
    | 24 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt2,rt0,(170177637,1533579),(153859238,1720046),(113451731,2376723),(140396548,1897729),(69331600,3975951),rt2,rt0,(127070966,2107070),rt3,rt1,(316048330,761652),rt1,rt1,(162182690,1624936),rt1,rt2,(58004129,4779067),(30554447,9195399),(163776082,1606729),(101157122,2684361),rt183,rt133] [rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt57,rt266,rt266,rt266,rt93,rt93,rt93,rt266,rt93,rt93,rt93,rt266,rt93,rt93,rt564,rt564,rt183,rt133],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt3,rt4,rt1,rt0,(167432572,1564947),rt0,(102319891,2650633),rt0,rt2,rt2,rt3,rt1,rt3,rt0,rt0,(197341264,1307584),rt1,rt1,(70578490,3903801),(37306332,7506889),(170260701,1532630),(105162380,2574491),(128318354,2083105),(134908568,1980423)] [rt324,rt324,rt324,rt324,rt324,rt324,rt324,rt324,rt843,rt843,rt843,rt459,rt459,rt459,rt843,rt459,rt459,rt459,rt843,rt459,(61177347,4524634),(97895601,2778966),(97895601,2778966),(128318354,2083105),(134908568,1980423)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt3,rt1,rt1,(228587097,1116303),(206667791,1240161),(152391372,1736819),(188584353,1380157),(93128046,2926127),rt0,rt4,(146942226,1799097),rt1,rt0,rt3,rt0,rt0,rt0,rt0,rt1,(67074775,4116511),(35424989,7912044),(168453829,1553277),(104046356,2601118),(128024562,2088750),(134707575,1983452)] [rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt844,rt844,rt844,rt460,rt460,rt460,rt844,rt460,rt460,rt460,rt844,rt460,(58092199,4771293),(96856695,2809101),(96856695,2809101),(128024562,2088750),(134707575,1983452)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt2,rt4,rt1,rt0,rt2,rt0,rt1,rt845,rt6,rt0,(169876883,1537016),rt1,rt6,rt0,rt6,rt2,rt6,rt12,rt6,rt846,rt847,(173852708,1502247),rt848,rt268,rt269] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt123,rt66,rt66,rt66,rt123,rt66,rt66,rt66,rt123,rt66,rt849,rt270,rt270,rt268,rt269],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt3,(197334033,1307644),(244200896,1028075),rt845,rt0,rt1,(169876883,1537016),rt3,rt0,rt1,rt0,rt2,rt0,rt1,rt4,rt846,rt847,(173852708,1502247),rt848,rt268,rt269] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt123,rt66,rt66,rt66,rt123,rt66,rt66,rt66,rt123,rt66,rt849,rt270,rt270,rt268,rt269],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt0,rt1,rt4,rt3,rt1,(213396259,1202141),rt3,(130408811,2048227),rt1,rt2,(178073586,1467266),rt4,rt1,rt4,rt1,rt0,rt1,rt0,(305719264,797968),(81285325,3371524),(42818133,6523620),(175554322,1488144),(108432012,2496484),(129179082,2066757),(135497421,1971550)] [rt325,rt325,rt325,rt325,rt325,rt325,rt325,rt325,rt850,rt850,rt850,rt326,rt326,rt326,rt850,rt326,rt326,rt326,rt850,rt326,rt326,(100939300,2690679),(100939300,2690679),(129179082,2066757),(135497421,1971550)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt2,rt0,rt8,rt0,rt1,(197334033,1307644),rt2,rt845,rt3,rt8,(169876883,1537016),rt6,rt0,rt6,rt1,rt1,rt2,rt0,rt1,rt846,rt847,rt4,rt848,rt268,rt269] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt4,rt4,rt8,rt66,rt66,rt66,rt4,rt66,rt66,rt66,rt6,rt66,rt849,rt270,rt270,rt268,rt269],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt2,rt3,rt3,rt3,rt1,rt1,rt3,(132701074,2013687),rt0,rt4,(179987744,1451402),rt0,rt3,rt1,rt0,rt0,rt1,rt3,rt4,(82159082,3335866),(43278396,6452821),(175996367,1484481),(108705043,2489970),(129250957,2065674),(135546594,1970809)] [rt327,rt327,rt327,rt327,rt327,rt327,rt327,rt327,rt2,(151569741,1746208),rt2,rt328,rt328,rt328,rt2,rt328,rt328,rt328,(151569741,1746208),rt328,rt328,(101193464,2683306),(101193464,2683306),(129250957,2065674),(135546594,1970809)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt4,rt0,rt0,rt2,rt0,rt4,rt0,rt845,rt4,rt3,rt4,rt4,rt0,rt2,rt0,rt6,rt6,rt1,rt2,rt846,rt847,rt2,rt848,rt268,rt269] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt123,rt66,rt66,rt66,rt123,rt66,rt66,rt66,rt123,rt66,rt849,rt270,rt270,rt268,rt269],
quote90 11937 120999382439 4485854084 183111263 1425516 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt0,rt0,rt2,(141477112,1881447),rt1,rt0,rt2,rt0,rt2,rt0,rt8,rt0,rt12,rt4,rt4,(85504301,3199348),(44988221,6202676),(177638510,1470871),(109719321,2465771),(129517965,2061651),(135729263,1968057)] [rt329,rt329,rt329,rt329,rt329,rt329,rt329,rt329,rt905,rt905,rt905,rt330,rt330,rt330,rt2,rt330,rt330,rt330,rt905,rt330,rt330,(102137655,2655919),(102137655,2655919),(129517965,2061651),(135729263,1968057)],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt1,rt1,rt2,rt3,rt1,rt1,rt3,(182625670,1429540),rt2,rt4,rt0,rt1,rt0,rt1,rt2,rt4,rt0,rt2,rt0,(101189163,2683431),(53634045,5181360),(185942098,1402055),(114848074,2343409),(130868104,2041306),(136652940,1954139)] [rt331,rt331,rt331,rt331,rt331,rt331,rt331,rt331,rt851,rt851,rt851,rt461,rt461,rt461,rt851,rt461,rt461,rt461,rt851,rt461,(87952592,3105493),(106593993,2540336),(106912008,2532748),(130868104,2041306),(136652940,1954139)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,(197334033,1307644),rt2,rt845,rt4,rt0,rt2,rt1,rt0,rt2,rt1,rt4,rt1,rt0,rt2,rt846,rt847,rt2,rt848,rt268,rt269] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt123,rt66,rt66,rt66,rt123,rt66,rt66,rt66,rt123,rt66,rt849,rt270,rt270,rt268,rt269],
quote90 11937 118196593380 5249519863 168047697 1557918 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt3,(211623404,1212158),rt3,(129325399,2064552),rt4,rt1,rt0,rt0,rt1,rt0,rt3,rt1,rt4,rt0,rt3,(80872354,3388377),(42633462,6552027),(175376962,1489614),(108322464,2499098),(129150244,2067192),(135477692,1971848)] [rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt852,rt852,rt852,rt462,rt462,rt462,rt852,rt462,rt462,rt462,rt852,rt462,(69913121,3940145),(100837322,2693637),(100837322,2693637),(129150244,2067192),(135477692,1971848)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt3,rt1,rt10,rt3,rt3,(240521619,1048866),rt3,(146985420,1798592),rt0,rt3,(191915909,1352547),rt1,rt2,rt10,rt0,rt0,rt0,rt0,rt2,(87603938,3117577),(46448258,6003191),(179040753,1459250),(110585423,2445108),rt565,rt566] [rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt175,rt175,rt175,rt110,rt110,rt110,rt175,rt110,rt110,rt110,rt175,rt110,(76168871,3608512),(102904715,2633669),(102943909,2632532),rt565,rt566],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt10,rt3,rt3,rt10,rt1,rt1,rt1,(146985420,1798592),rt1,rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt0,rt0,rt0,(87603938,3117577),(46448258,6003191),(179040753,1459250),(110585423,2445108),rt565,rt566] [rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt175,rt175,rt175,rt110,rt110,rt110,rt175,rt110,rt110,rt110,rt175,rt110,(76168871,3608512),(102904715,2633669),(102943909,2632532),rt565,rt566],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,(240521619,1048866),rt1,(146985420,1798592),rt2,rt2,rt2,rt3,rt0,rt10,rt1,rt1,rt0,rt0,rt1,(87603938,3117577),(46448258,6003191),(179040753,1459250),(110585423,2445108),rt565,rt566] [rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt175,rt175,rt175,rt110,rt110,rt110,rt175,rt110,rt110,rt110,rt175,rt110,(76168871,3608512),(102904715,2633669),(102943909,2632532),rt565,rt566]]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718235368061596,46189231078998920,41545227038802432,53773898063938352,36377899080464832,50098585219039096,48305581749103280,55783943201876128⟩,⟨27718234859072580,42791050655896336,37120589195176352,48729552804941832,33517116809342632,45994144501013816,42054607224846184,51067782729459112⟩,⟨18741890515828676,35355003447822192,33802110723339140,41130722762615744,31382972128555920,39146951003702960,37225096614610856,43585099946113096⟩,⟨18741887853477612,33635397867948996,33802108060988076,40372144468129032,29583923597110960,38343308422696320,37225093952259792,42926781149448640⟩,⟨16275568459241060,31740917223540472,32432994279114548,38827740381641296,27414051755096936,36669079648283992,36100873744559424,41451340502854688⟩,⟨16275568209805252,31740916974104664,29201508865704044,37410375500585328,26148314767495688,36109060941490960,33776918161830328,40144375289104832⟩,⟨13820188047329502,28862833567273612,29201506058507188,35882713655955412,25267889683201592,33840565663409236,33424960793392988,38722729305788576⟩,⟨13820187233921294,28862832753865404,27278840493701768,35005227831461976,24313913733470704,33425753841989724,31978118958085100,37853522186614544⟩,⟨8853184298748937,28218858293758008,25356172649671420,33934426954673152,20144869164290512,32314742382069352,29807203243954308,36509146008353272⟩,⟨8853182142840457,26036808363763996,25356170493762940,32967860933412360,20144867008382032,30943486905847764,29807201088045828,35753995371949140⟩,⟨8853181686431449,26036807907354988,25356170037353932,32967860477003352,20144866551973024,30943486449438756,29807200631636820,35753994915540132⟩,⟨8593097405327157,23909308432132872,25138015106501684,32025457812796128,20144863656484300,29606511566644752,29807197736148096,35017722251568144⟩,⟨8593093877295477,23909304904101192,22380525294940916,29326395901110920,19289173739478016,29184492991612188,27765969646698508,33860806753476736⟩,⟨6044887248,17638536891944838,15145004693131680,22944983810872060,15010741340524902,22135303593446836,21371371407359184,26501513335843596⟩,⟨5867634632,6452259639496051,7292645597102429,13744899368963846,8655272477625379,15174579845760464,15947912207093174,22467219575228256⟩]
private theorem credit : claim92 pk2_28_28_28_0 mn introIndices startCap (flat92 56979989072474432) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg 56979989072474432 ≤ 94591945006444624 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 vx1 94591945006444624 := approve _ lg mn tickets _ success 56979989072474432 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_28_28_0 94591945006444624 ≤ 98816097843045839 := by decide +kernel
end pk2_28_28_28_0_v
namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨vx1,![945677330624,109439184760,769608959,386030275],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![438325332472,0,29994160140,0],
vx0,
![0,101577135100,0,0],
![0,0,0,702604733],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,560910502086,10663300127,47470646],
![6385792909612,0,98522687750,2736118649],
![0,18936915287,44682577146,0],
![33804119729130,566806518521,0,0],
![23136688578751,154921223870,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210934737,128838304904,18721401214,458202329]
  | some i => match i.val with
    | 1 => ![339162332019,51041107484,8669967048,546762999]
    | 3 => ![805804793802,56824507411,12098327610,319068019]
    | 4 => ![1471964133802,52578385776,19235937754,354778694]
    | 5 => ![2094334839955,131217734240,15954821594,562667710]
    | 7 => vx21
    | 9 => ![2231840862671,133067312960,22529753458,527080882]
    | 10 => vx21
    | 12 => ![2277692870347,134477526112,18775008397,515406040]
    | 13 => ![2094334839955,131217734240,16578821642,562667710]
    | 15 => ![2454536048947,138262834791,20667996758,477028172]
    | 16 => ![3350924648527,147315152898,24618835858,344581365]
    | 17 => vx21
    | 18 => ![2339107487426,133063880874,18068065005,501626882]
    | 23 => ![2454321402457,133006373309,18039292774,477073918]
    | 24 => ![2454321402457,133006373309,18039292774,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(188791468,1378441),rt2,rt0,(143023825,1858140),(129309216,2064796),(95349190,2852828),(191321600,1357472),(94479773,2879280),rt0,rt1,rt0,rt4,rt3,rt0,rt1,rt2,rt0,rt0,rt0,(106587934,2540480),rt906,(163776082,1606729),(101157122,2684361),rt183,rt133] [rt567,rt567,rt567,rt567,rt567,rt567,(67724338,4076054),(67724338,4076054),(105635182,2563211),(105635182,2563211),rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt564,rt564,rt183,rt133],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt2,rt1,rt0,(194968682,1327247),(176273060,1482188),(129979095,2054702),(234176107,1084722),(115642493,2326635),rt0,rt0,(251176521,989737),rt1,rt0,rt0,rt4,rt3,rt2,rt0,rt2,(114654665,2348023),(57685897,4807159),(172319827,1514950),(106434209,2544148),(128653162,2076673),(135137622,1976972)] [rt568,rt568,rt568,rt568,rt568,rt568,(82894075,3305871),(82894075,3305871),(124895634,2148863),(124895634,2148863),(97273095,2797022),rt333,rt333,rt333,(97273095,2797022),rt333,rt333,rt333,(97273095,2797022),rt333,rt333,(99079546,2744624),(99079546,2744624),(128653162,2076673),(135137622,1976972)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt3,rt1,rt0,rt2,(202076168,1268343),rt1,(159701815,1653284),rt2,rt2,rt3,rt0,rt1,rt2,rt0,rt1,rt2,rt3,rt0,(131449042,2032553),(70385291,3914354),(184516529,1413869),(113967564,2364416),(130636311,2044799),(136494362,1956528)] [rt569,rt569,rt569,rt569,rt569,rt569,(104597066,2587979),(104597066,2587979),(152391071,1736823),(152391071,1736823),(118687504,2268134),rt463,rt463,rt463,(118687504,2268134),rt463,rt463,rt463,(118687504,2268134),rt463,(115422373,2330864),(105464379,2567286),(106092342,2552304),(130636311,2044799),(136494362,1956528)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt6,rt0,rt8,rt2,rt1,rt161,rt4,rt4,rt1,rt2,rt4,rt0,rt4,rt6,rt4,rt12,rt8,rt907,rt853,(178597115,1462927),rt854,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt273,rt273,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt274,rt274,rt271,rt272],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt50,rt2,rt161,rt1,rt0,rt1,rt3,rt0,rt0,rt1,rt2,rt10,rt1,rt0,rt907,rt853,(178597115,1462927),rt854,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt273,rt273,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt274,rt274,rt271,rt272],
quote90 11937 133066504050 4305866649 190930042 1360717 0 0 0 0 0 0 [rt0,rt3,rt3,rt2,rt0,rt0,rt0,(175283337,1490390),rt0,rt3,rt3,rt1,rt0,rt3,rt3,rt1,rt1,rt1,rt1,(137388352,1943057),(66843266,4130930),(181114710,1442062),(111866413,2414546),(130083185,2053134),(136115949,1962230)] [rt570,rt570,rt570,rt570,rt570,rt570,(98624310,2757828),(98624310,2757828),(144722237,1832548),(144722237,1832548),(112714747,2394306),rt334,rt334,rt334,(112714747,2394306),rt334,rt334,rt334,(112714747,2394306),rt334,rt334,(104136382,2598970),(104136382,2598970),(130083185,2053134),(136115949,1962230)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt12,rt1,rt0,rt2,rt2,rt50,rt0,rt161,rt1,rt6,rt1,rt6,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt907,rt853,rt0,rt854,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt273,rt273,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt274,rt274,rt271,rt272],
quote90 11937 134476731276 4040590543 159110168 1660045 0 0 0 0 0 0 [rt2,rt3,rt1,rt1,rt1,(189646486,1371355),rt1,(152105898,1740081),rt1,rt0,rt1,rt2,rt1,rt3,rt0,rt0,rt2,rt10,rt4,(128553657,2078585),(67717369,4076489),(181954213,1435105),(112384937,2402175),(130219686,2051077),(136209334,1960823)] [rt571,rt571,rt571,rt571,rt571,rt571,(100098270,2715074),(100098270,2715074),(146614757,1804031),(146614757,1804031),(114188708,2359140),rt335,rt335,rt335,(114188708,2359140),rt335,rt335,rt335,(114188708,2359140),rt335,rt335,(104619075,2587454),(104619075,2587454),(130219686,2051077),(136209334,1960823)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt4,rt2,rt6,rt2,rt6,rt2,rt8,rt908,rt4,rt0,rt2,rt2,rt0,rt6,rt0,rt6,rt2,rt0,rt2,(123386159,2177863),rt853,rt0,rt854,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt273,rt273,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt274,rt274,rt271,rt272],
quote90 11937 138262037610 3820613317 175152444 1491475 0 0 0 0 0 0 [rt12,rt6,rt12,rt6,rt1,rt0,rt1,(163791012,1606558),rt0,rt0,rt0,rt0,rt2,rt4,rt6,rt2,rt6,rt2,rt6,(133007748,2009066),(71088634,3875935),(185192030,1408271),(114384791,2354462),(130746146,2043144),(136569503,1955396)] [rt39,rt39,rt39,rt39,rt39,rt39,rt184,rt184,(153913878,1719422),rt4,(119873519,2245348),rt464,rt464,rt464,(119873519,2245348),rt464,rt464,rt464,(119873519,2245348),rt464,(116575761,2308705),(105887670,2557187),(106480738,2543038),(130746146,2043144),(136569503,1955396)],
quote90 11625 147314363613 263854241 202924386 1261313 0 0 0 0 0 0 [rt1,rt0,rt2,rt2,rt10,rt572,rt2,rt909,rt4,rt0,rt0,rt0,rt3,rt1,rt2,rt1,rt0,rt2,rt2,(142303840,1868989),(88177025,3097715),(201603994,1272256),(124521723,2156047),(133414684,2002934),(138395142,1927887)] [rt40,rt40,rt40,rt40,rt40,rt40,rt185,rt185,(190911922,1360867),(190911922,1360867),(148688891,1779127),rt465,rt465,rt465,(148688891,1779127),rt465,rt465,rt465,(148688891,1779127),rt465,(144598413,1834414),(108412168,2496957),(115917202,2321357),(133414684,2002934),(138395142,1927887)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt2,rt6,rt8,rt50,rt1,rt161,rt8,rt1,rt1,rt0,rt1,rt0,rt2,rt6,rt1,rt3,rt2,rt907,rt853,(178597115,1462927),rt854,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt273,rt273,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt37,rt176,rt37,rt37,rt274,rt274,rt271,rt272],
quote90 11937 133063094473 4755954508 153119121 1728504 0 0 0 0 0 0 [rt4,rt0,rt1,rt0,rt4,(182505641,1430535),rt1,(147742049,1789946),rt3,rt1,rt3,rt0,rt1,rt3,rt1,rt1,rt0,rt0,rt0,(126890260,2110542),(68888152,4003569),(183078651,1425786),(113079452,2385605),(130402516,2048322),(136334415,1958938)] [rt573,rt573,rt573,rt573,rt573,rt573,(102072508,2657808),(102072508,2657808),(149149616,1773862),(149149616,1773862),(116162945,2316636),rt466,rt466,rt466,(116162945,2316636),rt466,rt466,rt466,(116162945,2316636),rt466,(112967266,2388281),(104226372,2596823),(105265599,2572029),(130402516,2048322),(136334415,1958938)],
quote90 11937 133005561046 1740544942 152875292 1731290 0 0 0 0 0 0 [rt10,rt3,rt0,rt0,rt574,rt336,rt0,rt186,rt2,rt1,rt0,rt3,rt1,rt1,rt1,rt0,rt1,rt1,rt4,(126822562,2111843),(71084543,3876159),(185188101,1408304),(114382364,2354520),rt910,rt911] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt912,rt912,rt575,rt187,rt187,rt187,rt575,rt187,rt187,rt187,rt575,rt187,(116569051,2308834),(104207987,2597261),(106478479,2543092),rt910,rt911],
quote90 11937 133005561046 359128455 152875292 1731290 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt574,rt336,rt3,rt186,rt2,rt1,rt1,rt1,rt2,rt2,rt2,rt2,rt2,rt4,rt0,(126822562,2111843),(71084543,3876159),(185188101,1408304),(114382364,2354520),rt910,rt911] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt912,rt912,rt575,rt187,rt187,rt187,rt575,rt187,rt187,rt187,rt575,rt187,(116569051,2308834),(104207987,2597261),(106478479,2543092),rt910,rt911],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt10,rt3,rt0,rt4,rt3,rt913,rt0,rt914,rt1,rt1,rt3,rt3,rt3,rt2,rt1,rt1,rt4,rt3,rt4,(128427523,2081008),(72874415,3778391),(186907122,1394057),(115444126,2330446),(131025015,2038942),(136760287,1952521)] [rt58,rt58,rt58,rt58,rt58,rt58,rt337,rt337,(157780267,1675242),(157780267,1675242),(122884798,2187495),rt37,rt37,rt37,(122884798,2187495),rt37,rt37,rt37,(122884798,2187495),rt37,(119504199,2252444),(104643839,2586863),(107466873,2519510),(131025015,2038942),(136760287,1952521)]]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180859729942592,51651855440879920,47007851400683432,59236522425819352,41840523442345832,55561209580920088,53768206110984272,61246567563757128⟩,⟨33180858359342728,48253674156166488,42583212695446496,54192176305211984,38979740309612752,51456768001283960,47517230725116328,56530406229729248⟩,⟨25097058203632516,35977419225704468,39264733192200376,46593345231476976,33706244667011964,43580006647430848,42687719083472080,49047722414974320⟩,⟨19492230742996708,34851204740946408,39264731514990112,45834767922131064,32055895657689660,42557983993300032,42687717406261816,48389404603450672⟩,⟨16558072667381740,32745608318657104,37467229657222296,43898908144846240,29304736275850152,40372652912253536,41287109153337392,46754051272609624⟩,⟨16072711448874942,32258988676634016,33285395807171720,41668245727525952,27856249322805368,39505940847262376,38253673453190920,45044868759713896⟩,⟨13904998555234784,29246742479768632,33285394027131456,40108206854684336,26949821552462764,36715546787752744,37871496469610720,43498509452760536⟩,⟨13904998270073608,29246742194607456,30862844307983192,38750523522658696,25862752684199252,36093146143592888,36035999943820816,42325629225155496⟩,⟨8243858418027990,26974042121289784,28440292861631552,37195537182949280,20971329733631832,34396363664510296,33354428671947356,40540848566669744⟩,⟨8243857872148466,24863598341239916,28440292315752028,36209030234667752,20971329187752308,32883683239095172,33354428126067832,39731110567863752⟩,⟨8243857657486554,24863598126578004,28440292101090116,36209030020005840,20971328973090396,32883683024433260,33354427911405920,39731110353201840⟩,⟨7161517806044281,22805914174866264,28440290302694460,35247184479268240,20856243738177564,31408818343490392,33354426113010264,38941614538202880⟩,⟨7161516302289837,22805912671111820,24893826716164988,33016470202707420,19841818091302136,30771564679097124,30798981806244044,37351887070350704⟩,⟨14862992628,15479489782656478,17800902213337102,24374848504029288,14769697038419394,22338334210642376,22970030475128516,28541986409565964⟩,⟨14711832008,5743984899726032,8663410250683760,14407380438577782,9134933533126472,14931623186737744,17798329071978224,23595018725589496⟩]
private theorem credit : claim92 p_24_24_24_0_0 mn introIndices startCap (flat92 62442615536470064) qs92 = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg 62442615536470064 ≤ 108943713965553465 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 vx1 108943713965553465 := approve _ lg mn tickets _ success 62442615536470064 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_24_24_24_0_0 108943713965553465 ≤ 113158794690667682 := by decide +kernel
end p_24_24_24_0_0_v
namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx22,
vx0,
![851853050415,13614159061,13321415137,0],
vx0,
![0,128216448780,0,0],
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
![7342357999136,303194553227,122973225361,1818934863],
![0,652921993,364856421,0],
![33804119729130,716912244274,50221726036,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795441,94560398452,17339097536,548883359]
  | some i => match i.val with
    | 1 => ![339162332106,51041099754,8669966989,546762984]
    | 3 => ![693581342801,59423138920,14009949229,259446018]
    | 4 => ![554279421712,53828834459,11911107575,328445965]
    | 5 => ![1021234710200,91976459540,15386820511,610804149]
    | 7 => ![1082221329200,91976459540,15573435014,588017749]
    | 9 => ![1072789710200,92909538726,16316039661,586167919]
    | 10 => ![1063100678981,91976459540,15386820511,593431084]
    | 12 => ![1076077224257,92971467552,16366606161,584596659]
    | 13 => ![1152087192200,92055192713,16578822314,558855539]
    | 15 => ![1237861455200,96743498892,18664976025,507282529]
    | 16 => ![1524374693813,105995732564,22967567039,373756729]
    | 17 => ![1108724527200,92627880944,15993058786,575846744]
    | 18 => ![1156380987200,94696850126,17601736550,546221294]
    | 23 => ![1209127810091,95988601708,18231421316,521013839]
    | 24 => ![1056580840745,92604183668,15929671423,593913104]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt915,rt916,rt855,rt856,rt857,(141629448,1879151),(69940439,3938653),rt1,rt1,(127070966,2107070),rt1,rt1,rt0,(203733637,1256740),rt0,(162182690,1624936),rt0,(218157244,1175238),(58004129,4779067),(30554447,9195399),(163776082,1606729),(101157122,2684361),rt183,rt133] [rt57,rt57,rt57,rt57,rt57,rt57,rt15,rt15,rt917,rt917,rt266,rt93,rt93,rt93,rt266,rt93,rt93,rt93,rt266,rt93,rt93,rt564,rt564,rt183,rt133],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,(214942524,1193403),rt858,rt859,(208379226,1230490),(102903292,2633710),rt1,rt2,rt2,rt3,rt2,rt3,rt2,rt2,rt0,rt1,rt1,(70568793,3904330),(37310944,7505932),(170265130,1532580),(105165116,2574426),(128319075,2083092),(134909061,1980416)] [rt72,rt72,rt72,rt72,rt72,rt72,rt576,rt576,rt2,(165666406,1585128),rt577,rt188,rt188,rt188,rt577,rt188,rt188,rt188,rt577,rt188,(61184910,4524036),(97898148,2778892),(97898148,2778892),(128319075,2083092),(134909061,1980416)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,(237007164,1068724),rt2,rt918,rt860,rt4,(89947480,3036356),rt4,rt2,(143777876,1846778),rt3,rt1,rt3,rt0,rt0,(183505984,1422244),rt0,rt0,(65630342,4206473),(34655351,8091655),(167714656,1561723),(103589803,2613797),(127904375,2091059),(134625350,1984691)] [rt73,rt73,rt73,rt73,rt73,rt73,rt578,rt578,rt919,rt919,rt579,rt189,rt189,rt189,rt579,rt189,rt189,rt189,rt579,rt189,(56830097,4882705),(96431690,2821429),(96431690,2821429),(127904375,2091059),(134625350,1984691)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt12,rt2,rt4,rt6,rt2,rt4,rt4,rt21,rt6,rt0,rt2,rt2,rt2,rt0,rt2,rt6,rt6,rt4,rt4,rt920,(38830035,7206490),(171724090,1519888),(106066249,2552927),(128556297,2078534),(135071353,1977971)] [rt5,rt5,rt5,rt5,rt5,rt5,rt223,rt223,rt0,(172411408,1514191),rt861,rt82,rt82,rt82,rt861,rt82,rt82,rt82,rt4,rt82,(63676015,4343572),(98737012,2754559),(98737012,2754559),(128556297,2078534),(135071353,1977971)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt107,rt4,(111466405,2424089),rt0,rt0,(161747288,1629911),rt1,rt0,rt1,rt2,rt4,rt0,rt1,rt1,(73832850,3726039),(39992658,6993945),(172840691,1510634),(106755924,2536472),(128737853,2075046),(135195562,1976099)] [rt5,rt5,rt5,rt5,rt5,rt5,rt580,rt580,rt0,rt4,rt581,rt190,rt190,rt190,rt581,rt190,rt190,rt190,rt581,rt190,(65582559,4209449),(99238968,2739999),(99379030,2735937),(128737853,2075046),(135195562,1976099)],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,(164808419,1594932),rt2,(116050388,2318799),rt1,rt0,rt2,rt1,rt4,rt2,rt3,rt1,rt1,rt0,rt1,(75580157,3636455),(39812858,7026253),(172668008,1512065),(106649265,2539017),(128709776,2075585),(135176353,1976388)] [rt134,rt134,rt134,rt134,rt134,rt134,rt921,rt921,rt0,rt0,rt862,rt162,rt162,rt162,rt862,rt162,rt162,rt162,rt4,rt162,rt162,(99279742,2738817),(99279742,2738817),(128709776,2075585),(135176353,1976388)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt1,rt0,rt0,rt1,rt6,rt4,rt922,rt2,rt12,rt2,rt6,rt0,rt2,rt0,rt2,rt0,rt2,rt1,rt920,(39628151,7059443),rt4,(106539696,2541631),(128680932,2076140),(135156619,1976686)] [rt5,rt5,rt5,rt5,rt5,rt5,rt223,rt223,(175237951,1490766),(175237951,1490766),rt12,rt82,rt82,rt82,rt8,rt82,rt82,rt82,rt8,rt82,(64984816,4251374),(99119725,2743458),(99177744,2741775),(128680932,2076140),(135156619,1976686)],
quote90 11937 92970684109 5617978907 131228923 2035869 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt0,(165319191,1589096),rt0,(116362526,2312802),rt0,rt0,(165835802,1583193),rt0,rt3,rt2,rt0,rt2,rt2,rt3,rt2,(75699137,3630808),(39875532,7014991),(172728202,1511566),(106686444,2538130),(128719563,2075397),(135183048,1976288)] [rt582,rt582,rt582,rt582,rt582,rt582,(82778603,3310583),(82778603,3310583),(177053577,1475719),(177053577,1475719),(139652221,1908945),rt338,rt338,rt338,(139652221,1908945),rt338,rt338,rt338,(139652221,1908945),rt338,rt338,(99314352,2737813),(99314352,2737813),(128719563,2075397),(135183048,1976288)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt8,rt4,rt2,rt2,rt6,rt8,rt8,rt2,rt6,rt12,rt4,rt6,rt1,rt12,rt6,rt0,rt0,(76198468,3607107),(41324554,6764370),(174119865,1500032),(107546012,2517622),(128945843,2071050),(135337855,1973955)] [rt21,rt21,rt21,rt21,rt21,rt21,rt583,rt583,rt6,rt4,rt863,rt191,rt191,rt191,rt4,rt191,rt191,rt191,rt863,rt191,(67766688,4073417),(99881388,2721365),(100114523,2714603),(128945843,2071050),(135337855,1973955)],
quote90 11937 96742707090 5420619284 150958698 1753190 0 0 0 0 0 0 [rt6,rt6,rt2,rt4,rt1,rt0,rt0,rt4,rt0,rt2,(177683070,1470502),rt0,rt8,rt1,rt6,rt2,rt6,rt6,rt6,(81107066,3378799),(42959720,6501841),(175690305,1487017),(108516002,2494480),(129201192,2066424),(135512548,1971323)] [rt584,rt584,rt584,rt584,rt584,rt584,(93580055,2910462),(93580055,2910462),rt0,rt0,(150453673,1758961),rt467,rt467,rt467,rt2,rt467,rt467,rt467,(150453673,1758961),rt467,(70448140,3910921),(101017486,2688411),(101017486,2688411),(129201192,2066424),(135512548,1971323)],
quote90 11937 105994945916 2728174733 170456489 1530393 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,rt1,rt1,rt1,rt2,rt0,rt2,(199861372,1286698),rt3,rt0,rt3,rt0,rt0,rt0,rt2,rt0,(91230809,2991880),(48421695,5752757),(180936073,1443543),(111756077,2417178),(130054139,2053571),(136096078,1962530)] [rt585,rt585,rt585,rt585,rt585,rt585,(112618067,2396612),(112618067,2396612),rt2,rt1,(169582618,1540378),rt468,rt468,rt468,(169582618,1540378),rt468,rt468,rt468,(169582618,1540378),rt468,(79405041,3454907),(103963653,2603091),(104033670,2601420),(130054139,2053571),(136096078,1962530)],
quote90 11937 92627093716 6121621529 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt4,(161545985,1632211),(230964832,1102867),(114056678,2362290),rt12,rt0,rt8,rt1,rt1,rt1,rt1,rt4,rt1,rt0,rt0,(74820202,3672527),(40497904,6903158),rt2,(107055639,2529322),(128816753,2073530),(135249540,1975286)] [rt586,rt586,rt586,rt586,rt586,rt586,(81757412,3352258),(81757412,3352258),rt4,rt6,(140701726,1893130),rt469,rt469,rt469,(140701726,1893130),rt469,rt469,rt469,(140701726,1893130),rt469,(66411094,4157846),(99507098,2732222),(99658035,2727844),(128816753,2073530),(135249540,1975286)],
quote90 11937 94696068021 6029733383 141022041 1888304 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,(177795257,1469572),rt3,(123986789,2166324),rt2,rt3,(172202454,1515923),rt1,rt1,rt0,rt3,rt0,rt0,rt0,rt1,(78605326,3492865),(41406407,6750741),(174198478,1499381),(107594568,2516464),(128958626,2070804),(135346600,1973823)] [rt587,rt587,rt587,rt587,rt587,rt587,(88140037,3098997),(88140037,3098997),rt2,rt0,(145013655,1828157),rt339,rt339,rt339,(145013655,1828157),rt339,rt339,rt339,(145013655,1828157),rt339,rt339,(100159723,2713292),(100159723,2713292),(128958626,2070804),(135346600,1973823)],
quote90 11937 95987809805 3780849023 147454606 1793231 0 0 0 0 0 0 [rt10,rt0,rt1,rt1,rt1,(184155709,1416860),rt3,(127873732,2091648),rt0,rt2,rt0,rt3,rt2,rt3,rt0,rt1,rt1,rt0,rt0,(80086937,3422540),(42411955,6586099),(175164223,1491377),(108191065,2502233),(129115653,2067788),(135454027,1972204)] [rt588,rt588,rt588,rt588,rt588,rt588,(91661671,2976948),(91661671,2976948),(188315690,1382384),rt2,(148535289,1780882),rt470,rt470,rt470,(148535289,1780882),rt470,rt470,rt470,(148535289,1780882),rt470,(69549879,3962356),(100715002,2697185),(100715002,2697185),(129115653,2067788),(135454027,1972204)],
quote90 11937 92603396958 2991377296 128851319 2072866 0 0 0 0 0 0 [rt3,(256930128,969508),(312346434,774668),(241358602,1044136),rt1,rt4,rt1,(113665398,2371625),rt0,rt1,(163583561,1608929),rt1,rt2,rt2,rt1,rt2,rt1,rt0,rt0,(74671055,3680254),(39503862,7081777),(172371243,1514524),(106465967,2543390),(128661522,2076512),(135143341,1976886)] [rt589,rt589,rt589,rt589,rt589,rt589,(81476936,3363704),(81476936,3363704),rt2,rt0,(138350554,1928559),rt471,rt471,rt471,(138350554,1928559),rt471,rt471,rt471,(138350554,1928559),rt471,(64780999,4265732),(99109109,2743766),(99109109,2743766),(128661522,2076512),(135143341,1976886)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,(237521839,1065816),rt0,rt0,(122365559,2197471),rt1,rt0,(170848644,1527143),rt1,rt1,rt1,rt4,rt0,rt1,rt0,rt0,(77987352,3522197),(41300185,6768427),(174096461,1500226),(107531556,2517967),(128942038,2071123),(135335251,1973994)] [rt135,rt135,rt135,rt135,rt135,rt135,rt923,rt923,rt2,(183379256,1423295),rt590,rt192,rt192,rt192,rt590,rt192,rt192,rt192,rt590,rt192,(67726726,4075906),(100101066,2714993),(100101066,2714993),(128942038,2071123),(135335251,1973994)]]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13832166985521762,32303162696459088,27659158656262604,39887829681398528,22491830697925000,36212516836499248,34419513366563444,41897874819336288⟩,⟨13832165712783578,28904981509607336,23234520048887348,34843483658652836,19631047663053600,32108075354724812,28168538078557180,37181713583170112⟩,⟨13832165332591698,21621905567933960,19916041667717724,27244653706994328,17620768206768152,25260881948081528,23339027558989428,29699030890491664⟩,⟨10032355643585432,20815597319219168,19916039864415548,26486076271556504,17392908614275122,24470061354011828,23339025755687252,29040712952876104⟩,⟨7495135097823208,19327527061897012,19017520576066224,25086136153931612,15720885139281822,23136945451465008,22361791707817572,27598528394935540⟩,⟨7471366502105878,19327526431436616,16713042849957224,23934413705064296,14786140185928402,22704056367644612,20542636250730388,26391234190472320⟩,⟨5305579648771423,17121108401872736,16713040233250844,22590523687071176,13905723632479184,20914430062998848,20248049526272224,25094177543850656⟩,⟨5305579400635743,17121108153737056,15287107412055238,21906846528285692,13189044719034520,20598319676435992,19107912613965980,24349636999581592⟩,⟨121639654526256,15980793551959192,13861164678222076,21060911638049636,9872550201330556,19625160408079064,17321234748387974,23213113044078608⟩,⟨121639426945254,14193846406357576,13861164450641074,20249672316403552,9872549973749554,18526274523399640,17321234520806972,22549239205715560⟩,⟨121639271110164,14193846250522486,13861164294805984,20249672160568464,9872549817914464,18526274367564552,17321234364971882,22549239049880472⟩,⟨121636474736292,12451570209078518,13861161498432112,19458711247481144,9872547021540590,17454858055519716,17321231568598010,21901959482994108⟩,⟨121631765289512,12451565499631738,11571235951702696,18290849698300592,9150252641960158,17084239431521736,15745813250720254,20948184424227444⟩,⟨121631597759971,7403440288693965,6991394109607880,12285198109232472,5538804123762357,11262918571219732,10661110947655156,15009258285436330⟩,⟨1503646834,4349355408032948,3342766846473227,7692120750859340,4094224669696070,8492405472270471,7436990012522462,11835170815096862⟩]
private theorem credit : claim92 p_31_31_31_0_0 mn introIndices startCap (flat92 43093920927802632) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg 43093920927802632 ≤ 78727153758099036 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 vx1 78727153758099036 := approve _ lg mn tickets _ success 43093920927802632 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_31_0_0 78727153758099036 ≤ 82324438543364737 := by decide +kernel
end p_31_31_31_0_0_v
namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![733228679113,0,10585024499,0],
vx0,
![0,91019527762,7595773474,0],
![0,0,0,1008296372],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,179287284992,3388262279,124368312],
![11031341591428,489522974374,130593662175,1936711516],
vx0,
![31297819838112,625867658379,42657430579,0],
![22909134300221,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543531835,104553439000,16762255191,526610641]
  | some i => match i.val with
    | 1 => ![339162358799,51041128462,8669967115,546763224]
    | 3 => ![738978242015,59395480719,13236652567,259662526]
    | 4 => ![598187407802,55423529064,11628541546,332517888]
    | 5 => ![1347123775874,103893738186,15386824305,567558638]
    | 7 => ![1347123775874,103893628685,15573434493,562668241]
    | 9 => ![1374234340874,104752391415,18043814994,554550586]
    | 10 => ![1347123775874,103893738186,15386824305,567558638]
    | 12 => ![1391829816874,104878185519,18314448360,549282796]
    | 13 => ![1347123755305,103893624761,16578821642,562668241]
    | 15 => ![1688227931635,108954410476,23109241572,460533211]
    | 16 => ![2289995003874,120905810680,29473704972,320231888]
    | 17 => ![1347123775874,103893618040,15954821747,562668241]
    | 18 => ![1489320812874,104758413816,17010993072,520090851]
    | 23 => ![1637174361199,106555518744,18699774113,475818566]
    | 24 => ![1399425614125,104151727768,15984213657,547007286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),rt924,rt0,rt591,rt592,rt593,rt864,rt865,rt1,rt1,rt866,rt0,rt1,rt2,rt1,rt1,(194152371,1334012),rt0,rt1,rt867,rt868,(237102148,1068188),(146447337,1806554),(131725357,2028389),rt95] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt925,rt925,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt51,rt177,rt51,rt51,(103851265,2606213),(103851265,2606213),(131725357,2028389),rt95],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt1,rt0,rt926,rt594,rt4,rt869,rt870,rt1,rt1,(175658992,1487277),rt0,rt4,rt0,rt0,rt3,rt0,rt0,rt2,(80183134,3417974),(44199318,6314418),(244422370,1026824),(150968709,1753076),(132915604,2010454),rt927] [rt59,rt59,rt59,rt59,rt59,rt59,rt275,rt275,rt928,rt928,rt595,rt193,rt193,rt193,rt595,rt193,rt193,rt193,rt595,rt193,(72480912,3799885),(107057538,2529276),(107057538,2529276),(132915604,2010454),rt927],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,(191653009,1354725),rt1,rt0,rt871,rt596,(178611738,1462806),rt872,rt2,rt1,rt929,rt0,rt1,rt1,rt0,rt1,rt2,rt2,rt2,rt930,(41515334,6732604),(241844630,1041390),(149376554,1771269),(132496471,2016770),rt931] [rt13,rt13,rt13,rt13,rt13,rt13,rt276,rt276,rt932,rt932,rt597,rt83,rt83,rt83,rt597,rt83,rt83,rt83,rt597,rt83,(68079543,4053932),(105928482,2556214),(105928482,2556214),(132496471,2016770),rt931],
quote90 11937 103892927116 5473535719 130396745 2048409 0 0 0 0 0 0 [rt8,rt4,rt2,rt4,rt6,rt2,rt0,rt8,rt6,rt0,(185433339,1406271),rt1,rt2,rt0,rt12,rt4,rt6,rt6,rt8,rt340,rt277,(247461943,1009649),rt873,rt278,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt279,rt279,rt84,rt24,rt24,rt24,rt84,rt24,rt24,rt24,rt84,rt24,rt280,rt281,rt281,rt278,rt136],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt4,rt0,rt1,rt0,rt2,rt107,rt1,rt874,rt0,rt1,rt2,rt1,rt0,rt3,rt1,rt1,rt0,rt1,rt2,(85083919,3216503),rt277,rt1,rt873,rt278,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt279,rt279,rt84,rt194,rt194,rt194,rt84,rt194,rt194,rt194,rt84,rt194,rt280,rt281,rt281,rt278,rt136],
quote90 11937 104751596542 5338423367 152913615 1730852 0 0 0 0 0 0 [rt4,rt0,rt1,rt4,rt0,(182260696,1432565),rt1,(126236170,2123109),rt3,rt3,rt0,rt10,rt0,rt1,rt3,rt1,rt1,rt2,rt3,(90896579,3003463),(47880992,5816987),rt1,(153152699,1728120),(133490537,2001791),rt933] [rt224,rt224,rt224,rt224,rt224,rt224,rt934,rt934,rt935,rt935,rt598,rt163,rt163,rt163,rt598,rt163,rt163,rt163,rt598,rt163,rt163,(108606287,2492326),(108606287,2492326),(133490537,2001791),rt933],
quote90 11937 103892927116 5796425388 130396745 2048409 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt0,rt12,rt2,rt341,rt2,rt2,rt2,rt6,rt4,rt2,rt0,rt0,rt0,rt1,rt0,rt340,rt277,rt2,rt873,rt278,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt279,rt2,rt84,rt24,rt24,rt24,rt84,rt24,rt24,rt24,rt84,rt24,rt280,rt281,rt281,rt278,rt136],
quote90 11937 104877388752 5165478642 155207119 1704644 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt4,rt0,rt2,(127906746,2091013),rt2,rt1,(200524185,1281205),rt0,rt10,rt1,rt1,rt2,rt1,rt1,rt0,(91533363,2981394),(48216426,5777141),(248280465,1005023),(153351681,1725846),(133542919,2001001),rt936] [rt225,rt225,rt225,rt225,rt225,rt225,rt937,rt937,(162297286,1623627),(162297286,1623627),rt599,rt164,rt164,rt164,rt599,rt164,rt164,rt164,rt599,rt164,rt164,(108747393,2488960),(108747393,2488960),(133542919,2001001),rt936],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt6,rt6,rt4,rt2,rt4,rt8,rt12,rt0,rt6,rt2,rt2,rt2,rt2,rt4,rt2,rt0,rt0,(87449536,3122928),rt277,rt1,rt873,rt278,rt95] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt6,rt6,rt8,rt195,rt195,rt195,rt84,rt195,rt195,rt195,rt8,rt195,rt280,rt281,rt281,rt278,rt95],
quote90 11937 108953615614 4950054700 195840959 1320017 0 0 0 0 0 0 [rt8,rt4,rt4,rt8,rt1,rt1,rt0,rt6,rt0,rt2,rt0,rt1,rt4,rt0,rt6,rt0,rt8,rt6,rt4,(102815230,2636265),(53866840,5158560),rt3,(156703538,1687545),(134425293,1987706),(138623084,1924452)] [rt600,rt600,rt600,rt600,rt600,rt600,(88488974,3086904),(88488974,3086904),(181316669,1440388),rt0,(119497546,2252572),rt342,rt342,rt342,(119497546,2252572),rt342,rt342,rt342,(119497546,2252572),rt342,rt342,(111124320,2432251),(111124320,2432251),(134425293,1987706),(138623084,1924452)],
quote90 11937 120905022599 1838858202 202924386 1261313 0 0 0 0 0 0 [rt1,rt4,rt3,rt0,rt1,rt1,rt2,(196791045,1312144),rt0,rt2,rt3,rt2,rt1,rt0,rt2,rt0,rt0,rt2,rt2,(117790438,2285369),(65338682,4226447),rt1,(163508702,1609784),(136216746,1960711),(139848679,1905984)] [rt2,rt2,rt2,rt2,rt2,rt2,(113937971,2365122),(113937971,2365122),rt0,rt0,(144946543,1829168),rt472,rt472,rt472,(144946543,1829168),rt472,rt472,rt472,(144946543,1829168),rt472,(107146616,2527151),(115950115,2320725),(115950115,2320725),(136216746,1960711),(139848679,1905984)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt8,rt0,rt2,rt2,rt50,rt2,rt875,rt4,rt1,rt6,rt2,rt1,rt2,rt0,rt4,rt0,rt1,rt0,(85981301,3179881),rt277,rt1,rt873,rt278,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt8,rt8,rt84,rt196,rt196,rt196,rt84,rt196,rt196,rt196,rt84,rt196,rt280,rt281,rt281,rt278,rt136],
quote90 11937 104757623588 5695691418 144160887 1841007 0 0 0 0 0 0 [rt0,rt2,rt4,rt3,rt0,rt2,rt1,(119860725,2245594),rt3,rt3,rt0,rt3,rt2,rt10,rt1,rt1,rt2,rt0,rt0,(88466410,3087686),(50074953,5556370),(250065424,994937),(154454169,1713248),(133833148,1996628),(138217978,1930556)] [rt601,rt601,rt601,rt601,rt601,rt601,(80077098,3423007),(80077098,3423007),(168553116,1552142),(168553116,1552142),(111085670,2433173),rt473,rt473,rt473,(111085670,2433173),rt473,rt473,rt473,(111085670,2433173),rt473,(82116160,3337618),(109529208,2470307),(109529208,2470307),(133833148,1996628),(138217978,1930556)],
quote90 11937 106554721926 3198433474 158472588 1667331 0 0 0 0 0 0 [rt1,rt4,rt3,rt1,rt3,rt4,rt0,(130285298,2050088),rt1,rt1,(202510399,1264744),rt1,rt0,rt1,rt2,rt10,rt1,rt2,rt0,(92440011,2949973),(52893576,5253885),rt3,(156126193,1694142),(134273307,1989996),(138519105,1926019)] [rt602,rt602,rt602,rt602,rt602,rt602,(86329898,3165655),(86329898,3165655),rt0,rt0,(117338469,2294052),rt474,rt474,rt474,(117338469,2294052),rt474,rt474,rt474,(117338469,2294052),rt474,(86738322,3148987),(110714903,2442018),(110714903,2442018),(134273307,1989996),(138519105,1926019)],
quote90 11937 104150939253 2239041239 135459367 1972124 0 0 0 0 0 0 [rt3,rt3,rt1,(242185002,1039466),(218961787,1170692),rt2,(229883286,1108979),(113522581,2375032),rt3,rt2,rt0,rt0,rt0,rt1,rt2,rt3,rt1,rt2,rt1,(86050458,3177059),(48361229,5759940),(248419536,1004238),(153437578,1724865),(133565532,2000661),(138034892,1933315)] [rt603,rt603,rt603,rt603,rt603,rt603,(76275394,3603456),(76275394,3603456),(162784692,1618057),(162784692,1618057),(107283965,2523874),rt475,rt475,rt475,(107283965,2523874),rt475,rt475,rt475,(107283965,2523874),rt475,(79305884,3459613),(108808306,2487506),(108808306,2487506),(133565532,2000661),(138034892,1933315)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt2,(169315647,1543429),rt2,(118325307,2275093),rt0,rt2,(192523190,1347514),rt2,rt0,rt4,rt1,rt2,rt0,rt0,rt0,(87881144,3107970),(49659802,5605685),rt1,(154207900,1716062),(133768318,1997605),(138173625,1931225)] [rt41,rt41,rt41,rt41,rt41,rt41,rt604,rt604,rt2,(167155712,1568110),(110164705,2455145),rt476,rt476,rt476,(110164705,2455145),rt476,rt476,rt476,(110164705,2455145),rt476,(81435370,3365401),(109354569,2474473),(109354569,2474473),(133768318,1997605),(138173625,1931225)]]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966808311357398,35437804022294720,30793799982098236,43022471007234160,25626472023760632,39347158162334888,37554154692399080,45032516145171928⟩,⟨16966807973383978,32039623770207732,26369162309487748,37978125919253232,22765689923654000,35242717615325208,31303180339157576,40316355843770512⟩,⟨10271909184925868,24223443784593232,23050683816374052,30379295855650656,20705190317595448,28395524096737856,26473669707645752,32833673039147992⟩,⟨10271905794805524,22779334181524864,23050680426253708,29620716833394660,19218416076787296,27599503701408036,26473666317525408,32175353514714256⟩,⟨7875520010326964,21188366349002636,21888970280946268,28094391991731800,17474681069346700,25987999963150772,25380533016365428,30706307675618332⟩,⟨7015021569888866,21188365807748828,19086279685568600,26713186321932160,16383866771386106,25442586511198308,23263784540237500,29416116129377960⟩,⟨5564864952136426,18550721911737652,19086276084943916,25293825656692732,15349373185202370,23356302319622640,22942434412330592,28042145262847292⟩,⟨5564864708920142,18550721668521368,17396099450126696,24450937445357064,14533997255897258,22955837042415940,21610201343590228,27205958217863684⟩,⟨595897003254445,16922681630278018,14917914764729364,23218165337726016,10962928492561268,21823453292677556,19592465905170216,25915178256722436⟩,⟨595894202779885,15083041125350098,14917911964254804,22282923036068732,10962925692086708,20599729387964536,19592463104695656,25202757163115232⟩,⟨595893771813301,15083040694383514,14917911533288220,22282922605102148,10962925261120124,20599728956997952,19592462673729072,25202756732148648⟩,⟨260670158405753,13289391481130172,14917909081876904,21371061640037680,10888841786289906,19406598428954144,19592460222317756,24508146444933004⟩,⟨260666302582589,13289387625307008,12475032072141882,20024112757729932,10101565958030880,18953468132551424,17722088758883922,23388716302838048⟩,⟨260666075944827,7955164538278450,7589285537680403,13342085252507008,6165205869213800,12379657546423008,11840041862215126,16600596955922838⟩,⟨471747176,4471539887026283,3919241214791614,8390780630070721,4590661781283412,9109403706963542,8509902524327850,13028644450007980⟩]
private theorem credit : claim92 p_31_27_9_0_0 mn introIndices startCap (flat92 46228570589559608) qs92 = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg 46228570589559608 ≤ 84809419570819318 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 vx1 84809419570819318 := approve _ lg mn tickets _ success 46228570589559608 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_27_9_0_0 84809419570819318 ≤ 88406704356085019 := by decide +kernel
end p_31_27_9_0_0_v
namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx22,
vx0,
![851853050415,11657413701,13321415137,0],
![0,130173194140,0,0],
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
![0,949079530761,956874325,146191221],
![30136405017301,0,187591738872,511679077],
![35417830174716,0,0,1672],
![0,209182590232,0,0],
![0,113121945442,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808760033,94560398452,17339097876,547400070]
  | some i => match i.val with
    | 1 => ![339162332106,51041096288,8669966989,546762984]
    | 3 => ![693581342801,59423138920,14009949343,259446018]
    | 4 => ![554279382642,53828834459,11911107822,328445965]
    | 5 => ![1021234710200,91976459540,15386820511,576817375]
    | 7 => ![1082221329200,91976459540,15573434936,574005070]
    | 9 => ![1072789710200,92909538726,16316040161,562815320]
    | 10 => ![1063100544529,91976459540,15386820511,576817375]
    | 12 => ![1115559247200,93715263900,16973867836,552902610]
    | 13 => ![1152087192200,92055296171,16578822236,558855870]
    | 15 => ![1234574225209,96646073176,18601181171,528382190]
    | 16 => ![1519580070200,105831344066,22895323986,463677265]
    | 17 => ![1108724527200,92679507550,15979618808,567884355]
    | 18 => ![1156633852200,94703051072,17605628983,543384173]
    | 23 => ![1203427134200,95848993194,18325343769,532538830]
    | 24 => ![1056456845729,92601851124,15927801016,568665290]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt915,rt916,rt855,rt856,rt857,rt4,(69940439,3938653),rt0,(249007780,1000914),(127070966,2107070),rt1,(210698870,1217382),rt0,(203733637,1256740),rt1,(162182690,1624936),rt2,(218157244,1175238),(58004129,4779067),(30554447,9195399),rt10,rt605,rt137,rt95] [rt57,rt57,rt57,rt57,rt57,rt57,rt15,rt15,rt917,rt917,rt266,rt93,rt93,rt93,rt266,rt93,rt93,rt93,rt266,rt93,rt93,rt138,rt138,rt137,rt95],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt1,(214942524,1193403),rt858,rt859,rt1,(102903292,2633710),rt1,rt0,(154596648,1711620),rt1,rt1,rt0,rt2,rt4,rt0,rt4,rt0,(70568793,3904330),(37310944,7505932),rt1,(238320917,1061301),rt606,rt607] [rt72,rt72,rt72,rt72,rt72,rt72,rt576,rt576,rt2,rt2,rt577,rt188,rt188,rt188,rt577,rt188,rt188,rt188,rt577,rt188,(61184910,4524036),rt608,rt608,rt606,rt607],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt938,rt0,(237007164,1068724),rt2,rt918,rt860,rt0,(89947480,3036356),rt1,rt2,(143777876,1846778),rt10,rt1,rt10,rt2,rt2,(183505984,1422244),rt0,rt2,(65630342,4206473),(34655351,8091655),rt1,(236032104,1074234),rt609,rt610] [rt73,rt73,rt73,rt73,rt73,rt73,rt578,rt578,rt919,rt919,rt579,rt189,rt189,rt189,rt579,rt189,rt189,rt189,rt579,rt189,(56830097,4882705),rt611,rt611,rt609,rt610],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt6,rt6,rt4,rt6,rt4,rt939,rt4,rt12,rt8,rt2,rt4,rt0,rt6,rt2,rt6,rt4,rt12,rt4,rt4,rt920,(38830035,7206490),rt3,(239630197,1053903),rt343,rt940] [rt5,rt5,rt5,rt5,rt5,rt5,rt223,rt223,rt0,rt2,rt861,rt82,rt82,rt82,rt861,rt82,rt82,rt82,rt861,rt82,(63676015,4343572),rt344,rt344,rt343,rt940],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt2,rt107,rt1,(111466405,2424089),rt0,rt2,(161747288,1629911),rt3,rt4,rt0,rt1,rt1,rt0,rt2,rt0,(73832850,3726039),(39992658,6993945),rt10,rt1,rt941,rt942] [rt5,rt5,rt5,rt5,rt5,rt5,rt580,rt580,rt2,rt0,rt581,rt190,rt190,rt190,rt581,rt190,rt190,rt190,rt581,rt190,(65582559,4209449),rt943,rt943,rt941,rt942],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt2,(164808419,1594932),rt0,(116050388,2318799),rt0,rt0,(165575150,1586171),rt0,rt0,rt0,rt1,rt2,(211326189,1213838),rt1,rt1,(75580157,3636455),(39812858,7026253),rt3,(240643523,1048177),rt944,rt945] [rt134,rt134,rt134,rt134,rt134,rt134,rt921,rt921,rt0,rt0,rt862,rt162,rt162,rt162,rt862,rt162,rt162,rt162,rt862,rt162,rt162,rt946,rt946,rt944,rt945],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt1,rt8,rt2,rt922,rt2,rt4,rt2,rt8,rt0,rt1,rt1,rt4,rt2,rt1,rt0,rt920,(39628151,7059443),rt1,rt1,rt343,rt947] [rt5,rt5,rt5,rt5,rt5,rt5,rt223,rt223,(175237951,1490766),rt0,rt8,rt82,rt82,rt82,rt8,rt82,rt82,rt82,rt4,rt82,(64984816,4251374),rt344,rt344,rt343,rt947],
quote90 11937 93714473922 5589712052 136043787 1963318 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt2,(171453148,1522133),rt0,(120111055,2240785),rt0,rt1,(168966017,1547424),rt1,rt3,rt0,rt0,rt1,rt2,rt0,rt0,(77127988,3562987),(40628199,6880316),rt1,rt0,(141423444,1882255),(137852195,1936068)] [rt612,rt612,rt612,rt612,rt612,rt612,(85414594,3203009),(85414594,3203009),(180395535,1448022),(180395535,1448022),(142288212,1869225),rt345,rt345,rt345,(142288212,1869225),rt345,rt345,rt345,(142288212,1869225),rt345,rt345,(141423515,1882254),(141423515,1882254),(141423444,1882255),(137852195,1936068)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt6,rt8,rt4,rt2,rt4,(117672499,2287635),rt6,rt0,rt6,rt6,rt0,rt8,rt1,rt2,rt12,rt1,rt0,(76198468,3607107),(41324554,6764370),rt0,rt1,rt948,rt949] [rt21,rt21,rt21,rt21,rt21,rt21,rt583,rt583,rt6,rt2,rt863,rt191,rt191,rt191,rt863,rt191,rt191,rt191,rt863,rt191,(67766688,4073417),rt950,rt950,rt948,rt949],
quote90 11937 96645284230 5424373612 150557829 1757771 0 0 0 0 0 0 [rt2,rt6,rt6,rt4,rt1,(187890652,1385906),rt0,rt12,rt0,rt0,rt2,rt0,rt0,rt0,rt4,rt2,rt12,rt8,rt6,(80956959,3384925),(42897056,6511480),rt10,(243135498,1034096),(142463261,1866587),(138094588,1932416)] [rt613,rt613,rt613,rt613,rt613,rt613,(93297775,2920245),(93297775,2920245),rt2,rt0,(150234209,1761469),rt477,rt477,rt477,(150234209,1761469),rt477,rt477,rt477,(150234209,1761469),rt477,(70345379,3916534),(142463332,1866586),(142463332,1866586),(142463261,1866587),(138094588,1932416)],
quote90 11937 105830561814 2737979478 185314617 1407255 0 0 0 0 0 0 [rt10,rt2,rt3,rt1,rt1,rt1,rt3,(156663254,1688005),rt0,rt1,rt0,rt3,rt2,rt3,rt2,rt2,rt4,rt0,rt2,(91060826,2997771),(48330288,5763616),rt3,rt1,(145207122,1825242),(138675048,1923669)] [rt614,rt614,rt614,rt614,rt614,rt614,(112298408,2404239),(112298408,2404239),rt1,rt4,(169262495,1544036),rt478,rt478,rt478,(169262495,1544036),rt478,rt478,rt478,(169262495,1544036),rt478,(79255147,3462021),(145207193,1825241),(145207193,1825241),(145207122,1825242),(138675048,1923669)],
quote90 11937 92678719168 6119919882 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt2,rt4,rt8,(161410229,1633763),rt1,(113973716,2364269),rt12,rt2,rt12,rt2,rt2,rt2,rt1,rt4,rt2,rt0,rt0,(74788578,3674028),(40497904,6903158),rt0,(240276651,1050250),(140788141,1891828),(137838275,1936278)] [rt615,rt615,rt615,rt615,rt615,rt615,(81697943,3354685),(81697943,3354685),rt6,rt6,(140642258,1894026),rt479,rt479,rt479,(140642258,1894026),rt479,rt479,rt479,rt4,rt479,(66411094,4157846),(140788212,1891827),(140788212,1891827),(140788141,1891828),(137838275,1936278)],
quote90 11937 94702265242 6029527637 141052902 1887839 0 0 0 0 0 0 [rt0,rt0,rt4,(266751898,934975),rt0,rt0,(251121959,989929),(124010815,2165862),rt3,rt10,rt4,rt0,rt2,rt0,rt3,rt3,rt0,rt0,rt3,(78614484,3492431),(41411231,6749938),rt10,(242049836,1040230),(141827125,1876173),(137935850,1934807)] [rt616,rt616,rt616,rt616,rt616,rt616,(88156932,3098412),(88156932,3098412),rt0,(183872320,1419208),(145030550,1827902),rt346,rt346,rt346,(145030550,1827902),rt346,rt346,rt346,(145030550,1827902),rt346,rt346,(141827196,1876171),(141827196,1876171),(141827125,1876173),(137935850,1934807)],
quote90 11937 95848200658 3788543848 146759386 1801852 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt3,rt2,rt3,(128453499,2080509),rt2,rt0,rt2,rt3,rt4,rt3,rt4,rt0,rt2,rt2,rt0,(80307931,3412051),(42303277,6602816),rt3,(242834694,1035795),(142287007,1869243),(138031152,1933371)] [rt617,rt617,rt617,rt617,rt617,rt617,(91281059,2990138),(91281059,2990138),rt4,rt4,(148154677,1785231),rt347,rt347,rt347,(148154677,1785231),rt347,rt347,rt347,(148154677,1785231),rt347,rt347,(142287078,1869242),(142287078,1869242),(142287007,1869243),(138031152,1933371)],
quote90 11937 92601061181 2991529475 128836198 2073157 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,(218189003,1175059),(160886811,1639744),(230149105,1107477),(113653850,2371901),rt1,rt0,(163573917,1609039),rt3,rt2,rt1,rt4,rt0,rt1,rt0,rt0,(74666653,3680495),(39501498,7082201),rt1,rt1,(140755031,1892327),(137731823,1937882)] [rt618,rt618,rt618,rt618,rt618,rt618,(81468658,3364042),(81468658,3364042),rt0,rt2,(138342276,1928683),rt480,rt480,rt480,(138342276,1928683),rt480,rt480,rt480,(138342276,1928683),rt480,(64777123,4266005),(140755101,1892326),(140755101,1892326),(140755031,1892327),(137731823,1937882)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt1,(175142336,1491559),rt2,(122365559,2197471),rt2,rt2,rt0,rt3,rt1,rt3,rt0,rt0,rt1,rt1,rt2,(77987352,3522197),(41300185,6768427),rt3,(241759180,1041873),rt951,rt952] [rt135,rt135,rt135,rt135,rt135,rt135,rt923,rt923,rt0,rt0,rt590,rt192,rt192,rt192,rt590,rt192,rt192,rt192,rt590,rt192,(67726726,4075906),rt953,rt953,rt951,rt952]]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831599356438562,32302595067375888,27658591027179404,39887262052315328,22491263068841800,36211949207416048,34418945737480244,41897307190253088⟩,⟨13831598045472982,28904413842296736,23233952381576752,34842915991342240,19630479995743008,32107507687414216,28167970411246580,37181145915859512⟩,⟨10091226220305584,22053201002958168,19915474228546652,27244086267823252,17620200767597098,25260314508910452,23338460119818356,29698463451320600⟩,⟨10091222915314608,20815028378359292,19915470923555676,26485507330696628,17392339673415252,24469492413151956,23338456814827380,29040144012016232⟩,⟨7520114773790927,19326957075962652,19022353882185416,25086253475205620,15720315153347462,23136375465530648,22361221721883212,27598028542389796⟩,⟨7473699872806171,19326956431466256,16721905416010116,23934393550860632,14788473556628734,22703486367674252,20543138133262672,26390776403923736⟩,⟨5337458742032581,17121078404692984,16721902488718408,22592156284572080,13906225204426142,20914400065819096,20249194227720768,25094045124573188⟩,⟨5337458087554369,16981659818689318,15298846365904470,21908270895108980,13192160678081800,20586671111953252,19109866105378540,24349645675863904⟩,⟨121638264609243,15969460310225448,13875770670596186,21042935511902176,9872548811413540,19613827166345320,17324957348589696,23208549076462336⟩,⟨121638085804759,14183790041774068,13875770491791702,20235367463654760,9872548632609056,18516218158816128,17324957169785212,22545608984658120⟩,⟨121637831182681,14183789787151990,13875770237169624,20235367209032684,9872548377986978,18516217904194052,17324956915163134,22545608730036040⟩,⟨121636644741441,12442760263305026,13875769050728384,19447987349884588,9872547191545738,17446048109746224,17324955728721894,21899241128420060⟩,⟨121632626768221,12442756245331806,11583409631757340,18280445484148108,9150253503438866,17075430177221804,15749589251629538,20943957326604672⟩,⟨121632199277935,7398237814589037,6998698402271407,12282420743916924,5538804725280321,11257716097114804,10665392075826350,15006556483926334⟩,⟨2096362452,4347296904481836,3342767439188845,7690062247308229,4094225262411688,8490346968719359,7436990605238080,11833112311545750⟩]
private theorem credit : claim92 p_15_15_15_0_0 mn introIndices startCap (flat92 43093352525905408) qs92 = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg 43093352525905408 ≤ 82132821327103092 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 vx1 82132821327103092 := approve _ lg mn tickets _ success 43093352525905408 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_15_15_0_0 82132821327103092 ≤ 85730395682920793 := by decide +kernel
end p_15_15_15_0_0_v
namespace p_0_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![3962463918031,41192177787,29388748047,0],
![1727505907912,156946356208,13770739551,0],
vx0,
vx23,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,5309187008,808057732,0],
![23662900652188,849989387420,159649222520,1854244901],
![0,0,5870058136,0],
![16769411498910,349715186442,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852259,128838337523,18721401545,458202551]
  | some i => match i.val with
    | 1 => ![339162336179,51041092931,8669967171,546762873]
    | 3 => ![803086279161,56926898139,12144633292,290033651]
    | 4 => ![1471964133800,52578385776,19235937716,354778694]
    | 5 => ![2094334906200,131217734240,15954821594,562667710]
    | 7 => vx10
    | 9 => ![2237393122259,130511567395,22706926819,525667206]
    | 10 => vx10
    | 12 => ![2293299129148,131165561167,17454598477,511432368]
    | 13 => ![2094334906200,131217734240,16578821825,562667710]
    | 15 => ![2454535936498,133051573522,20667996725,477028172]
    | 16 => ![3350924657259,142934018413,24618835825,386159341]
    | 17 => ![2094334906200,131217734240,15954821715,562667710]
    | 18 => ![2342996314620,131746896486,17829210721,500798114]
    | 23 => ![2454321341259,132072911318,18039292929,477073918]
    | 24 => ![2454321341259,132072911318,18039292929,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt954,rt4,rt619,rt620,rt621,rt0,(94017022,2895318),rt3,rt1,rt3,rt3,rt0,rt1,rt1,rt4,rt0,rt2,rt2,rt622,rt623,rt3,rt481,rt89,rt85] [rt19,rt19,rt19,rt19,rt19,rt19,rt624,rt624,rt3,rt3,rt3,rt42,rt42,rt42,rt3,rt42,rt42,rt42,(250764109,991187),rt42,rt625,(139838535,1906137),(139838535,1906137),rt89,rt85],
quote90 11937 56926111571 8129025190 238130002 1062380 184009540 1418071 155700362 1699008 107474576 2519327 [rt4,rt1,rt0,(194534439,1330845),rt2,(129689600,2059064),rt1,(115465579,2330034),rt2,rt0,rt3,rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt2,(145564471,1819857),(157554784,1677818),rt10,(248846422,1001825),(144970396,1828809),(144276455,1839265)] [rt139,rt139,rt139,rt139,rt139,rt139,rt626,rt626,rt3,rt10,rt1,rt111,rt111,rt111,rt1,rt111,rt111,rt111,rt3,rt111,(126623161,2115674),(141900419,1875068),(141900419,1875068),(144970396,1828809),(144276455,1839265)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt1,rt1,rt4,rt2,rt876,rt2,(159239064,1658572),rt0,rt1,rt3,rt0,rt1,rt0,rt2,rt2,rt1,rt3,rt3,rt627,(170306001,1532113),rt10,(256579578,970741),(146961637,1798864),(145638732,1818738)] [rt226,rt226,rt226,rt226,rt226,rt226,rt955,rt955,rt3,rt3,rt3,rt165,rt165,rt165,rt3,rt165,rt165,rt165,rt3,rt165,rt165,(144873209,1830273),(144873209,1830273),(146961637,1798864),(145638732,1818738)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt2,rt6,rt12,rt2,rt2,rt2,rt161,rt8,rt1,rt1,rt1,rt2,rt2,rt0,rt6,rt12,rt4,rt6,rt96,rt92,rt3,rt1,rt282,rt283] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt1,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt2,rt7,rt7,rt284,rt284,rt282,rt283],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt0,rt50,rt0,rt161,rt0,rt1,rt3,rt3,rt4,rt1,rt0,rt2,rt3,rt2,rt4,rt96,rt92,rt10,rt3,rt282,rt283] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt1,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt284,rt284,rt282,rt283],
quote90 11937 130510771684 4399066269 192431512 1348273 0 0 0 0 0 0 [rt1,rt3,rt0,rt2,rt0,rt4,rt2,(176377001,1481326),rt2,rt1,rt1,rt3,rt1,rt0,rt1,rt0,rt3,rt1,rt3,(168782471,1549522),(167064340,1569154),rt3,(259607218,960096),(146455416,1806432),(145292409,1823957)] [rt227,rt227,rt227,rt227,rt227,rt227,rt956,rt956,rt3,rt10,rt628,rt166,rt166,rt166,rt628,rt166,rt166,rt166,rt628,rt166,rt166,(144117455,1841661),(144117455,1841661),(146455416,1806432),(145292409,1823957)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt1,rt1,rt2,rt0,rt50,rt0,rt161,rt1,rt4,rt2,rt8,rt0,rt4,rt0,rt4,rt1,rt0,rt1,rt96,rt92,rt0,rt3,rt282,rt283] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt1,rt1,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt1,rt7,rt7,rt284,rt284,rt282,rt283],
quote90 11937 131164729917 4166459248 147920254 1787910 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt877,rt1,(143955220,1844106),rt2,rt4,rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt3,rt0,rt878,rt879,rt3,(253879488,980234),(146621848,1803924),(145406270,1822241)] [rt74,rt74,rt74,rt74,rt74,rt74,rt285,rt285,(292716164,843687),rt3,rt197,rt52,rt52,rt52,rt197,rt52,rt52,rt52,rt197,rt52,rt52,(144365927,1837917),(144365927,1837917),(146621848,1803924),(145406270,1822241)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt2,rt1,rt6,rt4,rt8,rt4,rt12,rt908,rt2,rt1,rt0,rt4,rt0,rt6,rt0,rt8,rt0,rt0,rt1,rt629,rt92,rt2,rt2,rt282,rt283] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt1,rt0,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt2,rt7,rt4,rt284,rt284,rt282,rt283],
quote90 11937 133050787888 4021436176 170456489 1530393 0 0 0 0 0 0 [rt4,rt8,rt4,rt4,rt0,rt4,rt4,rt2,rt2,rt0,rt0,rt1,rt12,rt1,rt4,rt1,rt6,rt2,rt6,rt630,rt0,rt3,rt1,(147101848,1797262),(145734655,1817293)] [rt39,rt39,rt39,rt39,rt39,rt39,rt184,rt184,rt2,rt1,rt0,rt28,rt28,rt28,rt1,rt28,rt28,rt28,rt0,rt28,rt28,(145082535,1827119),(145082535,1827119),(147101848,1797262),(145734655,1817293)],
quote90 11937 142933178732 524981431 202924386 1261313 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt3,rt572,rt2,rt909,rt2,rt2,rt0,rt0,rt3,rt2,rt0,rt0,rt0,rt3,rt0,rt631,rt632,rt10,(261692179,952765),(149770386,1766769),(147560294,1792023)] [rt40,rt40,rt40,rt40,rt40,rt40,rt185,rt185,rt3,rt10,rt348,rt43,rt43,rt43,rt1,rt43,rt43,rt43,rt348,rt43,rt633,(149066484,1774812),(149066484,1774812),(149770386,1766769),(147560294,1792023)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt0,rt6,rt6,rt50,rt2,rt161,rt4,rt2,rt0,rt1,rt2,rt0,rt0,rt4,rt0,rt0,rt0,rt96,rt2,rt2,(252243963,985984),rt282,rt283] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt2,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt284,rt284,rt282,rt283],
quote90 11937 131746058283 4799679889 151094935 1751633 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,rt634,rt3,(146267642,1809261),rt0,rt1,rt1,rt0,rt0,rt1,rt10,rt1,rt3,rt1,rt4,rt635,rt636,(359102810,661372),rt3,(146769796,1801695),(145507486,1820716)] [rt60,rt60,rt60,rt60,rt60,rt60,rt228,rt228,rt3,rt1,rt3,rt29,rt29,rt29,rt198,rt29,rt29,rt29,rt198,rt29,rt29,(144586803,1834589),(144586803,1834589),(146769796,1801695),(145507486,1820716)],
quote90 11937 132072066335 1791996287 152875292 1731290 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt574,rt336,rt0,rt186,rt0,rt1,rt0,rt2,rt4,rt1,rt2,rt4,rt2,rt10,rt1,rt637,rt229,rt3,(254517105,977992),rt957,rt958] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt3,rt1,rt1,rt44,rt44,rt44,rt1,rt44,rt44,rt44,rt132,rt44,rt230,rt959,rt959,rt957,rt958],
quote90 11937 132072066335 419946741 152875292 1731290 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt1,rt336,rt3,rt186,rt0,rt2,rt10,rt0,rt3,rt3,rt0,rt0,rt2,rt2,rt0,rt637,rt229,rt10,(254517105,977992),rt957,rt958] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,(299362283,820319),rt3,rt132,rt44,rt44,rt44,rt132,rt44,rt44,rt44,rt3,rt44,rt230,rt959,rt959,rt957,rt958],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt4,rt913,rt0,rt914,rt0,rt0,rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt1,rt3,(159404764,1656679),(172989644,1509399),rt10,(255260953,975377),(147380717,1794075),(145925439,1814418)] [rt58,rt58,rt58,rt58,rt58,rt58,rt337,rt337,rt3,rt3,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,(139027804,1918354),(145498868,1820846),(145498868,1820846),(147380717,1794075),(145925439,1814418)]]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180860734216524,51651856445153848,47007852404957368,59236523430093296,41840524446619760,55561210585194016,53768207115258208,61246568568031056⟩,⟨33180859927512348,48253675724336104,42583214263616120,54192177873381608,38979741877782376,51456769569453584,47517232293285952,56530407797898880⟩,⟨25097059792830340,35977420814902260,39264734781398160,46593346820674768,33706246256209800,43580008236628632,42687720672669864,49047724004172112⟩,⟨19492231910876300,34851205908826000,39264732682869696,45834769090010656,32055896825569252,42557985161179624,42687718574141400,48389405771330256⟩,⟨16558073373732400,32745609025007768,37467230363572952,43898908851196896,29304736982200812,40372653618604168,41287109859688048,46754051978960280⟩,⟨16072714082435814,32258991310194948,33285398440732652,41668248361086888,27856251956366312,39505943480823304,38253676086751856,45044871393274832⟩,⟨13905000751777456,29246744676311296,33285396223674124,40108209051227008,26949823749005436,36715548984295408,37871498666153392,43498511649303216⟩,⟨13905000562053616,29246744486587456,30862846599963204,38750525814638704,25862754976179264,36093148435572888,36036002235800872,42325631517135504⟩,⟨8243860189365628,26974043892627412,28440294632969188,37195538954286904,20971331504969468,34396365435847920,33354430443285036,40540850338007384⟩,⟨8243860010858760,24863600479950204,28440294454462320,36209032373378048,20971331326462600,32883685377805452,33354430264778168,39731112706574048⟩,⟨8243859793500940,24863600262592384,28440294237104500,36209032156020224,20971331109104780,32883685160447632,33354430047420348,39731112489216232⟩,⟨7161519430805245,22805915799627216,28440291927455416,35247186104029192,20856245362938528,31408819968251344,33354427737771264,38941616162963840⟩,⟨7161518821315841,22805915190137812,24893829235190984,33016472721733456,19841820610328140,30771567198123116,30798984325270076,37351889589376712⟩,⟨7161518584820617,13521269444881610,17800904833145704,24374851123837896,14769699658227998,22338336830450972,22970033094937124,28541989029374572⟩,⟨17352970912,5743987540864936,8663412891822664,14407383079716686,9134936174265376,14931625827876648,17798331713117128,23595021366728400⟩]
private theorem credit : claim92 p_0_0_0_0_0 mn introIndices startCap (flat92 62442612799012192) qs92 = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg 62442612799012192 ≤ 133809743096487430 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 vx1 133809743096487430 := approve _ lg mn tickets _ success 62442612799012192 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_0_0_0_0_0 133809743096487430 ≤ 138025166724553647 := by decide +kernel
end p_0_0_0_0_0_v
namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,7048185925,788104838],
![0,0,29178898648,0],
![3182819459376,110955457930,0,0],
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
vx0,
![0,2908202461,399441578,0],
![28435607257344,914336572800,179167147475,1517275743],
vx0,
![37314305399334,321904542658,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482473751,114551581005,18721396039,458202135]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967153,546762948]
    | 3 => ![767455441351,58268899848,12751570098,270204070]
    | 4 => ![649613274801,55817115410,11628541748,297596287]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![1697215414067,114568034262,16380489384,534799318]
    | 10 => vx11
    | 12 => ![1729939670019,114922081796,16700079599,523991158]
    | 13 => ![1614577599855,113673927485,16578821834,562667710]
    | 15 => ![1832260987875,116029281629,20398881979,493615458]
    | 16 => ![2515504795897,124660548065,23972598919,398196905]
    | 17 => ![1614577599855,113673927485,15954821904,562667710]
    | 18 => ![1750729390541,115147051864,17190218819,517124630]
    | 23 => ![1843037428819,115879232727,17564033154,490636450]
    | 24 => ![1683267547951,114192390597,16041438189,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478317,1463912),rt482,rt0,rt483,rt484,rt485,rt2,rt0,rt0,rt3,rt2,rt3,rt0,rt10,rt1,rt1,rt0,rt1,rt1,(106237608,2548838),rt960,rt3,rt1,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt86,rt86,(247665886,1008496),rt1,rt231,rt112,rt112,rt112,rt231,rt112,rt112,rt112,rt231,rt112,rt961,rt97,rt97,rt89,rt85],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(209766414,1222651),rt0,rt880,rt962,rt881,rt3,rt1,rt1,rt0,rt2,rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt4,(115841378,2322814),rt963,rt3,rt964,rt286,rt287] [rt75,rt75,rt75,rt75,rt75,rt75,rt87,rt87,rt1,rt1,rt232,rt113,rt113,rt113,rt232,rt113,rt113,rt113,rt232,rt113,rt965,rt288,rt288,rt286,rt287],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt233,(191653059,1354725),rt0,(180037718,1450988),rt2,rt199,rt1,rt1,rt0,rt1,rt1,rt1,rt3,rt0,rt0,rt1,rt0,rt0,rt3,(113198959,2382753),rt966,rt1,rt882,rt141,rt289] [rt13,rt13,rt13,rt13,rt13,rt13,rt290,rt290,rt1,(264287091,943641),rt234,rt114,rt114,rt114,rt234,rt114,rt114,rt114,rt234,rt114,rt967,rt142,rt142,rt141,rt289],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt6,rt6,rt6,rt4,rt6,rt2,rt0,rt4,rt4,rt0,rt4,rt0,rt6,rt1,rt6,rt21,rt2,rt6,rt8,rt217,rt124,rt1,rt1,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt2,rt2,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt4,rt0,rt2,rt107,rt1,rt2,rt1,rt1,rt1,rt1,rt0,rt3,rt2,rt0,rt2,rt2,rt1,rt217,rt124,rt3,rt1,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt3,rt3,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt0,rt4,rt1,rt2,rt4,(165459424,1587493),rt1,rt2,rt2,rt3,(271173023,919431),rt3,rt2,rt0,rt3,rt0,rt3,rt0,rt3,(123782480,2170249),(102690082,2639895),rt1,rt3,rt638,rt639] [rt145,rt145,rt145,rt145,rt145,rt145,rt640,rt640,rt1,rt3,rt313,rt98,rt98,rt98,rt313,rt98,rt98,rt98,rt313,rt98,rt98,rt641,rt641,rt638,rt639],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt4,rt0,rt3,rt2,rt1,rt12,rt2,rt0,rt0,rt4,rt1,rt6,rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt217,rt124,rt1,rt0,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt2,rt1,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt1,rt2,rt2,rt3,rt0,rt2,rt1,rt2,rt3,rt1,rt2,rt4,rt0,rt3,rt0,(124534457,2155802),(103313924,2621799),rt3,rt3,rt642,rt643] [rt146,rt146,rt146,rt146,rt146,rt146,rt644,rt644,rt1,rt0,rt314,rt99,rt99,rt99,rt314,rt99,rt99,rt99,rt314,rt99,rt99,rt645,rt645,rt642,rt643],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt12,rt6,rt4,rt4,rt115,rt4,rt4,rt6,rt1,rt0,rt4,rt0,rt12,rt2,rt6,rt6,rt1,rt0,(124249145,2161283),rt124,rt2,rt1,rt291,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt4,rt1,rt56,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt292,rt292,rt291,rt26],
quote90 11937 116028378852 4677418719 172871807 1510376 0 0 0 0 0 0 [rt6,rt6,rt4,rt8,rt0,rt0,rt1,rt8,rt0,rt0,rt6,rt2,rt4,rt2,rt4,rt2,rt4,rt2,rt4,(133237521,2005603),(105264535,2572054),rt1,rt1,rt646,rt647] [rt147,rt147,rt147,rt147,rt147,rt147,rt648,rt648,rt1,rt0,rt4,rt100,rt100,rt100,rt0,rt100,rt100,rt100,rt2,rt100,rt100,rt883,rt883,rt646,rt647],
quote90 11937 124659738736 1614906897 203157545 1259996 0 0 0 0 0 0 [rt3,rt4,rt0,rt0,rt1,rt2,rt0,rt3,rt0,rt1,rt1,rt1,rt3,rt1,rt0,rt0,rt0,rt3,rt4,(141646267,1878898),(118289620,2275778),rt3,rt3,rt649,rt650] [rt148,rt148,rt148,rt148,rt148,rt148,rt651,rt651,rt3,rt10,rt315,rt116,rt116,rt116,rt315,rt116,rt116,rt116,rt315,rt116,(123168850,2182038),rt652,rt652,rt649,rt650],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt12,rt0,rt8,rt4,rt2,rt0,rt1,rt6,rt0,rt1,rt0,rt0,rt0,rt0,rt8,rt0,rt4,rt2,(122780909,2189491),rt124,rt0,rt486,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt0,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt109,rt109,rt108,rt26],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt2,rt0,rt2,rt3,rt0,rt0,rt1,rt4,rt3,rt1,rt0,rt1,rt0,rt3,rt10,rt3,rt3,rt2,rt0,(125687725,2133645),(103710250,2610303),rt3,rt1,rt653,rt654] [rt149,rt149,rt149,rt149,rt149,rt149,rt655,rt655,rt3,rt1,rt316,rt101,rt101,rt101,rt316,rt101,rt101,rt101,rt316,rt101,rt101,rt656,rt656,rt653,rt654],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt10,rt1,rt3,rt2,rt4,rt0,rt0,rt3,rt1,rt2,rt0,rt0,rt2,rt1,rt0,rt1,rt2,rt1,rt1,(126567289,2116747),(105469974,2567153),rt1,rt3,rt657,rt658] [rt150,rt150,rt150,rt150,rt150,rt150,rt659,rt659,rt3,rt3,rt349,rt117,rt117,rt117,rt349,rt117,rt117,rt117,rt349,rt117,(109820416,2463359),rt660,rt660,rt657,rt658],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [rt3,rt1,rt1,rt235,rt317,rt2,rt0,rt0,rt2,rt0,rt0,rt0,rt2,rt4,rt1,rt1,rt2,rt1,rt0,(122984712,2185576),(102424185,2647608),rt1,rt3,rt661,rt662] [rt17,rt17,rt17,rt17,rt17,rt17,rt663,rt663,(287651949,861492),rt3,rt318,rt118,rt118,rt118,rt318,rt118,rt118,rt118,rt318,rt118,(106648995,2539023),rt664,rt664,rt661,rt662],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,(189104945,1375843),rt0,rt3,rt0,rt0,rt3,rt2,rt10,rt0,rt0,rt0,rt1,rt3,rt3,(129290495,2065078),(107785153,2511917),rt3,rt3,(149849669,1765863),(145425438,1821952)] [rt58,rt58,rt58,rt58,rt58,rt58,(79438040,3453340),(79438040,3453340),rt3,rt3,(181753183,1436771),rt487,rt487,rt487,(181753183,1436771),rt487,rt487,rt487,(181753183,1436771),rt487,(112231093,2405845),(149849740,1765862),(149849740,1765862),(149849669,1765863),(145425438,1821952)]]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26562460902999152,45033456613936464,40389452573739984,52618123598875920,35222124615402384,48942810753976640,47149807284040832,54628168736813680⟩,⟨26562460536583328,41635276333407072,35964814872687096,47573778482452576,32361342486853344,44838370178524544,40898832902356928,49912008406969856⟩,⟨17375363420646836,32982903324543680,32646336604930932,39974948644207536,30212596075062668,37991176885294728,36069322496202640,42429325827704896⟩,⟨17375360415199700,31367383030798448,32646333599483796,39216370006624744,27739683488807352,37186022532823576,36069319490755504,41771006687944368⟩,⟨14824147563132120,29569755634486140,31258060123391624,37581277426790608,25753590044421144,35331689662772728,34867205583927480,40279055236719088⟩,⟨13323931914031276,29569755511239772,27971277488093328,35978972945083316,24511607821028268,34676924309039224,32467981799974536,38913376424410672⟩,⟨12465507417582998,26546426429799012,27971274322725000,34488748427853632,23398494421158396,32305266113583660,32122078302923040,37465805870175744⟩,⟨12465507256232590,26546426268448604,26033053298231844,33495958016746396,22487412009510036,31825362645251200,30615082084842032,36543673220709264⟩,⟨7259216441686112,25161407612990668,24094828863908484,32317856530092144,18471134652714704,30485036347549856,28355253887370776,35108165133072500⟩,⟨7259216126016096,23144258996328588,24094828548238468,31391317885838052,18471134337044688,29131356967673064,28355253571700760,34347273409436092⟩,⟨7259215984445392,23144258854757884,24094828406667764,31391317744267348,18471134195473984,29131356826102360,28355253430130056,34347273267865388⟩,⟨6675025631842892,21177536032441856,24094825177818996,30487939645049112,18400827872562180,27811516509651980,28355250201281288,33605400916249392⟩,⟨6675024787888080,21177535188487044,21191524409534832,28936204865659760,17532249084850384,27320109704422344,26288426779601304,32365415796710920⟩,⟨6675024637537620,14517278794608094,15384924410525674,21555190449395492,13189359215715004,20083621703806272,19825543095020556,24972993072023708⟩,⟨4773559744,5447727826176147,7358204856652945,12805927909269348,8094718355573310,13595160858278160,15452918438666510,20953360941371360⟩]
private theorem credit : claim92 p_10_0_0_0_0 mn introIndices startCap (flat92 55824214628742128) qs92 = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg 55824214628742128 ≤ 106855021218246534 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 vx1 106855021218246534 := approve _ lg mn tickets _ success 55824214628742128 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_10_0_0_0_0 106855021218246534 ≤ 111070444846312751 := by decide +kernel
end p_10_0_0_0_0_v
namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,35160628183,787254490],
vx0,
![3182819459376,0,0,0],
![0,110955457930,0,0],
vx0,
![0,0,1066456390,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1239149317919,399441578,0],
![65749912656677,0,179167147475,1514836780],
vx0,
vx24,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076823542,114304836181,18469751921,464365083]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967153,546762948]
    | 3 => ![767455441351,58268899848,12751570098,270204070]
    | 4 => ![649613274802,55817115410,11628541748,297596287]
    | 5 => ![1614577595523,113673927485,15573434534,562667710]
    | 7 => vx11
    | 9 => ![1697215414067,114568034262,16380489384,534799318]
    | 10 => vx11
    | 12 => ![1729939670019,114922081796,16700079599,523991158]
    | 13 => ![1614577599855,113673927485,16578821834,562667710]
    | 15 => ![1832260931567,116029196087,20398881979,513430666]
    | 16 => ![2515504795897,124660548065,23972598919,401486216]
    | 17 => ![1614577595523,113673927485,15954821904,562667710]
    | 18 => ![1750729390542,115147051864,17190218819,517124630]
    | 23 => ![1843037428819,115879232727,17564033154,490636450]
    | 24 => ![1683267547951,114192390597,16041438189,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt482,(174978732,1492915),rt483,rt484,rt485,rt0,rt350,rt2,rt1,rt0,rt1,rt1,rt1,rt1,rt2,rt2,rt2,rt0,(106237608,2548838),rt960,rt3,rt1,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt86,rt86,(247665886,1008496),rt1,rt231,rt112,rt112,rt112,rt231,rt112,rt112,rt112,rt231,rt112,rt961,rt97,rt97,rt89,rt85],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt4,rt1,rt0,rt880,rt962,rt881,rt3,rt351,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt3,rt0,rt0,rt0,(115841378,2322814),rt963,rt3,rt1,rt286,rt287] [rt75,rt75,rt75,rt75,rt75,rt75,rt87,rt87,rt1,rt3,rt232,rt113,rt113,rt113,rt232,rt113,rt113,rt113,rt232,rt113,rt965,rt288,rt288,rt286,rt287],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt233,rt0,rt1,rt0,rt2,rt199,rt2,rt1,rt0,rt1,rt1,rt1,rt3,rt2,rt2,rt1,rt0,rt3,rt3,(113198959,2382753),rt966,rt3,rt1,rt141,rt289] [rt13,rt13,rt13,rt13,rt13,rt13,rt290,rt290,rt3,rt3,rt234,rt114,rt114,rt114,rt234,rt114,rt114,rt114,rt234,rt114,rt967,rt142,rt142,rt141,rt289],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt4,rt8,rt6,rt4,rt2,rt107,rt0,rt6,rt6,rt4,rt4,rt2,rt8,rt3,rt6,rt6,rt6,rt4,rt8,rt217,rt124,rt10,rt3,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt0,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt2,rt107,rt2,rt2,rt0,rt0,rt3,rt1,rt0,rt3,rt1,rt1,rt2,rt2,rt2,rt217,rt124,rt3,rt3,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt3,rt3,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,(165459424,1587493),rt1,rt0,rt2,rt3,rt3,rt3,rt2,rt10,rt1,rt0,rt3,rt1,rt3,(123782480,2170249),(102690082,2639895),rt1,rt1,rt638,rt639] [rt145,rt145,rt145,rt145,rt145,rt145,rt640,rt640,rt3,rt3,rt313,rt98,rt98,rt98,rt313,rt98,rt98,rt98,rt313,rt98,rt98,rt641,rt641,rt638,rt639],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt12,rt0,rt0,rt0,rt1,rt21,rt1,rt4,rt0,rt6,rt0,rt4,rt0,rt2,rt0,rt2,rt0,rt1,rt2,rt217,rt124,rt2,rt3,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt4,rt0,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt0,rt2,rt2,(272425793,915026),rt0,rt1,rt1,rt0,rt3,rt0,rt2,rt1,rt2,rt3,rt2,(124534457,2155802),(103313924,2621799),rt3,rt0,rt642,rt643] [rt146,rt146,rt146,rt146,rt146,rt146,rt644,rt644,rt0,rt1,rt314,rt99,rt99,rt99,rt314,rt99,rt99,rt99,rt314,rt99,rt99,rt645,rt645,rt642,rt643],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt4,rt6,rt2,rt115,rt2,rt12,rt8,rt0,rt1,rt4,rt1,rt6,rt0,rt6,rt4,rt1,rt4,(124249145,2161283),rt124,rt0,rt0,rt291,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt4,rt56,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt56,rt11,rt11,rt292,rt292,rt291,rt26],
quote90 11937 116028378852 4677418719 172871807 1510376 0 0 0 0 0 0 [rt4,rt4,rt4,rt6,rt1,rt2,rt0,rt4,rt2,rt1,rt4,rt2,rt8,rt1,rt4,rt4,rt2,rt4,rt6,(133237521,2005603),(105264535,2572054),rt3,rt1,rt646,rt647] [rt147,rt147,rt147,rt147,rt147,rt147,rt648,rt648,rt3,rt1,rt0,rt100,rt100,rt100,rt2,rt100,rt100,rt100,(177502780,1471996),rt100,rt100,rt2,rt883,rt646,rt647],
quote90 11937 124659738736 1614906897 203157545 1259996 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt4,rt2,rt0,rt0,rt0,rt0,rt2,rt2,rt3,rt1,rt0,rt0,rt0,rt3,rt0,(141646267,1878898),(118289620,2275778),rt10,rt3,rt649,rt650] [rt148,rt148,rt148,rt148,rt148,rt148,rt651,rt651,rt1,rt3,rt315,rt116,rt116,rt116,rt315,rt116,rt116,rt116,rt315,rt116,(123168850,2182038),rt652,rt652,rt649,rt650],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt4,rt50,rt0,rt1,rt12,rt0,rt4,rt0,rt0,rt1,rt2,rt2,rt2,rt2,rt2,(122780909,2189491),rt124,rt0,rt486,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt1,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt109,rt109,rt108,rt26],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt1,rt1,rt2,rt3,rt2,(173638506,1504022),rt1,rt0,rt3,rt1,rt0,rt4,rt0,rt0,rt0,rt3,rt0,rt0,rt0,(125687725,2133645),(103710250,2610303),rt10,rt1,rt653,rt654] [rt149,rt149,rt149,rt149,rt149,rt149,rt655,rt655,rt1,rt1,rt316,rt101,rt101,rt101,rt316,rt101,rt101,rt101,rt316,rt101,rt101,rt656,rt656,rt653,rt654],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt1,rt0,rt10,rt0,rt0,rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt2,rt1,rt4,rt3,rt1,(126567289,2116747),(105469974,2567153),rt3,rt1,rt657,rt658] [rt150,rt150,rt150,rt150,rt150,rt150,rt659,rt659,rt1,(296205856,831417),rt349,rt117,rt117,rt117,rt349,rt117,rt117,rt117,rt349,rt117,(109820416,2463359),rt660,rt660,rt657,rt658],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt3,rt1,rt235,rt317,rt293,rt0,rt2,rt2,rt2,rt2,rt3,rt0,rt0,rt1,rt0,rt2,rt0,rt2,(122984712,2185576),(102424185,2647608),rt1,rt1,rt661,rt662] [rt17,rt17,rt17,rt17,rt17,rt17,rt663,rt663,rt3,rt3,rt318,rt118,rt118,rt118,rt318,rt118,rt118,rt118,rt318,rt118,(106648995,2539023),rt664,rt664,rt661,rt662],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt0,rt968,rt2,rt3,rt2,rt0,rt1,rt0,rt10,rt0,rt0,rt0,rt2,rt10,rt1,(128698392,2075804),(107281766,2523927),rt10,(255467106,974652),(149688874,1767700),(145371659,1822762)] [rt22,rt22,rt22,rt22,rt22,rt22,(78589202,3493631),(78589202,3493631),rt3,rt3,(180904345,1443806),rt488,rt488,rt488,(180904345,1443806),rt488,rt488,rt488,(180904345,1443806),rt488,(111706942,2418350),(149688945,1767699),(149688945,1767699),(149688874,1767700),(145371659,1822762)]]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23755014340387220,42226010051324544,37582006011128064,49810677036263984,32414678052790460,46135364191364720,44342360721428912,51820722174201760⟩,⟨23755013973971404,38827829770795168,33157368310075180,44766331919840672,29553895924241432,42030923615912640,38091386339745008,47104561844357936⟩,⟨21724671048593500,29349138763411344,29838890042317304,37167502081593904,27405149512449040,35183730322681100,33261875933589008,39621879265091264⟩,⟨14567913880137582,28559936495736336,29838887064421688,36408923471562640,24932236953745240,34378575997761468,33261872955693392,38963560152882256⟩,⟨12016701028070008,26762309099424032,28450613588329520,34773830891728508,22946143509359036,32524243127710628,32059759048865372,37471608701656976⟩,⟨10516485378969412,26762308976177672,25163830953031268,33171526410021264,21704161285966208,31869477773977164,29660535264912472,36105929889348616⟩,⟨9658060882520946,23738979894736956,25163827787662940,31681301892791572,20591047886096332,29497819578521604,29314631767860976,34658359335113684⟩,⟨9658060721170538,23738979733386548,23225606763169784,30688511481684340,19679965474447976,29017916110189140,27807635549779968,33736226685647180⟩,⟨4451769906624029,22353961077928604,21287382328846416,29510409995030076,15663688117652622,27677589812487792,25547807352308708,32300718598010424⟩,⟨4451769742584493,20336812612897004,21287382164806880,28583871502406464,15663687953613086,26323910584241476,25547807188269172,31539827026004496⟩,⟨4451769601013789,20336812471326300,21287382023236176,28583871360835760,15663687812042382,26323910442670772,25547807046698468,31539826884433792⟩,⟨3867579279783638,18370089680382612,21287378825759752,27680493292989864,15593381520502926,25004070157592740,25547803849222044,30797954564190136⟩,⟨3867578435823014,18370088836421988,18384078057469776,26128758513594700,14724802732785318,24512663352357292,23480980427536248,29557969444645852⟩,⟨1224801666723837,12432466674232090,12577478058460606,18747744097330428,10381912863649932,17276175351741208,17018096742955490,22165546719958652⟩,⟨1254822524,5116561759122011,6085693860306887,11202254364606374,6891650658769042,12060221983821936,12977343264253402,18145914589306296⟩]
private theorem credit : claim92 p_11_0_0_0_0 mn introIndices startCap (flat92 53016768066130192) qs92 = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg 53016768066130192 ≤ 104046385526446454 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 vx1 104046385526446454 := approve _ lg mn tickets _ success 53016768066130192 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_0_0_0_0 104046385526446454 ≤ 107974786886069467 := by decide +kernel
end p_11_0_0_0_0_v
namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨vx1,![253123918350,46203477226,253944537,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,11960181595,467555419],
![0,0,15294369246,0],
![891348804281,0,0,0],
![0,35164849856,0,520464823],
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
![0,956286945226,4021698806,1473993813],
![29054763797617,0,173000226707,0],
![35750049269124,0,0,0],
![0,209265546677,0,1672],
![0,113146486848,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1239853865151,96802541732,18680726167,459171986]
  | some i => match i.val with
    | 1 => ![339162345366,51041093886,8669966985,546762948]
    | 3 => ![693581342801,59423138920,14009949343,259446018]
    | 4 => ![554279382642,53828834459,11911107571,328445965]
    | 5 => ![1021234642151,91976459540,15386820535,562667739]
    | 7 => ![1082221261151,91976466156,15573434266,562667710]
    | 9 => ![1072802408151,93116425881,16314617899,535165464]
    | 10 => ![1063100739151,91976459540,15386820535,562667710]
    | 12 => ![1076093581151,93182125262,16365236523,533447052]
    | 13 => ![1152087124151,92055309528,16578822386,558855089]
    | 15 => ![1231156782151,96544781054,18549690535,462297604]
    | 16 => ![1684033609304,103098087328,21694125449,413765076]
    | 17 => ![1124627657232,92788343499,16061751081,538701790]
    | 18 => ![1170775805212,95049382860,17639938194,488434590]
    | 23 => ![1208090093151,95963182580,18202145701,472126942]
    | 24 => ![1056120192151,92595500174,15912436927,543876428]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),(143934004,1844425),rt0,(135210727,1975870),(122245320,2199781),(90140459,3029668),rt2,rt0,rt2,rt3,(186486882,1397540),rt3,rt4,rt3,rt3,rt1,rt2,rt1,rt2,(85125747,3214796),(44841128,6223511),rt1,rt605,rt137,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,(46960184,5936659),(46960184,5936659),(199101594,1292995),(199101594,1292995),(75613547,3634870),rt352,rt352,rt352,(75613547,3634870),rt352,rt352,rt352,(75613547,3634870),rt352,rt352,rt138,rt138,rt137,rt95],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,(230062749,1107965),rt1,(216119549,1186752),(195395761,1323707),(144079673,1842230),rt10,(221103075,1158592),rt1,rt2,rt1,rt0,rt2,rt2,rt2,rt3,rt2,rt4,rt2,(97690411,2784918),(51597625,5391113),rt3,(238320917,1061301),rt606,rt607] [rt665,rt665,rt665,rt665,rt665,rt665,(58353357,4748239),(58353357,4748239),(229101494,1113396),rt1,(87006719,3138275),rt489,rt489,rt489,(87006719,3138275),rt489,rt489,rt489,(87006719,3138275),rt489,(84613137,3235716),rt608,rt608,rt606,rt607],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,(196210464,1316955),rt0,(184318917,1415507),(166644505,1573952),(122879252,2187602),rt0,(204135746,1254468),rt1,rt1,rt1,rt0,rt1,rt2,rt0,rt3,rt1,rt1,rt4,(92751960,2939161),(48942032,5690947),rt1,rt1,rt609,rt610] [rt666,rt666,rt666,rt666,rt666,rt666,(53875352,5157726),(53875352,5157726),rt1,rt1,(82528715,3320781),rt490,rt490,rt490,(82528715,3320781),rt490,rt490,rt490,(82528715,3320781),rt490,(80258324,3414405),rt611,rt611,rt609,rt610],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt4,rt4,rt4,rt2,rt2,rt939,rt0,rt8,rt6,rt4,rt0,rt2,rt4,rt4,rt6,rt6,rt6,rt2,rt8,(100332592,2708277),(53018426,5241657),rt10,rt1,rt200,(137649587,1939121)] [rt5,rt5,rt5,rt5,rt5,rt5,(60749188,4558505),(60749188,4558505),rt1,rt2,(89402551,3055242),rt201,rt201,rt201,(89402551,3055242),rt201,rt201,rt201,(89402551,3055242),rt201,(86943059,3140632),rt167,rt167,rt200,(137649587,1939121)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt2,rt107,rt0,rt1,rt4,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt2,rt1,rt1,(100771683,2695541),(54181048,5127785),rt3,(239748987,1053231),(140478960,1896487),(137773796,1937249)] [rt5,rt5,rt5,rt5,rt5,rt5,(62709666,4411646),(62709666,4411646),rt0,rt0,(91363029,2987298),rt491,rt491,rt491,(91363029,2987298),rt491,rt491,rt491,(91363029,2987298),rt491,(88849603,3074406),(140479031,1896486),(140479031,1896486),(140478960,1896487),(137773796,1937249)],
quote90 11937 93115640429 5762750540 130829550 2041887 0 0 0 0 0 0 [rt4,rt4,rt2,rt4,rt1,(164794057,1595096),rt1,rt1,rt0,rt3,rt4,rt3,rt1,rt1,rt3,rt1,rt3,rt4,rt1,(102515644,2644955),(54001492,5145371),rt1,(240557257,1048664),(140952560,1889351),(137754613,1937538)] [rt667,rt667,rt667,rt667,rt667,rt667,(62406888,4432975),(62406888,4432975),rt1,rt1,(91060251,2997791),rt353,rt353,rt353,(91060251,2997791),rt353,rt353,rt353,(91060251,2997791),rt353,rt353,(140952631,1889350),(140952631,1889350),(140952560,1889351),(137754613,1937538)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt4,rt2,rt4,rt2,rt6,rt0,rt1,rt2,rt6,rt1,rt6,rt1,rt2,rt1,rt0,rt2,rt1,rt0,(100332592,2708277),(53816541,5163486),rt2,rt969,rt200,(137734854,1937836)] [rt5,rt5,rt5,rt5,rt5,rt5,(62095014,4454945),(62095014,4454945),rt0,rt0,(90748376,3008600),rt201,rt201,rt201,(90748376,3008600),rt201,rt201,rt201,(90748376,3008600),rt201,(88251860,3095122),rt167,rt167,rt200,(137734854,1937836)],
quote90 11937 93181320272 5609973928 131230897 2035840 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,(224181279,1141199),(165305358,1589254),rt0,rt0,rt0,rt0,rt1,rt0,rt3,rt0,rt1,rt1,rt2,rt3,rt2,(102634747,2641500),(54064231,5139226),rt3,rt1,(140984904,1888863),(137761316,1937437)] [rt668,rt668,rt668,rt668,rt668,rt668,(62512682,4425522),(62512682,4425522),rt2,rt2,(91166045,2994125),rt354,rt354,rt354,(91166045,2994125),rt354,rt354,rt354,(91166045,2994125),rt354,rt354,(140984975,1888862),(140984975,1888862),(140984904,1888863),(137761316,1937437)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt3,rt6,rt6,rt4,rt8,rt115,rt4,rt4,rt4,rt1,rt21,rt4,rt2,rt2,rt1,rt6,rt6,rt2,rt2,(103137301,2626923),(55512944,4998977),rt1,rt0,(141121381,1886807),(137916089,1935105)] [rt21,rt21,rt21,rt21,rt21,rt21,(64955581,4253434),(64955581,4253434),rt4,rt6,(93608943,2909461),rt492,rt492,rt492,(93608943,2909461),rt492,rt492,rt492,(93608943,2909461),rt492,(91033731,2998710),(141121451,1886806),(141121451,1886806),(141121381,1886807),(137916089,1935105)],
quote90 11937 96543998330 5428276807 150141065 1762533 0 0 0 0 0 0 [rt4,rt4,rt6,rt0,rt0,(187370546,1390217),rt2,rt6,rt1,rt2,rt0,rt2,rt4,rt2,rt6,rt1,rt4,rt2,rt2,(107774638,2512168),(57020297,4865915),rt3,(242994632,1034892),(142380721,1867831),(138077127,1932679)] [rt669,rt669,rt669,rt669,rt669,rt669,(67497361,4090191),(67497361,4090191),rt0,rt2,(96150724,2829579),rt493,rt493,rt493,(96150724,2829579),rt493,rt493,rt493,(96150724,2829579),rt493,(93505587,2913043),(142380792,1867830),(142380792,1867830),(142380721,1867831),(138077127,1932679)],
quote90 11937 103097305673 2901005458 183848449 1419406 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt2,rt1,rt2,rt3,rt1,rt1,rt0,rt6,(65653758,4205015),rt10,(246423677,1015515),(144389945,1837555),(138999483,1918780)] [rt670,rt670,rt670,rt670,rt670,rt670,(82055573,3340090),(82055573,3340090),rt3,rt1,(110708935,2442161),rt494,rt494,rt494,(110708935,2442161),rt494,rt494,rt494,(110708935,2442161),rt494,(107663298,2514824),(144390016,1837554),(144390016,1837554),(144389945,1837555),(138999483,1918780)],
quote90 11937 92787535338 6116333150 136116458 1962223 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt0,rt2,rt2,rt0,rt21,rt0,rt4,rt2,rt1,rt0,rt1,rt4,rt1,rt0,rt1,(101920662,2662213),(54989469,5048605),rt2,(240281502,1050222),(140790984,1891785),(137860163,1935948)] [rt671,rt671,rt671,rt671,rt671,rt671,(64072869,4315616),(64072869,4315616),rt4,rt6,(92726231,2940053),rt495,rt495,rt495,(92726231,2940053),rt495,rt495,rt495,(92726231,2940053),rt495,(90175304,3028461),(140791054,1891784),(140791054,1891784),(140790984,1891785),(137860163,1935948)],
quote90 11937 95048593469 6018029597 142777534 1861852 0 0 0 0 0 0 [rt0,rt4,rt0,rt1,rt4,(178181132,1466374),rt3,rt0,rt1,rt10,rt0,rt3,rt0,rt3,rt1,rt3,rt1,rt1,rt0,(105634045,2563238),(55869219,4967526),rt3,rt1,(141799410,1876590),(137954151,1934532)] [rt672,rt672,rt672,rt672,rt672,rt672,(65556350,4211113),(65556350,4211113),rt1,rt1,(94209713,2888640),rt496,rt496,rt496,(94209713,2888640),rt496,rt496,rt496,(94209713,2888640),rt496,(91617974,2978462),(141799481,1876589),(141799481,1876589),(141799410,1876590),(137954151,1934532)],
quote90 11937 95962393150 3782249910 147328037 1794677 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt0,rt0,rt3,rt3,rt1,rt4,(234312829,1083949),rt1,rt2,rt2,rt2,rt3,rt2,rt1,rt4,(106956886,2531678),(56580560,4904733),rt1,(242615630,1037033),(142158648,1871177),(138030148,1933387)] [rt151,rt151,rt151,rt151,rt151,rt151,(66755853,4136374),(66755853,4136374),rt3,rt3,(95409216,2851087),rt497,rt497,rt497,(95409216,2851087),rt497,rt497,rt497,(95409216,2851087),rt497,(92784478,2938034),(142158719,1871176),(142158719,1871176),(142158648,1871177),(138030148,1933387)],
quote90 11937 92594718551 2991942705 128795140 2073945 0 0 0 0 0 0 [(318248684,753916),rt1,rt1,(241097473,1045612),rt1,(160731622,1641517),rt3,rt2,rt10,rt1,rt2,rt0,rt0,rt1,rt0,rt3,rt0,rt2,rt1,(101569336,2672404),(53683470,5176520),rt3,rt1,(140695575,1893223),(137720637,1938050)] [rt236,rt236,rt236,rt236,rt236,rt236,(61870622,4470752),(61870622,4470752),(238362971,1061063),rt1,(90523985,3016376),rt498,rt498,rt498,(90523985,3016376),rt498,rt498,rt498,(90523985,3016376),rt498,(88033641,3102685),(140695646,1893222),(140695646,1893222),(140695575,1893223),(137720637,1938050)],
quote90 11937 96801755586 4522627301 151201667 1750414 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt0,rt0,rt0,rt3,rt2,rt1,(236779739,1070010),rt0,rt0,rt1,rt0,rt1,rt0,rt1,rt0,(108082957,2504812),(57186092,4851279),rt1,(243137528,1034084),(142464450,1866569),(138094840,1932412)] [rt152,rt152,rt152,rt152,rt152,rt152,(67776933,4072779),(67776933,4072779),rt3,rt1,(96430296,2821469),rt499,rt499,rt499,(96430296,2821469),rt499,rt499,rt499,(96430296,2821469),rt499,(93777468,2903620),(142464521,1866568),(142464521,1866568),(142464450,1866569),(138094840,1932412)]]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15907916018409460,34378911729346788,29734907689150300,41963578714286224,24567579730812696,38288265869386952,36495262399451144,43973623852223992⟩,⟨15907914707443880,30980730504267632,25310269043547656,36919232653313136,21706796657713904,34183824349385104,30244287073217476,39257462577830416⟩,⟨15907914521674506,23697654757016548,21991790856800336,29320402896076936,19696517395850828,27336631137164128,25414776748072040,31774780079574288⟩,⟨12192284285743650,22891346951886972,21991789497083360,28561825904224308,19468658246942940,26545810986679636,25414775388355064,31116462585543920⟩,⟨9617104349597958,21403276830557904,21100922981953520,27162859350028340,17796634907942722,25212695220125904,24437541476478468,29674377492926624⟩,⟨9552368728061024,21403276443401452,18804158868325956,26010942458977804,16867142411883454,24779806379609448,22620132399786576,28467143129365452⟩,⟨7441364290322556,19197835989277192,18804156397101376,24669767256757476,15983219927017168,22991157650403304,22326593503065024,27170615783412080⟩,⟨7441363537923212,19197835236877848,17383806631354678,23985775095923096,15271397871559940,22675046759576784,21187849018467612,26426315458681344⟩,⟨2198309158865244,18057635670849076,15963438502473334,23140038377585344,11949219705669542,21702002526968952,19403077372297196,25290299847742168⟩,⟨2198308968028916,16270669112465276,15963438311637006,22331407214905408,11949219514833214,20603097229507336,19403077181460868,24626950645588100⟩,⟨2198308838149328,16270668982585688,15963438181757418,22331407085025820,11949219384953626,20603097099627748,19403077051581280,24626950515708512⟩,⟨2198306239672484,14528374175750058,15963435583280574,21542989289001460,11949216786476782,19531662022191252,19403074453104436,23980182631196864⟩,⟨2198305110223216,14528373046300790,13669246229896624,20373885640676960,11226925986893860,19161046978190788,17828058713835446,23026548381019276⟩,⟨2198304612811358,9480192560567316,9080869284615402,14369398863624730,7615477138813746,13339670843093082,12744910789234334,17090142138410108⟩,⟨2209138192,4597763611573890,4153260090971265,8751021493406963,5112144707354132,9762511033451142,9265402589187206,13915768915284216⟩]
private theorem credit : claim92 p_11_11_10_0_0 mn introIndices startCap (flat92 45169668689118288) qs92 = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg 45169668689118288 ≤ 86115451742501093 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 vx1 86115451742501093 := approve _ lg mn tickets _ success 45169668689118288 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_11_10_0_0 86115451742501093 ≤ 89894853053374162 := by decide +kernel
end p_11_11_10_0_0_v
namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,7310036190,374072240],
![0,0,27850591994,403367856],
![3182819459376,0,0,0],
![0,0,1066456390,0],
vx0,
![0,110955457930,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,2528274555,399441578,0],
![65749912656677,914716500707,179167147475,1515114549],
![0,321904542658,0,0],
vx24,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229542,114029906683,17927271964,480100673]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967152,546762948]
    | 3 => ![767455441351,58268899848,12751570097,270204070]
    | 4 => ![649613274802,55817115410,11628541747,297596490]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![1697215414067,114568034262,16380489383,534799318]
    | 10 => vx25
    | 12 => ![1729939670019,114922081796,16700079598,523991158]
    | 13 => ![1614577599855,113673927485,16578821833,562667710]
    | 15 => ![1832260931567,116029281628,20398881978,493615458]
    | 16 => ![2515504795897,124660548065,23972598918,411022841]
    | 17 => ![1614577595523,113673927485,15954821903,562667710]
    | 18 => ![1750729390542,115147051864,17190218818,517124630]
    | 23 => ![1843037428819,115879232727,17564033153,490636450]
    | 24 => ![1683267547951,114192390597,16041438188,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt482,rt2,rt483,rt484,rt485,rt1,rt0,rt2,rt1,rt2,rt3,rt0,rt1,rt1,rt0,rt0,rt2,rt0,(106237608,2548838),rt960,rt1,rt481,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt86,rt86,(247665886,1008496),rt1,rt231,rt112,rt112,rt112,rt231,rt112,rt112,rt112,rt231,rt112,rt961,rt97,rt97,rt89,rt85],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt1,rt0,rt880,rt0,rt881,rt3,rt1,rt0,rt3,rt4,rt1,rt2,rt0,rt0,rt1,rt1,rt2,rt1,(115841378,2322814),rt963,rt1,rt964,rt286,rt287] [rt75,rt75,rt75,rt75,rt75,rt75,rt87,rt87,rt3,rt1,rt232,rt113,rt113,rt113,rt232,rt113,rt113,rt113,rt232,rt113,rt965,rt288,rt288,rt286,rt287],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt233,rt4,rt2,rt0,rt294,rt199,rt0,(213585242,1201073),rt0,rt4,(247987475,1006679),rt0,rt3,rt1,rt1,rt1,rt0,rt10,rt0,(113198959,2382753),rt966,rt10,rt1,rt141,rt289] [rt13,rt13,rt13,rt13,rt13,rt13,rt290,rt290,rt1,(264287091,943641),rt234,rt114,rt114,rt114,rt234,rt114,rt114,rt114,rt234,rt114,rt967,rt142,rt142,rt141,rt289],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt2,rt4,rt4,rt6,rt2,rt107,rt2,rt6,rt6,rt0,rt4,rt0,rt8,rt2,rt6,rt6,rt8,rt4,rt6,rt217,rt124,rt1,rt3,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt2,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt4,rt2,rt1,rt2,rt107,rt0,rt1,rt0,rt0,rt3,rt1,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt217,rt124,rt0,rt3,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt3,rt1,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt1,rt1,rt0,rt4,rt0,(165459424,1587493),rt2,rt0,rt0,rt10,rt3,rt1,rt2,rt1,rt1,rt2,rt3,rt2,rt3,(123782480,2170249),(102690082,2639895),rt3,rt3,rt638,rt639] [rt145,rt145,rt145,rt145,rt145,rt145,rt640,rt640,rt3,rt3,rt313,rt98,rt98,rt98,rt313,rt98,rt98,rt98,rt313,rt98,rt98,rt641,rt641,rt638,rt639],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt12,rt0,rt1,rt0,rt0,rt4,rt2,rt2,rt0,rt8,rt0,rt2,rt1,rt4,rt0,rt0,rt2,rt2,rt0,rt217,rt124,rt2,rt1,rt143,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt0,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt144,rt144,rt143,rt26],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt2,rt2,rt0,rt3,rt1,rt2,rt3,rt0,rt0,rt2,rt0,rt4,rt1,rt3,rt1,(124534457,2155802),(103313924,2621799),rt0,rt3,rt642,rt643] [rt146,rt146,rt146,rt146,rt146,rt146,rt644,rt644,rt4,rt0,rt314,rt99,rt99,rt99,rt314,rt99,rt99,rt99,rt314,rt99,rt99,rt645,rt645,rt642,rt643],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt6,rt8,rt4,rt115,rt8,rt6,rt12,rt1,rt0,rt6,rt0,rt12,rt0,rt12,rt4,rt1,rt0,(124249145,2161283),rt124,rt1,rt0,rt291,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt1,rt0,rt56,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt4,rt11,rt11,rt292,rt292,rt291,rt26],
quote90 11937 116028378852 4677418719 172871807 1510376 0 0 0 0 0 0 [rt6,rt4,rt8,rt4,rt0,rt2,rt0,rt0,rt1,rt0,rt2,rt0,rt12,rt2,rt8,rt1,rt6,rt2,rt6,(133237521,2005603),rt8,rt3,rt3,rt646,rt647] [rt147,rt147,rt147,rt147,rt147,rt147,rt648,rt648,rt0,rt2,rt2,rt100,rt100,rt100,(177502780,1471996),rt100,rt100,rt100,rt0,rt100,rt100,rt883,rt883,rt646,rt647],
quote90 11937 124659738736 1614906897 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt0,rt3,rt4,rt0,rt2,rt1,rt3,rt4,(141646267,1878898),(118289620,2275778),rt1,(261468029,953553),rt649,rt650] [rt148,rt148,rt148,rt148,rt148,rt148,rt651,rt651,rt1,rt1,rt315,rt116,rt116,rt116,rt315,rt116,rt116,rt116,rt315,rt116,(123168850,2182038),rt652,rt652,rt649,rt650],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt4,rt8,rt2,rt6,rt6,rt2,rt2,rt0,rt4,rt0,rt2,rt0,rt2,rt0,rt2,rt8,rt2,rt2,rt1,(122780909,2189491),rt124,rt0,rt486,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt4,rt0,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt4,rt11,rt11,rt109,rt109,rt108,rt26],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt2,(173638506,1504022),rt3,rt2,rt1,rt3,rt2,rt0,rt4,rt3,rt1,rt3,rt4,rt0,rt0,(125687725,2133645),(103710250,2610303),rt1,rt1,rt653,rt654] [rt149,rt149,rt149,rt149,rt149,rt149,rt655,rt655,rt3,rt0,rt316,rt101,rt101,rt101,rt316,rt101,rt101,rt101,rt316,rt101,rt101,rt656,rt656,rt653,rt654],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt0,rt0,rt2,rt1,rt3,rt2,rt1,rt2,rt1,rt1,rt4,rt2,rt0,rt3,rt0,(126567289,2116747),(105469974,2567153),rt3,rt3,rt657,rt658] [rt150,rt150,rt150,rt150,rt150,rt150,rt659,rt659,rt3,rt3,rt349,rt117,rt117,rt117,rt0,rt117,rt117,rt117,rt349,rt117,(109820416,2463359),rt660,rt660,rt657,rt658],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [rt1,rt1,rt3,rt235,rt317,rt293,rt1,rt1,rt0,rt3,rt2,rt2,rt0,rt0,rt2,rt1,rt4,rt0,rt0,(122984712,2185576),(102424185,2647608),rt3,rt3,rt661,rt662] [rt17,rt17,rt17,rt17,rt17,rt17,rt663,rt663,rt1,(287651949,861492),rt318,rt118,rt118,rt118,rt318,rt118,rt118,rt118,rt318,rt118,(106648995,2539023),rt664,rt664,rt661,rt662],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,rt970,rt0,rt3,rt0,rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt1,rt3,rt3,(127421969,2100327),(106196594,2549817),rt1,rt1,rt971,(145255725,1824509)] [rt45,rt45,rt45,rt45,rt45,rt45,(76759325,3580486),(76759325,3580486),rt1,rt3,(179074468,1458971),rt500,rt500,rt500,(179074468,1458971),rt500,rt500,rt500,(179074468,1458971),rt500,(110577008,2445308),rt972,rt972,rt971,(145255725,1824509)]]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22093539377206888,40564535088144208,35920531047947728,48149202073083648,30753203089610124,44473889228184384,42680885758248576,50159247211021424⟩,⟨22093539011126396,37166354807950152,31495893347230168,43104856956995648,27892420961396420,40369448653067632,36429911376900000,45443086881512928⟩,⟨12906441895277108,28513981799173948,28177415079561212,35506027118837816,25743674549692948,33522255359925004,31600400970832912,37960404302335168⟩,⟨12906438890166116,26898461505764864,28177412074450220,34747448481591176,23270761963773768,32717101007789996,31600397965721920,37302085162910784⟩,⟨10355226038455796,25100834109809816,26789138598715312,33112355902114296,21284668519744820,30862768138096416,30398284059251160,35810133712042772⟩,⟨8855010389383213,25100833986591532,23502355963445124,31510051420435116,20042686296380056,30208002784391016,27999060275326328,34444454899762464⟩,⟨7996585893301671,22077504905517684,23502352798443676,30019826903572304,18929572896877068,27836344589302336,27653156778641712,32996884345894416⟩,⟨7996585731986583,22077504744202596,21564131773985836,29027036492500392,18018490485264032,27356441121005192,26146160560596028,32074751696463244⟩,⟨2790294917853612,20692486089158176,19625907340075992,27848935006259644,14002213128882204,26016114823717364,23886332363538288,30639243609240000⟩,⟨2790294753933204,18675337624245704,19625907176155584,26922396513755160,14002212964961796,24662435595590180,23886332199617880,29878352037353200⟩,⟨2790294612466560,18675337482779060,19625907034688940,26922396372288516,14002212823495152,24662435454123536,23886332058151236,29878351895886556⟩,⟨2206104291598556,16708614692197528,19625903837574668,26019018304804776,13931906532317844,23342595169407656,23886328861036964,29136479576005056⟩,⟨2206103447691128,16708613848290100,16722603069337888,24467283525462804,13063327744653430,22851188364225404,21819505439404364,27896494456513964⟩,⟨2206103297460376,10048357454530912,10916003070448432,17086269109318246,8720437875637757,15614700363729030,15356621754943316,20504071731946484⟩,⟨2975900056,4922483434745552,5373614256094323,10296094714939818,6137864664983886,11110828321128070,11511475945178154,16484439601322336⟩]
private theorem credit : claim92 p_11_1_0_0_0 mn introIndices startCap (flat92 51355293101942824) qs92 = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg 51355293101942824 ≤ 102378465053848917 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 vx1 102378465053848917 := approve _ lg mn tickets _ success 51355293101942824 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_1_0_0_0 102378465053848917 ≤ 106157866364721986 := by decide +kernel
end p_11_1_0_0_0_v
namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,35845697245,374072240],
vx0,
![3182819459376,110955457930,0,0],
vx0,
![0,0,0,328466653],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1239149317919,179947976380,0],
![28490019818544,0,0,1529988356],
![37259892838134,0,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905125659,113673927485,16762258615,562667914]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967154,546762948]
    | 3 => ![767455441351,58268899848,12751570099,270204070]
    | 4 => ![649613274801,55817115410,11628541749,297596490]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1695986327541,114554729205,16749872115,553583642]
    | 10 => vx13
    | 12 => ![1725931435541,114878751310,17042321625,550242367]
    | 13 => ![1614577595523,113673927485,16578821835,562667914]
    | 15 => ![1953639818323,117342474674,20334782764,512619767]
    | 16 => ![2791695178355,129564616960,27450749865,431307062]
    | 17 => vx13
    | 18 => ![1768590497541,115340282248,17458935580,545481637]
    | 23 => ![2092881527531,118094567719,19945029236,517073757]
    | 24 => ![1755715004541,114534786184,16731855402,553788657]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt482,rt0,rt483,rt484,rt485,rt2,rt2,rt1,rt3,rt2,rt1,rt0,rt3,rt1,rt0,rt2,rt1,rt2,(105340226,2570248),rt960,rt10,rt481,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt86,rt86,rt1,rt1,rt231,rt501,rt501,rt501,rt231,rt501,rt501,rt501,rt231,rt501,rt961,rt97,rt97,rt89,rt85],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,rt0,rt2,rt880,rt962,rt881,rt10,rt0,rt1,rt2,rt0,rt0,rt2,rt1,rt2,rt3,rt0,rt1,rt4,(114943996,2341120),rt963,rt3,rt964,rt286,rt287] [rt75,rt75,rt75,rt75,rt75,rt75,rt87,rt87,rt3,rt3,rt232,rt502,rt502,rt502,rt232,rt502,rt502,rt502,rt232,rt502,rt965,rt288,rt288,rt286,rt287],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt233,rt0,rt0,rt0,rt294,rt199,rt4,(213585242,1201073),rt0,rt1,(246021561,1017788),rt1,rt10,rt0,rt3,rt4,rt4,rt3,rt10,(112301577,2404163),rt966,rt1,rt882,rt141,rt289] [rt13,rt13,rt13,rt13,rt13,rt13,rt290,rt290,rt1,rt1,rt234,rt503,rt503,rt503,rt234,rt503,rt503,rt503,rt234,rt503,rt967,rt142,rt142,rt141,rt289],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt6,rt2,rt4,rt8,rt6,rt50,rt0,rt4,rt4,rt2,rt6,rt0,rt6,rt2,rt4,rt6,rt12,rt4,rt6,rt217,rt124,rt3,rt486,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt3,rt2,rt0,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt109,rt109,rt108,rt26],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,rt50,rt0,rt0,rt2,rt0,rt1,rt3,rt0,rt3,rt1,rt0,rt0,rt1,rt4,rt217,rt124,rt1,rt486,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt3,(283974363,874422),rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt109,rt109,rt108,rt26],
quote90 11937 114553928749 4980962762 141947998 1874351 0 0 0 0 0 0 [rt4,rt0,rt2,rt2,rt0,(169190566,1544858),rt1,rt0,rt2,rt1,rt1,rt1,rt2,rt3,rt1,rt0,rt1,rt0,rt3,(123754234,2170792),(102666649,2640574),rt3,rt3,(148589909,1780258),(144878603,1830192)] [rt673,rt673,rt673,rt673,rt673,rt673,(70806941,3891322),(70806941,3891322),(288332894,859098),rt1,(173122084,1508302),rt355,rt355,rt355,(173122084,1508302),rt355,rt355,rt355,(173122084,1508302),rt355,rt355,(148589980,1780257),(148589980,1780257),(148589909,1780258),(144878603,1830192)],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt0,rt2,rt4,rt4,rt2,rt0,rt1,rt4,rt4,rt6,rt0,rt2,rt2,rt0,rt1,rt0,rt2,rt217,rt124,rt0,rt1,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt2,rt0,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt109,rt109,rt108,rt26],
quote90 11937 114877925758 4785420029 144426380 1837006 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt0,(172144597,1516403),rt2,rt3,rt0,rt4,rt1,rt0,rt1,rt1,rt0,rt1,rt1,rt1,rt4,(124442350,2157572),(103237511,2624016),rt3,rt3,(148776778,1778123),(144939591,1829273)] [rt674,rt674,rt674,rt674,rt674,rt674,(71769559,3838741),(71769559,3838741),rt0,rt2,(174084702,1500324),rt356,rt356,rt356,(174084702,1500324),rt356,rt356,rt356,(174084702,1500324),rt356,rt356,(148776849,1778122),(148776849,1778122),(148776778,1778123),(144939591,1829273)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt4,rt8,rt6,rt4,rt4,rt6,rt6,rt0,rt4,rt4,rt4,rt4,rt1,rt6,rt8,rt0,rt1,(123351763,2178524),rt124,rt1,rt1,rt291,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt0,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt292,rt292,rt291,rt26],
quote90 11937 117341660960 4626809541 172328597 1514878 0 0 0 0 0 0 [rt4,rt6,rt8,rt4,rt3,rt1,rt0,rt2,rt0,rt2,rt8,rt2,rt4,rt0,rt2,rt2,rt4,rt8,rt4,(132189318,2021398),(107578453,2516848),rt1,rt3,(150880587,1754083),(145403355,1822285)] [rt675,rt675,rt675,rt675,rt675,rt675,(79089491,3469884),(79089491,3469884),rt1,rt0,rt4,rt357,rt357,rt357,(181404634,1439659),rt357,rt357,rt357,rt0,rt357,rt357,(150880587,1754083),(150880658,1754082),(150880587,1754083),(145403355,1822285)],
quote90 11937 129563788182 1322403220 202924386 1261313 0 0 0 0 0 0 [rt1,rt0,rt2,rt2,rt4,rt1,rt0,rt3,rt0,rt0,rt4,rt0,rt1,rt1,rt0,rt4,rt0,rt1,rt2,(148932769,1776340),(123554802,2174623),rt3,(265260996,940217),(155427531,1702126),(147110189,1797166)] [rt676,rt676,rt676,rt676,rt676,rt676,(106029679,2553799),(106029679,2553799),rt3,rt3,(208344822,1230684),rt358,rt358,rt358,rt1,rt358,rt358,rt358,(208344822,1230684),rt358,rt358,(155427601,1702125),(155427601,1702125),(155427531,1702126),(147110189,1797166)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt6,rt6,rt50,rt0,rt2,rt6,rt2,rt0,rt2,rt2,rt2,rt2,rt2,rt0,rt1,rt0,rt217,rt124,rt1,rt486,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt1,rt2,rt56,rt11,rt11,rt11,rt56,rt11,rt11,rt11,rt2,rt11,rt11,rt109,rt109,rt108,rt26],
quote90 11937 115339481916 5344375487 147957007 1787490 0 0 0 0 0 0 [rt0,rt2,rt1,rt3,rt2,rt2,rt3,rt2,rt3,rt0,rt0,rt4,rt0,rt1,rt3,rt3,rt2,rt3,rt2,(125422618,2138739),(104050743,2601013),rt3,(254364798,978528),(149042985,1775081),(145026473,1827964)] [rt677,rt677,rt677,rt677,rt677,rt677,(73140875,3763837),(73140875,3763837),rt0,rt0,(175456018,1488959),rt359,rt359,rt359,(175456018,1488959),rt359,rt359,rt359,(175456018,1488959),rt359,rt359,(149043056,1775080),(149043056,1775080),(149042985,1775081),(145026473,1827964)],
quote90 11937 118093763096 2562437175 169025601 1546743 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,rt4,(201464880,1273409),rt2,(316633083,759596),rt2,rt1,rt1,rt4,rt2,rt0,rt1,rt0,rt4,rt1,rt1,(131272251,2035217),(110232901,2453518),rt3,rt3,(150631543,1756929),(145686943,1818012)] [rt678,rt678,rt678,rt678,rt678,rt678,(83565565,3278467),(83565565,3278467),rt3,rt1,(185880708,1402564),rt504,rt504,rt504,(185880708,1402564),rt504,rt504,rt504,(185880708,1402564),rt504,(114779805,2345037),(150631614,1756928),(150631614,1756928),(150631543,1756929),(145686943,1818012)],
quote90 11937 114533968449 1562574590 141795314 1876652 0 0 0 0 0 0 [rt3,rt3,rt3,(253512907,981523),(229203455,1112820),(169008579,1546938),rt3,rt2,rt2,rt0,rt0,rt4,rt1,rt4,rt0,rt0,rt0,rt0,rt0,(123711842,2171606),(103805292,2607546),rt3,rt3,(148578397,1780389),(145000250,1828359)] [rt679,rt679,rt679,rt679,rt679,rt679,(72726982,3786445),(72726982,3786445),rt3,rt3,(175042125,1492389),rt505,rt505,rt505,(175042125,1492389),rt505,rt505,rt505,(175042125,1492389),rt505,(108087070,2504714),(148578468,1780389),(148578468,1780389),(148578397,1780389),(145000250,1828359)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,(169315678,1543429),rt2,rt1,rt0,rt4,rt3,rt2,rt10,rt1,rt0,rt1,rt1,rt3,rt1,(123783378,2170232),(103866109,2605782),rt1,rt3,rt295,rt973] [rt41,rt41,rt41,rt41,rt41,rt41,rt974,rt974,rt3,rt3,(175144679,1491539),rt11,rt11,rt11,(175144679,1491539),rt11,rt11,rt11,(175144679,1491539),rt11,(108150396,2503203),rt296,rt296,rt295,rt973]]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226854223273120,38697849934210448,34053845894013956,46282516919149880,28886517935676356,42607204074250608,40814200604314800,48292562057087648⟩,⟨20226853856521972,35299669653345728,29629208192625744,41238171802391232,26025735806791992,38502763498463200,34563226222295572,43576401726908496⟩,⟨10911552627414688,26653874813026728,26310729924780656,33639341964057324,23876989394912396,31655570205144460,29733715816052364,36093719147554608⟩,⟨10911548283701692,25024402032557400,26310725581067660,32880761988208672,21404075470391212,30850414514407440,29733711472339368,35435398669528228⟩,⟨8352284093741151,23225296127562888,24910795790043540,31243600477436984,19410202235889568,28993759545821928,28531596169950472,33943234849744464⟩,⟨6990616155057965,23225295748571564,21599093071791740,29639939228470836,18153620249835924,28338251960210256,26126837011833872,32576816662071160⟩,⟨5989022020413856,20204039062068156,21599088417265076,28143543921468020,17052355020961220,25962988585403272,25778544361919348,31127792121717236⟩,⟨5989021683843964,20204038725498264,19647829781088780,27151105477473148,16130410267679048,25483075788555452,24267775309676284,30204600854305184⟩,⟨920143603671240,18371900190288436,17184812617845722,23405521022769356,12132061814699832,24142424724254108,22001052687507448,28767349069068048⟩,⟨920141355275324,16405502833541290,17184810369449806,22704593883677816,12132059566303916,22753244857838448,22001050439111532,28004947228383616⟩,⟨920140702595424,16405502180861390,17184809716769906,22704593230997916,12132058913624016,22753244205158552,22001049786431632,28004946575703720⟩,⟨332697618755287,14488262400444234,17184805166995202,22021186912794984,12058499859474576,21438235762146240,22001045236656928,27261602423447708⟩,⟨332691814384439,14488256596073386,14376114771251034,20765693689699012,11189916111346744,20923417116167832,19901886775730652,25881750929662844⟩,⟨332691664066583,8369838094586381,8758745438186538,14366874575832672,6847026242243964,13640066901800564,13353757191070154,18247997932582744⟩,⟨2105117870,4710702651751783,4447993748310117,9158694294944030,5109870193600963,9867773259348602,9557861836793210,14315764902540848⟩]
private theorem credit : claim92 p_11_1_1_0_0 mn introIndices startCap (flat92 49488607950023120) qs92 = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg 49488607950023120 ≤ 100452699991033254 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 vx1 100452699991033254 := approve _ lg mn tickets _ success 49488607950023120 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_1_1_0_0 100452699991033254 ≤ 104050274346850955 := by decide +kernel
end p_11_1_1_0_0_v
namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,6563106067,403751803],
![0,0,26289650891,0],
![2212810928321,0,0,0],
![639372814661,0,0,0],
![0,100888083666,0,0],
![0,0,0,420383284],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,921704095130,188040234,0],
![29015233440298,0,182752879528,1408392126],
![17191810043493,0,0,0],
![0,310517482196,0,0],
![19871830034561,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543495683,104553484278,16762255520,553441263]
  | some i => match i.val with
    | 1 => ![339162342115,51041100438,8669967153,546762948]
    | 3 => ![738978220801,59395480719,13236652829,259662526]
    | 4 => ![598187407801,55423529064,11628541748,303476355]
    | 5 => ![1347123775873,103893654243,15386824228,569158558]
    | 7 => ![1347123775873,103893654243,15573434570,567027028]
    | 9 => ![1393456499873,104156385859,15916034980,563111398]
    | 10 => ![1347123775873,103893654243,15386824228,569158558]
    | 12 => ![1416999054085,104289920109,16184937975,560039303]
    | 13 => ![1347123775873,103893654243,16578821870,562668044]
    | 15 => ![1683020312873,107321072810,21803386574,582994723]
    | 16 => ![2345706809873,122528562568,26792609495,438826923]
    | 17 => ![1347123775873,103893654243,15954821940,562668503]
    | 18 => ![1483116542958,104686774224,16940130290,551409893]
    | 23 => ![1613989640873,106198081288,18434957255,534327918]
    | 24 => ![1386857459873,104118982729,15840661450,563972148]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),rt4,rt4,rt591,rt592,rt593,rt2,rt0,rt0,rt3,rt4,rt10,rt0,rt10,rt3,rt2,rt4,rt1,rt0,(98298006,2767293),(81915177,3345820),rt3,rt0,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,(46443320,6003833),(46443320,6003833),(234700317,1081760),(234700317,1081760),(138129823,1931885),rt506,rt506,rt506,(138129823,1931885),rt506,rt506,rt506,(138129823,1931885),rt506,(85294028,3207929),rt97,rt97,rt89,rt85],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt975,rt0,rt1,rt594,(136268633,1959930),rt3,(224674142,1138414),rt3,rt2,rt1,rt1,rt0,rt1,rt0,rt3,rt4,rt0,rt1,(109043148,2481903),(89537105,3050579),rt3,rt976,rt360,rt361] [rt59,rt59,rt59,rt59,rt59,rt59,(59295830,4673478),(59295830,4673478),rt0,rt1,(150982333,1752920),rt362,rt362,rt362,(150982333,1752920),rt362,rt362,rt362,(150982333,1752920),rt362,rt362,rt363,rt363,rt360,rt361],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt2,rt0,rt871,rt596,rt0,(207525418,1235314),rt4,rt2,(230594018,1104963),rt1,rt2,rt4,rt1,rt0,rt0,rt2,rt0,(105259358,2572178),(86853122,3144302),rt3,rt882,rt141,rt364] [rt13,rt13,rt13,rt13,rt13,rt13,(54769952,5070105),(54769952,5070105),rt3,rt1,(146456455,1806416),rt365,rt365,rt365,(146456455,1806416),rt365,rt365,rt365,(146456455,1806416),rt365,rt365,rt142,rt142,rt141,rt364],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt12,rt6,rt2,rt4,rt6,rt977,rt1,rt2,rt4,rt0,rt8,rt1,rt8,rt1,rt2,rt6,rt8,rt4,rt4,(113504850,2375455),rt884,rt10,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt297,rt297,rt8,rt2,rt267,rt54,rt54,rt54,rt267,rt54,rt54,rt54,rt4,rt54,rt54,rt169,rt169,rt168,rt53],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt2,rt107,rt1,rt2,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt4,rt0,rt1,rt0,(113943933,2364980),rt884,rt3,rt1,rt366,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt297,rt297,rt3,rt3,rt267,rt54,rt54,rt54,rt267,rt54,rt54,rt54,rt267,rt54,rt54,rt367,rt367,rt366,rt53],
quote90 11937 104155594697 5360157703 134881577 1980830 0 0 0 0 0 0 [rt0,rt4,rt2,rt0,rt1,(160767963,1641102),rt0,rt0,rt2,rt1,rt0,rt3,rt1,rt10,rt10,rt2,rt3,rt0,rt3,(114750051,2345747),(93585223,2910283),rt3,rt3,(148057108,1786346),(144578370,1834716)] [rt680,rt680,rt680,rt680,rt680,rt680,(66121987,4175853),(66121987,4175853),rt3,rt1,(157808490,1674919),rt368,rt368,rt368,(157808490,1674919),rt368,rt368,rt368,(157808490,1674919),rt368,rt368,(148057179,1786345),(148057179,1786345),(148057108,1786346),(144578370,1834716)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt4,rt4,rt4,rt0,rt2,rt4,rt0,rt0,rt2,rt6,rt0,rt6,rt2,rt2,rt2,rt0,rt0,rt1,rt0,(113504850,2375455),rt884,rt2,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt297,rt297,rt1,rt1,rt267,rt54,rt54,rt54,rt267,rt54,rt54,rt54,rt267,rt54,rt54,rt169,rt169,rt168,rt53],
quote90 11937 104289113464 5187835350 137160420 1946492 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt2,(163484160,1610064),rt1,rt0,rt0,rt4,rt1,rt2,rt10,rt0,rt4,rt0,rt0,rt1,rt0,(115382765,2331625),(94034031,2894728),rt3,rt1,(148228931,1784383),(144626318,1833993)] [rt681,rt681,rt681,rt681,rt681,rt681,(66878790,4128717),(66878790,4128717),rt0,rt0,(158565294,1666271),rt369,rt369,rt369,(158565294,1666271),rt369,rt369,rt369,(158565294,1666271),rt369,rt369,(148229002,1784382),(148229002,1784382),(148228931,1784383),(144626318,1833993)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt3,rt2,rt6,rt8,rt4,rt115,rt6,rt4,rt4,rt1,rt4,rt8,rt0,rt4,rt0,rt6,rt6,rt2,rt2,(116309550,2313820),rt884,rt0,rt2,rt682,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt297,rt297,rt4,rt0,rt4,rt54,rt54,rt54,rt267,rt54,rt54,rt54,rt4,rt54,rt54,rt370,rt370,rt682,rt53],
quote90 11937 107320178348 5013001509 184774392 1411732 0 0 0 0 0 0 [rt4,rt8,rt4,rt12,rt1,rt0,rt0,rt6,rt1,rt0,rt1,rt0,rt6,rt4,rt4,rt1,rt4,rt4,rt6,(128602644,2077644),(99105352,2743875),rt1,rt3,(151818994,1743360),(145168113,1825830)] [rt683,rt683,rt683,rt683,rt683,rt683,(75430328,3643567),(75430328,3643567),rt6,rt4,rt2,rt371,rt371,rt371,rt2,rt371,rt371,rt371,rt2,rt371,rt371,(151819065,1743359),rt2,(151818994,1743360),(145168113,1825830)],
quote90 11937 122527773529 1742068677 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt10,rt2,rt0,rt0,rt2,rt3,rt2,rt4,rt3,rt3,rt4,rt1,rt0,rt2,rt0,rt2,rt0,(140341991,1898551),(111738537,2417596),rt0,rt3,rt978,rt979] [rt237,rt237,rt237,rt237,rt237,rt237,(96733090,2812686),(96733090,2812686),rt3,rt10,(188419593,1381523),rt372,rt372,rt372,(188419593,1381523),rt372,rt372,rt372,(188419593,1381523),rt372,rt372,rt980,rt980,rt978,rt979],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt3,rt2,rt4,rt21,rt4,rt2,rt0,rt2,rt4,rt1,rt2,rt1,rt2,rt0,rt2,rt6,rt1,rt2,rt2,(114841315,2343570),rt884,rt4,(252724546,984295),rt298,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt297,rt297,rt2,rt0,rt2,rt54,rt54,rt54,rt267,rt54,rt54,rt54,rt267,rt54,rt54,rt373,rt373,rt298,rt53],
quote90 11937 104685979166 5698070000 143560354 1850056 0 0 0 0 0 0 [rt0,rt1,rt2,rt3,rt1,rt0,rt3,rt0,rt10,rt10,rt0,rt0,rt2,rt3,rt3,rt3,rt2,rt1,rt1,(117159688,2297487),(95294468,2854415),rt1,rt1,rt981,rt982] [rt238,rt238,rt238,rt238,rt238,rt238,(69004208,3996341),(69004208,3996341),(279735232,889327),rt3,(160690711,1641985),rt374,rt374,rt374,(160690711,1641985),rt374,rt374,rt374,(160690711,1641985),rt374,rt374,rt983,rt983,rt981,rt982],
quote90 11937 106197291501 3218133934 156228379 1692975 0 0 0 0 0 0 [rt10,rt0,rt10,rt0,(252533615,984966),(186211626,1399821),rt2,(277400228,897536),rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt0,(120676928,2229913),(97789377,2782047),rt3,rt3,rt984,rt985] [rt239,rt239,rt239,rt239,rt239,rt239,(73211259,3759992),(73211259,3759992),rt3,rt3,(164897762,1593911),rt375,rt375,rt375,(164897762,1593911),rt375,rt375,rt375,(164897762,1593911),rt375,rt375,rt986,rt986,rt984,rt985],
quote90 11937 104118169411 2241176233 134242818 1990455 0 0 0 0 0 0 [rt3,rt1,rt3,(240009960,1051757),rt1,(160006614,1649802),(280047041,888230),(249734931,996805),rt0,rt4,rt4,rt0,rt0,rt0,rt1,rt3,rt2,rt0,rt1,(114572701,2349979),(93459423,2914643),rt1,(252600053,984732),rt987,rt988] [rt240,rt240,rt240,rt240,rt240,rt240,(65909855,4189065),(65909855,4189065),rt3,rt1,(157596358,1677343),rt376,rt376,rt376,(157596358,1677343),rt376,rt376,rt376,(157596358,1677343),rt376,rt376,rt989,rt989,rt987,rt988],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt1,rt2,rt0,(259562714,960252),rt0,rt1,rt3,rt1,rt0,rt1,rt0,rt4,rt0,rt2,rt0,(116741158,2305528),(94997590,2863027),rt3,rt3,rt295,rt684] [rt41,rt41,rt41,rt41,rt41,rt41,(68503596,4027521),(68503596,4027521),rt1,(278735934,892840),(160190099,1647705),rt507,rt507,rt507,(160190099,1647705),rt507,rt507,rt507,(160190099,1647705),rt507,(98916066,2749366),rt296,rt296,rt295,rt684]]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16967074866827884,35438070577765208,30794066537568720,43022737562704648,25626738579231120,39347424717805376,37554421247869560,45032782700642408⟩,⟨16967074562172896,32039890358996652,26369428898276668,37978392508042144,22765956512442916,35242984204114116,31303446927946496,40316622432559424⟩,⟨10269385755408864,24224032488534352,23050950387202848,30379562426479448,20705456888424240,28395790667566644,26473936278474552,32833939609976792⟩,⟨10269380841201784,22779599228266916,23050945472995768,29620981880136720,19218684545666996,27599768748150088,26473931364267472,32175618561456324⟩,⟨7867835831975452,21188273057269924,21888978245230376,28094621329464440,17474942670025888,25988225741201304,25380794617044616,30706566019694912⟩,⟨7015617202693000,21188272601639492,19084749306948944,26713351219395104,16383225528253362,25442776116942308,23263842582798904,29416358157346364⟩,⟨5561999650706101,18550755284694148,19084744093394988,25293673452628076,15349433155004854,23356335692579140,22942368655718028,28042323870783000⟩,⟨5561999515460013,18550755149448060,17394400902812788,24450808546390244,14533813561067206,22955870523342636,21610014026210292,27206094657688828⟩,⟨596031047376635,16941960922397528,15157330108844508,23278222401672536,10963062536683456,21823479591658716,19592001423008420,25915243627256620⟩,⟨596028345247623,15100163304773204,15157327406715496,22363189582041776,10963059834554444,20599767925588832,19591998720879408,25202762930282740⟩,⟨596027810590539,15100162770116120,15157326872058412,22363189047384692,10963059299897360,20599767390931748,19591998186222324,25202762395625656⟩,⟨260672358590795,13304406812804910,15157320957355132,21471028768117204,10888843986474952,19406645236386116,19591992271519044,24508090435948632⟩,⟨260668426624991,13304402880839106,12674542258928606,20109921176932684,10101568082073286,18954623643414296,17736506487123624,23395036418096012⟩,⟨260667996410592,7964032909587769,7708992295792763,13425048616791166,6165207789679569,12383614747338668,11893115335250558,16637414928538036⟩,⟨2388327276,4508776654192321,3919243131371714,8428017397236759,4590663697863512,9146640474129578,8509904440907950,13065881217174018⟩]
private theorem credit : claim92 p_11_3_1_0_0 mn introIndices startCap (flat92 46228829108856032) qs92 = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg 46228829108856032 ≤ 94902032335961085 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 vx1 94902032335961085 := approve _ lg mn tickets _ success 46228829108856032 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_3_1_0_0 94902032335961085 ≤ 98499606691778786 := by decide +kernel
end p_11_3_1_0_0_v
namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx26,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,29513403464,465960022],
vx0,
vx27,
vx0,
![0,0,0,537292140],
![0,45382573981,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,8610221853,1470720006],
![64597670102492,871410822503,165225685828,0],
vx0,
![0,208269930973,0,0],
![0,135058173418,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076815510,114304850320,18469752360,464364921]
  | some i => match i.val with
    | 1 => vx28
    | 3 => ![767455443631,58268899848,12751569895,278809628]
    | 4 => ![595596400803,54817640343,11113764530,364869780]
    | 5 => vx29
    | 7 => ![1614577599669,113673920819,15573435030,562667710]
    | 9 => ![1671672557033,120658672043,19663631390,543235628]
    | 10 => vx29
    | 12 => ![1691322490941,121161874489,19965862420,536745570]
    | 13 => ![1614577599669,113674079139,16578822330,562667710]
    | 15 => ![1832263337757,121641656450,20254037624,493614746]
    | 16 => ![2505318738625,128424952787,23875525280,382909588]
    | 17 => ![1614577599669,113673920819,15954822195,562667710]
    | 18 => ![1739618968625,117294141069,17642785810,520794278]
    | 23 => ![1841654745261,117141092573,17550856350,491018794]
    | 24 => ![1683267542418,115008858605,16041437624,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(197021484,1310234),(158888282,1662580),rt4,(149258685,1772616),(134946213,1979856),(99505764,2732261),rt0,rt350,rt2,rt4,(202909654,1261435),rt0,rt3,rt0,rt0,rt4,rt0,rt1,rt1,(92622260,2943656),rt906,rt3,rt1,rt137,rt95] [rt153,rt153,rt153,rt153,rt153,rt153,rt86,rt86,rt685,rt685,rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt138,rt138,rt137,rt95],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,(224720581,1138151),rt1,(211101148,1215109),(190858577,1361309),(140734073,1892643),rt3,rt1,rt0,rt4,rt0,rt0,rt1,rt2,rt1,rt1,rt2,rt2,rt1,(102226031,2653355),(56954824,4871694),rt10,rt1,rt686,rt687] [rt154,rt154,rt154,rt154,rt154,rt154,rt87,rt87,rt688,rt688,rt319,rt119,rt119,rt119,rt319,rt119,rt119,rt119,rt319,rt119,(93398221,2916764),rt689,rt689,rt686,rt687],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [(245897425,1018489),rt0,rt0,rt2,(168422885,1553631),(124190582,2162409),rt2,rt1,rt0,rt2,(215506546,1190216),rt4,rt3,rt2,rt0,rt4,rt0,rt3,rt2,(98372371,2765136),(53678570,5176999),rt1,rt1,rt690,rt691] [rt155,rt155,rt155,rt155,rt155,rt155,rt692,rt692,rt693,rt693,rt320,rt120,rt120,rt120,rt320,rt120,rt120,rt120,rt320,rt120,(88025607,3102963),rt694,rt694,rt690,rt691],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt8,rt4,rt6,rt6,rt6,rt2,rt4,rt0,rt8,rt1,rt6,rt1,rt2,rt4,rt8,rt6,rt2,rt6,rt12,rt695,rt178,rt3,rt990,rt241,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt242,rt242,rt241,rt76],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt107,rt1,rt0,rt1,rt2,rt1,rt3,rt0,rt1,rt1,rt4,rt0,rt0,rt0,(106086631,2552440),rt178,rt3,rt1,rt696,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt697,rt697,rt696,rt76],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,(198622472,1296965),rt0,rt0,rt2,rt1,rt3,rt0,rt0,rt1,rt10,rt1,rt3,rt1,rt3,(115710622,2325326),(60952126,4542451),rt1,(243198313,1033741),rt991,rt992] [rt243,rt243,rt243,rt243,rt243,rt243,rt993,rt993,(171180252,1524395),(171180252,1524395),rt698,rt170,rt170,rt170,rt698,rt170,rt170,rt170,rt698,rt170,rt170,rt994,rt994,rt991,rt992],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt8,rt0,rt0,rt1,rt0,rt4,rt2,rt0,rt0,rt2,rt2,rt6,rt0,rt0,rt0,rt0,rt4,rt4,rt2,rt695,rt178,rt1,rt990,rt241,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt242,rt242,rt241,rt76],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt0,rt2,rt2,rt3,rt0,(201675311,1271665),rt2,(255872043,973228),rt2,rt0,rt3,rt0,rt10,rt0,rt2,rt2,rt0,rt3,rt1,(116421754,2311664),(61326724,4512817),rt3,(243527899,1031878),rt699,rt700] [rt156,rt156,rt156,rt156,rt156,rt156,rt701,rt701,rt0,(172232289,1515676),rt321,rt102,rt102,rt102,rt321,rt102,rt102,rt102,rt321,rt102,rt102,rt702,rt702,rt699,rt700],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt4,rt4,rt2,rt6,rt6,rt4,rt0,rt0,rt12,rt0,rt4,rt0,rt8,rt8,rt0,rt0,(108452248,2496001),rt178,rt1,rt1,rt703,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt2,rt4,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt704,rt704,rt703,rt76],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt8,rt8,rt8,rt2,rt2,rt0,rt0,rt4,rt0,rt1,rt8,rt2,rt4,rt1,rt0,rt0,rt6,rt4,rt2,(117099815,2298637),(64013564,4319794),rt10,rt1,rt995,rt996] [rt30,rt30,rt30,rt30,rt30,rt30,rt997,rt997,rt0,rt0,rt705,rt202,rt202,rt202,rt705,rt202,rt202,rt202,rt705,rt202,(104973600,2578995),rt998,rt998,rt995,rt996],
quote90 11937 128424140426 1390377894 202334887 1266199 0 0 0 0 0 0 [rt3,rt1,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt0,(125620962,2134928),(76844417,3576447),rt3,rt1,rt999,rt1000] [rt244,rt244,rt244,rt244,rt244,rt244,rt1001,rt1001,(215812763,1188486),rt1,rt706,rt203,rt203,rt203,rt706,rt203,rt203,rt203,rt706,rt203,(126014467,2127368),rt1002,rt1002,rt999,rt1000],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt0,rt6,rt6,rt50,rt2,rt2,rt6,rt2,rt1,rt2,rt1,rt0,rt0,rt8,rt2,rt1,rt2,(106984013,2531031),rt178,rt2,(239153810,1056595),rt707,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt2,rt2,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt708,rt708,rt707,rt76],
quote90 11937 117293341802 5279507665 149515057 1769686 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt0,rt0,rt3,rt0,rt1,rt3,rt0,rt2,rt1,rt1,rt1,rt1,rt0,rt0,rt2,(110955691,2436274),(62247425,4444208),rt1,(240994555,1046193),rt1003,rt1004] [rt245,rt245,rt245,rt245,rt245,rt245,rt1005,rt1005,rt1006,rt1006,rt709,rt204,rt204,rt204,rt709,rt204,rt204,rt204,rt709,rt204,(102077371,2657667),rt1007,rt1007,rt1003,rt1004],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt0,rt0,rt1,rt3,rt0,rt1,rt4,rt2,rt2,rt1,rt1,rt0,rt1,rt0,rt4,(110739388,2441434),(64192598,4307182),rt3,rt1,rt1008,rt1009] [rt246,rt246,rt246,rt246,rt246,rt246,rt1010,rt1010,(180280916,1448972),(180280916,1448972),rt710,rt205,rt205,rt205,rt710,rt205,rt205,rt205,rt710,rt205,(105267192,2571991),rt1011,rt1011,rt1008,rt1009],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt1,rt1,rt1,rt235,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt2,rt0,rt1,(107187815,2526168),(61173168,4524964),rt3,(239248265,1056061),rt1012,rt1013] [rt17,rt17,rt17,rt17,rt17,rt17,rt1014,rt1014,rt1015,rt1015,rt711,rt206,rt206,rt206,rt711,rt206,rt206,rt206,rt711,rt206,(100315735,2708766),rt1016,rt1016,rt1012,rt1013],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt1,rt0,rt4,rt2,rt2,rt968,rt1,rt3,rt2,rt2,(247335814,1010361),rt2,rt3,rt2,rt1,rt1,rt1,rt10,rt1,(112901495,2389850),(66030749,4181535),rt1,(241896372,1041097),(141737205,1877527),(138617879,1924530)] [rt22,rt22,rt22,rt22,rt22,rt22,(75461739,3642076),(75461739,3642076),(185443250,1406189),(185443250,1406189),(111344638,2426994),rt508,rt508,rt508,(111344638,2426994),rt508,rt508,rt508,(111344638,2426994),rt508,(108281512,2500075),(141737276,1877526),(141737276,1877526),(141737205,1877527),(138617879,1924530)]]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748265238747236,42219260949684560,37575256909488072,49803927934623992,32407928951150468,46128615089724720,44335611619788912,51813973072561768⟩,⟨23748264927379636,38821080724203384,33150619263483404,44759582873248888,29547146877649652,42024174569320864,38084637293153232,47097812797766160⟩,⟨14623895997398196,30165488995269836,29832140872813660,37160752912090264,27536867411864104,35176981153177452,33255126764085368,39615130095587600⟩,⟨14623893485722044,28556795278550832,29832138361137508,36402174768278456,24925488250461064,34386159850733780,33255124252409216,38956811449598064⟩,⟨12009952683014460,26755560754368480,28449567816807500,34768094160064972,22939395164303484,32529863227016284,32053010703809840,37465984760634280⟩,⟨10557996202551034,26755560598465112,25161644634145520,33165587323022308,21697412908253636,31873692335584760,29654305302975688,36102263369031800⟩,⟨9722857621148142,23741213007103976,25161641986418616,31676061708531340,20587261500356948,29499998948078960,29308713373031076,34654131884897708⟩,⟨9722857461966698,23741212847922532,23231793781578364,30684205461671476,19681894351241436,29020099960482936,27802970234083116,33732726804702040⟩,⟨4448256208902838,22356125492195656,21301928347962892,29507419509164244,15660174419931430,27679754226754848,25545101371491340,32297945692629464⟩,⟨4448256037763498,20338337232797972,21301928176823552,28582856953664188,15660174248792090,26325435204142444,25545101200352000,31537061654319632⟩,⟨4448255797190954,20338336992225428,21301927936251008,28582856713091644,15660174008219546,26325434963569900,25545100959779456,31537061413747088⟩,⟨3864814214351590,18370990813951772,21301925144029240,27681405596118180,15590616455070878,25004971291161896,25545098167557688,30795196851034088⟩,⟨3864810993427114,18370987593027296,18395736768158488,26129666578165964,14722035290389416,24513562108962596,23479327409880944,29556045706528572⟩,⟨1193695226358679,12431864412823714,12583366306159532,18750688950045992,10379145419498092,17275573090332832,17019192768450572,22165927473794516⟩,⟨1773620008,5116562277919495,6085694379104371,11202254883403858,6891651177566526,12060222502619420,12977343783050886,18145915108103780⟩]
private theorem credit : claim92 p_11_8_8_0_0 mn introIndices startCap (flat92 53010020632745216) qs92 = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg 53010020632745216 ≤ 98086266822835331 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 vx1 98086266822835331 := approve _ lg mn tickets _ success 53010020632745216 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_8_8_0_0 98086266822835331 ≤ 102014668182458344 := by decide +kernel
end p_11_8_8_0_0_v
namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,24166855243,374072240],
![0,85831654198,0,0],
![2029214453868,0,0,0],
vx0,
![0,0,8398783854,0],
![0,0,0,420193336],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,2484986644,1645717156,1438261672],
![29936565957472,1132539399913,181582317372,0],
![17359175789079,0,0,0],
vx0,
![19607775915636,129248735095,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905136183,114014114473,16762258615,553441267]
  | some i => match i.val with
    | 1 => ![339162336711,51041099034,8669967154,546762948]
    | 3 => ![767455439773,58268899848,12751570099,270204070]
    | 4 => ![649613274800,55817115410,11628541749,297596490]
    | 5 => vx30
    | 7 => ![1614577597137,113673907249,15954821905,562668468]
    | 9 => ![1694712673540,114675914747,16891626210,551963868]
    | 10 => vx30
    | 12 => ![1723706352375,115038453449,17230575475,548090493]
    | 13 => ![1614577592871,113674122211,16578821835,562667743]
    | 15 => ![1943786418618,118332829955,20259474910,513480518]
    | 16 => ![2743663960540,134461181457,29154233585,411841593]
    | 17 => vx30
    | 18 => ![1761637487771,115396927018,17565747341,544260938]
    | 23 => ![2113426358075,118842354320,20140820289,514835808]
    | 24 => ![1732572329095,114269130798,16511309300,556309873]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478317,1463912),rt482,rt2,rt483,rt484,rt485,rt1,rt350,rt0,rt0,rt1,rt2,rt1,rt4,rt2,rt1,rt1,rt10,rt2,(97622442,2786889),(66194494,4171337),rt3,rt1,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt86,rt86,(185903117,1402378),(185903117,1402378),(111620753,2420407),rt377,rt377,rt377,(111620753,2420407),rt377,rt377,rt377,(111620753,2420407),rt377,rt377,rt97,rt97,rt89,rt85],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(209766414,1222651),rt0,rt880,rt962,rt881,rt3,rt0,rt1,rt0,rt2,rt2,rt0,rt2,rt2,rt3,rt4,rt1,rt0,(107226212,2525252),(74359301,3697283),rt3,rt964,rt286,rt287] [rt75,rt75,rt75,rt75,rt75,rt75,rt87,rt87,(208833468,1227923),(208833468,1227923),(125388694,2139390),rt509,rt509,rt509,(125388694,2139390),rt509,rt509,rt509,(125388694,2139390),rt509,(92681450,2941605),rt288,rt288,rt286,rt287],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt233,rt2,rt1,rt2,rt294,rt199,rt0,(213585242,1201073),rt4,rt1,(229114045,1113325),rt2,rt3,rt4,rt2,rt0,rt4,rt3,rt1,(104583794,2588295),(72112804,3819993),rt3,rt1,rt141,rt289] [rt13,rt13,rt13,rt13,rt13,rt13,rt290,rt290,(202524322,1264629),(202524322,1264629),(121600529,2212169),rt378,rt378,rt378,(121600529,2212169),rt378,rt378,rt378,(121600529,2212169),rt378,rt378,rt142,rt142,rt141,rt289],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt6,rt6,rt6,rt6,rt4,rt50,rt0,rt2,rt4,rt0,rt8,rt0,rt4,rt0,rt6,rt4,rt6,rt0,rt6,rt1017,rt885,rt1,rt3,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt0,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt109,rt109,rt108,rt26],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt0,rt4,rt2,rt2,rt0,rt1,rt2,rt1,(250105430,994711),rt3,rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt1017,rt885,rt1,rt3,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,(222211594,1152329),rt1,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt109,rt109,rt108,rt26],
quote90 11937 114675099434 4976544043 143149302 1856250 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt0,(170622423,1529018),rt1,rt1,rt2,rt3,rt1,rt3,rt4,rt1,rt3,rt1,rt1,rt0,rt3,(116369989,2312658),(80650507,3397431),rt3,rt3,(148680487,1779223),(144876009,1830231)] [rt712,rt712,rt712,rt712,rt712,rt712,(70765994,3893559),(70765994,3893559),(226501928,1128085),(226501928,1128085),(135997267,1964019),rt379,rt379,rt379,(135997267,1964019),rt379,rt379,rt379,(135997267,1964019),rt379,rt379,(148680558,1779222),(148680558,1779222),(148680487,1779223),(144876009,1830231)],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt0,rt2,rt0,rt4,rt0,rt0,rt0,rt6,rt0,rt4,rt1,rt1,rt0,rt2,rt0,rt1,rt2,rt1017,rt885,rt1,rt1,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt0,rt0,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt109,rt109,rt108,rt26],
quote90 11937 115037632142 4779350576 146021749 1812967 0 0 0 0 0 0 [rt0,rt4,rt4,rt0,rt0,rt0,rt0,rt3,rt1,rt2,rt1,rt2,rt3,rt0,rt0,rt0,rt4,rt3,rt0,(117167515,2297336),(81203234,3374874),rt3,rt3,(148897068,1776748),(144935059,1829341)] [rt713,rt713,rt713,rt713,rt713,rt713,(71698034,3842648),(71698034,3842648),rt1,rt2,(136929307,1949974),rt380,rt380,rt380,(136929307,1949974),rt380,rt380,rt380,(136929307,1949974),rt380,rt380,(148897139,1776747),(148897139,1776747),(148897068,1776748),(144935059,1829341)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt8,rt6,rt6,rt115,rt6,rt4,rt2,rt1,rt2,rt4,rt1,rt12,rt2,rt6,rt12,rt0,rt2,(115633979,2326799),rt885,rt0,rt1,rt291,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt6,rt1,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt292,rt292,rt291,rt26],
quote90 11937 118332038892 4588643930 171690390 1520167 0 0 0 0 0 0 [rt6,rt2,rt8,rt4,rt0,rt1,rt0,rt2,rt0,rt1,rt2,rt1,rt8,rt1,rt21,rt2,rt6,rt8,rt6,(124294338,2160415),(85398752,3203655),rt1,rt1,(150832467,1754633),(145383287,1822587)] [rt714,rt714,rt714,rt714,rt714,rt714,(78772743,3484919),(78772743,3484919),rt0,rt0,(144004017,1843370),rt381,rt381,rt381,(144004017,1843370),rt381,rt381,rt381,(144004017,1843370),rt381,rt381,(150832538,1754632),(150832538,1754632),(150832467,1754633),(145383287,1822587)],
quote90 11937 134460371595 1030344858 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,rt2,rt3,rt3,rt0,rt1,rt0,rt0,rt3,rt1,rt4,rt1,rt1,rt3,rt2,(145223182,1825000),(100647292,2699149),rt3,rt3,(156516019,1689688),(147012366,1798284)] [rt715,rt715,rt715,rt715,rt715,rt715,(104485660,2590637),(104485660,2590637),rt3,rt1,(169716934,1538844),rt382,rt382,rt382,(169716934,1538844),rt382,rt382,rt382,(169716934,1538844),rt382,rt382,(156516089,1689687),(156516089,1689687),(156516019,1689688),(147012366,1798284)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt4,rt6,rt8,rt2,rt2,rt1,rt6,rt1,rt0,rt2,rt2,rt1,rt0,rt6,rt2,rt2,rt0,rt1017,rt885,rt0,rt486,rt108,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt1,rt1,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt55,rt180,rt55,rt55,rt109,rt109,rt108,rt26],
quote90 11937 115396125848 5342494918 148862193 1777147 0 0 0 0 0 0 [rt0,rt2,rt1,rt3,rt0,rt2,rt1,rt0,rt3,rt3,rt0,rt1,rt2,rt10,rt3,rt3,rt0,rt0,rt0,(117956157,2282185),(81926338,3345364),rt3,rt3,(149111235,1774301),(145012312,1828177)] [rt716,rt716,rt716,rt716,rt716,rt716,(72917371,3776045),(72917371,3776045),(230085021,1107839),(230085021,1107839),(138148644,1931601),rt510,rt510,rt510,(138148644,1931601),rt510,rt510,rt510,(138148644,1931601),rt510,(102113007,2656634),(149111306,1774300),(149111306,1774300),(149111235,1774301),(145012312,1828177)],
quote90 11937 118841552720 2521221321 170684845 1528500 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt0,rt2,rt0,rt3,rt0,rt2,rt2,rt0,rt2,rt0,rt2,rt0,rt0,rt1,rt1,(124015152,2165779),(88632699,3081923),rt3,rt1,(150756649,1755499),(145728786,1817381)] [rt717,rt717,rt717,rt717,rt717,rt717,(84226001,3251515),(84226001,3251515),(248919418,1001413),rt1,(149457274,1770347),rt511,rt511,rt511,(149457274,1770347),rt511,rt511,rt511,(149457274,1770347),rt511,(110471817,2447818),(150756720,1755498),(150756720,1755498),(150756649,1755499),(145728786,1817381)],
quote90 11937 114268319574 1579881928 139926274 1904815 0 0 0 0 0 0 [rt1,(266311377,936524),rt1,(250171290,994339),(226182266,1129892),(166780833,1572394),rt0,rt0,rt2,rt1,rt2,rt1,rt3,rt2,rt1,rt1,rt0,rt0,rt1,(115475125,2329851),(81372252,3367976),rt3,rt3,(148437473,1782000),(144953116,1829069)] [rt718,rt718,rt718,rt718,rt718,rt718,(71983040,3827081),(71983040,3827081),(228528904,1116632),(228528904,1116632),(137214313,1945680),rt512,rt512,rt512,(137214313,1945680),rt512,rt512,rt512,(137214313,1945680),rt512,(101422393,2676666),(148437544,1781999),(148437544,1781999),(148437473,1782000),(144953116,1829069)],
quote90 11937 114013325440 2723846283 142052965 1872770 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt2,(169315678,1543429),rt1,rt3,rt0,rt1,rt1,rt1,rt1,rt2,rt0,rt0,rt1,rt1,rt3,(116065594,2318507),(81874250,3347490),rt10,rt0,rt295,rt973] [rt41,rt41,rt41,rt41,rt41,rt41,rt974,rt974,(229938734,1108665),(229938734,1108665),(138060809,1932925),rt513,rt513,rt513,(138060809,1932925),rt513,rt513,rt513,(138060809,1932925),rt513,(102048084,2658517),rt296,rt296,rt295,rt973]]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226862232630512,38697857943567840,34053853903371356,46282524928507280,28886525945033752,42607212083608000,40814208613672192,48292570066445040⟩,⟨20226861874892904,35299677671716656,29629216210996680,41238179820762160,26025743825162932,38502771516834144,34563234240666508,43576409745279440⟩,⟨18125612180182380,25820949288289204,26310737943153312,33639349982429956,23876997413285052,31655578223517112,29733723834425020,36093727165927264⟩,⟨10911557869688320,25024411618544036,26310735167054288,32880771574195276,21404085056377840,30850424100394068,29733721058325996,35435408255514848⟩,⟨8352295318311034,23225307352132772,24910807014613428,31243611702006860,19410213460459452,28993770770391816,28531607394520360,33943246074314352⟩,⟨6990626953771856,23225306547285736,21599103870505916,29639950027185008,18153631048550096,28338262758924432,26126847810548048,32576827460785328⟩,⟨5989034463234703,20204051504889008,21599100860085928,28143556364288868,17052367463782074,25963001028224116,25778556804740204,31127804564538088⟩,⟨5989034302198211,20204051343852516,19647842399443032,27151118095827392,16130422886033300,25483088406909700,24267787928030532,30204613472659432⟩,⟨920139180014223,18408179120628948,17041265083885684,23261973488809316,12132057391042816,24142420300597092,22001048263850432,28767344645411024⟩,⟨920136767888399,16437693334912734,17041262671759860,22561046185987872,12132054978916992,22773094032845888,22001045851724608,28004942640996684⟩,⟨920135919292515,16437692486316850,17041261823163976,22561045337391988,12132054130321108,22773093184250000,22001045003128724,28004941792400800⟩,⟨332694525587513,14516468337426658,17041258963524416,21877640709324196,12058496766306800,21455628346504960,22001042143489164,27261599330279932⟩,⟨332690393531293,14516464205370438,14256494091812046,20650774515285056,11189914690493596,20941612361924420,19893024669056336,25875921600756812⟩,⟨332690228888545,8709339255445720,8686972447856996,14303431425927910,6847024807065926,13653177288217544,13321857286935892,18222653939245996⟩,⟨707597722,4704951719421072,4455282438808864,9160233450632212,5109868796080815,9862022327017892,9565150527291956,14317304058229032⟩]
private theorem credit : claim92 p_11_9_1_0_0 mn introIndices startCap (flat92 49488616064938512) qs92 = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg 49488616064938512 ≤ 98906207441063221 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 vx1 98906207441063221 := approve _ lg mn tickets _ success 49488616064938512 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_9_1_0_0 98906207441063221 ≤ 102503781796880922 := by decide +kernel
end p_11_9_1_0_0_v
namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx26,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,29513403464,465960022],
vx0,
vx27,
![0,45382573981,0,528900558],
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
![0,83275991613,8610221853,1471550407],
![28889028231030,870935092849,165225685828,0],
vx0,
![35708641871463,208815666777,0,0],
![0,134988167268,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153155624,114030164183,17927271849,480101449]
  | some i => match i.val with
    | 1 => vx28
    | 3 => ![767455443631,58268899848,12751569895,278809628]
    | 4 => ![595596400802,54817640343,11113764530,364869780]
    | 5 => ![1614577599669,113673920819,15386827560,562667710]
    | 7 => ![1614577599669,113673920819,15573435030,562667710]
    | 9 => ![1671672557033,120658672043,19663631390,543235628]
    | 10 => vx29
    | 12 => ![1691322490941,121161874489,19965862420,536745570]
    | 13 => ![1614577599669,113673920819,16578822330,562667710]
    | 15 => ![1832263337757,121641656450,20254038003,493614746]
    | 16 => ![2505318738624,128424952787,23875525280,390470769]
    | 17 => ![1614577599669,113673920819,15954822195,562667710]
    | 18 => ![1739618968624,117294141069,17642785810,520794278]
    | 23 => ![1841654745261,117141092573,17550856350,491018794]
    | 24 => ![1683267542418,115008858605,16041437624,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(197021484,1310234),(158888282,1662580),(193158307,1342250),rt4,(134946213,1979856),(99505764,2732261),rt4,rt350,rt0,rt2,(202909654,1261435),rt1,rt3,rt0,rt0,rt0,rt0,rt3,rt0,(92622260,2943656),rt906,rt3,rt605,rt137,rt95] [rt153,rt153,rt153,rt153,rt153,rt153,rt86,rt86,rt685,rt685,rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt138,rt138,rt137,rt95],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt1,rt0,(211101148,1215109),(190858577,1361309),(140734073,1892643),rt3,rt351,rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt1,rt2,rt1,rt0,(102226031,2653355),(56954824,4871694),rt1,(236948638,1069055),rt686,rt687] [rt154,rt154,rt154,rt154,rt154,rt154,rt87,rt87,rt688,rt688,rt319,rt119,rt119,rt119,rt319,rt119,rt119,rt119,rt319,rt119,(93398221,2916764),rt689,rt689,rt686,rt687],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt1,(198304363,1299602),rt2,rt0,(168422885,1553631),(124190582,2162409),rt0,rt0,rt0,rt6,rt0,rt1,rt3,rt0,rt0,rt2,rt0,rt10,rt2,(98372371,2765136),(53678570,5176999),rt10,rt1,rt690,rt691] [rt155,rt155,rt155,rt155,rt155,rt155,rt692,rt692,rt693,rt693,rt320,rt120,rt120,rt120,rt320,rt120,rt120,rt120,rt320,rt120,(88025607,3102963),rt694,rt694,rt690,rt691],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt4,rt6,rt6,rt4,rt322,rt0,rt6,rt4,rt0,rt8,rt1,rt12,rt0,rt4,rt2,rt6,rt4,rt12,rt695,rt178,rt3,rt1,rt241,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt2,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt242,rt242,rt241,rt76],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt2,rt2,(246524310,1014947),rt0,rt0,(232406343,1094722),rt3,rt2,rt3,rt2,rt1,rt4,rt2,rt2,(106086631,2552440),rt178,rt10,(238737902,1058945),rt696,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt697,rt697,rt696,rt76],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt0,rt2,rt4,rt0,rt2,(198622472,1296965),rt4,rt0,rt1,rt3,rt3,rt3,rt2,rt10,rt1,rt1,rt3,rt1,rt10,(115710622,2325326),(60952126,4542451),rt3,rt1,rt991,rt992] [rt243,rt243,rt243,rt243,rt243,rt243,rt993,rt993,(171180252,1524395),rt0,rt698,rt170,rt170,rt170,rt698,rt170,rt170,rt170,rt698,rt170,rt170,rt994,rt994,rt991,rt992],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt4,rt2,rt2,rt0,rt0,rt4,rt0,rt0,rt0,rt2,rt0,rt4,rt2,rt1,rt0,rt2,rt0,rt2,rt4,rt695,rt178,rt0,rt990,rt241,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt2,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt242,rt242,rt241,rt76],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt3,rt1,rt0,rt0,rt2,rt0,rt2,rt4,rt0,rt0,rt3,rt2,(116421754,2311664),(61326724,4512817),rt3,(243527899,1031878),rt699,rt700] [rt156,rt156,rt156,rt156,rt156,rt156,rt701,rt701,rt0,rt0,rt321,rt102,rt102,rt102,rt321,rt102,rt102,rt102,rt321,rt102,rt102,rt702,rt702,rt699,rt700],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt8,rt4,rt4,rt115,rt4,rt6,rt21,rt1,rt1,rt8,rt2,rt6,rt2,rt8,rt2,rt1,rt1,(108452248,2496001),rt178,rt0,rt0,rt703,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt4,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt704,rt704,rt703,rt76],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt4,rt12,rt4,rt4,rt0,rt0,rt2,rt6,rt0,rt2,rt6,rt1,rt4,rt4,rt8,rt4,rt6,rt12,rt2,(117099815,2298637),(64013564,4319794),rt3,(243842159,1030103),rt995,rt996] [rt30,rt30,rt30,rt30,rt30,rt30,rt997,rt997,rt2,rt2,rt705,rt202,rt202,rt202,rt705,rt202,rt202,rt202,rt705,rt202,(104973600,2578995),rt998,rt998,rt995,rt996],
quote90 11937 128424140426 1390377894 202334887 1266199 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt2,rt2,rt2,rt10,rt2,rt1,rt2,rt0,rt3,rt4,rt0,rt1,rt0,rt2,rt1,(125620962,2134928),(76844417,3576447),rt10,rt1,rt999,rt1000] [rt244,rt244,rt244,rt244,rt244,rt244,rt1001,rt1001,(215812763,1188486),(215812763,1188486),rt706,rt203,rt203,rt203,rt706,rt203,rt203,rt203,rt706,rt203,(126014467,2127368),rt1002,rt1002,rt999,rt1000],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt12,rt2,rt2,rt4,rt50,rt0,rt2,rt12,rt0,rt1,rt0,rt0,rt4,rt1,rt12,rt0,rt0,rt2,(106984013,2531031),rt178,rt2,(239153810,1056595),rt707,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt2,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt708,rt708,rt707,rt76],
quote90 11937 117293341802 5279507665 149515057 1769686 0 0 0 0 0 0 [rt0,rt0,rt1,rt3,rt0,(178209888,1466136),rt3,rt0,rt1,rt3,rt0,rt2,rt0,rt10,rt3,rt3,rt2,rt0,rt1,(110955691,2436274),(62247425,4444208),rt3,(240994555,1046193),rt1003,rt1004] [rt245,rt245,rt245,rt245,rt245,rt245,rt1005,rt1005,rt1006,rt1006,rt709,rt204,rt204,rt204,rt709,rt204,rt204,rt204,rt709,rt204,(102077371,2657667),rt1007,rt1007,rt1003,rt1004],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt3,rt4,rt1,rt2,rt2,rt4,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt0,(110739388,2441434),(64192598,4307182),rt1,(240894305,1046760),rt1008,rt1009] [rt246,rt246,rt246,rt246,rt246,rt246,rt1010,rt1010,rt0,(180280916,1448972),rt710,rt205,rt205,rt205,rt710,rt205,rt205,rt205,rt710,rt205,(105267192,2571991),rt1011,rt1011,rt1008,rt1009],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt3,rt1,rt1,rt235,rt0,rt4,rt1,rt1,rt0,rt1,rt2,rt3,rt2,rt4,rt0,rt1,rt2,rt4,rt1,(107187815,2526168),(61173168,4524964),rt3,(239248265,1056061),rt1012,rt1013] [rt17,rt17,rt17,rt17,rt17,rt17,rt1014,rt1014,rt1015,rt1015,rt711,rt206,rt206,rt206,rt711,rt206,rt206,rt206,rt711,rt206,(100315735,2708766),rt1016,rt1016,rt1012,rt1013],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt2,rt3,rt1,rt2,rt1,rt970,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt4,(111625072,2420304),(64945577,4254139),rt3,(241304791,1044440),(141390572,1882751),(138501945,1926277)] [rt45,rt45,rt45,rt45,rt45,rt45,(73631862,3737018),(73631862,3737018),(182395610,1431447),(182395610,1431447),(109514761,2470652),rt514,rt514,rt514,(109514761,2470652),rt514,rt514,rt514,(109514761,2470652),rt514,(106501975,2542531),(141390643,1882750),(141390643,1882750),(141390572,1882751),(138501945,1926277)]]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22086789300060644,40557785010997984,35913780970801496,48142451995937424,30746453012463892,44467139151038144,42674135681102336,50152497133875184⟩,⟨22086788988693060,37159604785516816,31489143324796840,43098106934562320,27885670938963088,40362698630634304,36423161354466672,45436336859079600⟩,⟨12962420058713360,28504013056585004,28170664934128816,35499276973405416,25875391473179256,33515505214492628,31593650825400528,37953654156902768⟩,⟨12962417555441008,26895319348269796,28170662430856464,34740698837997416,23264012320180024,32724683920452748,31593648322128176,37295335519317032⟩,⟨10348476752733426,25094084824087448,26788091886526452,33106618229783932,21277919234022452,30868387296735248,30391534773528800,35804508830353236⟩,⟨8896520272269925,25094084668184076,23500168703864468,31504111392741256,20035936977972592,30212216405303708,27992829372694636,34440787438750672⟩,⟨8061381690867015,22079737076822928,23500166056137564,30014585778250284,18925785570075896,27838523017797908,27647237442750028,32992655954616600⟩,⟨8061381531685567,22079736917641480,21570317851297300,29022729531390420,18020418420960376,27358624030201880,26141494303802060,32071250874420944⟩,⟨2786794489899903,20694663773192764,19640466628959976,27845957790161348,13998712700928496,26018292507751952,23883639652488444,30636483973626544⟩,⟨2786794315939755,18676875510974264,19640466454999828,26921395231840484,13998712526968348,24663973482318736,23883639478528296,29875599932495904⟩,⟨2786794075367935,18676875270402444,19640466214428008,26921394991268664,13998712286396528,24663973241746916,23883639237956476,29875599691924084⟩,⟨2203352492528588,16709529092128784,19640463422206240,26019943874295192,13929154733247876,23343509569338908,23883636445734708,29133735129211084⟩,⟨2203349271609912,16709525871210108,16734275046341290,24468204856348784,13060573568572214,22852100387145408,21817865688063760,27894583984711368⟩,⟨2203349119503502,10770402691006516,9586346776861402,17089227228228800,8717683697680883,15614111368515632,15357731046633370,20504465751977336⟩,⟨16760864310,4922497219709806,5373628041058577,10296108499904072,6137878449948140,11110842106092324,11511489730142408,16484453386286590⟩]
private theorem credit : claim92 p_11_9_8_0_0 mn introIndices startCap (flat92 51348544694058624) qs92 = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg 51348544694058624 ≤ 96419333298764607 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 vx1 96419333298764607 := approve _ lg mn tickets _ success 51348544694058624 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_9_8_0_0 96419333298764607 ≤ 100198734609637676 := by decide +kernel
end p_11_9_8_0_0_v
namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx26,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,22993405329,921801557],
vx0,
vx27,
![0,0,6519998136,0],
vx0,
![0,45382573981,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,6299704532,0],
![29757785563629,869425109660,167536203149,1497508643],
![34839884538864,0,0,1672],
![0,345313817233,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905118669,114344581782,16762258904,544755276]
  | some i => match i.val with
    | 1 => vx28
    | 3 => ![767455443631,58268899848,12751569894,278809628]
    | 4 => ![595596400802,54817640343,11113764529,364869916]
    | 5 => ![1614577599669,113673920819,15386827584,565480571]
    | 7 => ![1614577599669,113673920819,15573435029,562668266]
    | 9 => ![1671654748624,120658234025,19663354773,543241502]
    | 10 => ![1614577599669,113673920819,15386827559,565480571]
    | 12 => ![1691322490941,121161874489,19965862419,536745570]
    | 13 => ![1614577599669,113674034491,16578822329,562668002]
    | 15 => ![1926722430637,127096220839,23211043548,467503570]
    | 16 => ![2638624408488,147510902445,32597562934,335456228]
    | 17 => ![1614577599669,113673920819,15954822194,562668002]
    | 18 => ![1748162134681,117032045131,17485354839,533859746]
    | 23 => ![2110415038881,121405386631,20112122829,494277766]
    | 24 => ![1734669197624,115644455022,16531290149,548235836]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(197021484,1310234),rt2,rt0,rt4,(134946213,1979856),(99505764,2732261),rt2,rt350,rt1,rt1,(202909654,1261435),rt0,rt3,rt0,rt0,rt0,rt3,(325326217,729032),rt1,(92622260,2943656),rt906,rt3,rt1,rt137,rt95] [rt153,rt153,rt153,rt153,rt153,rt153,rt86,rt86,rt685,rt685,rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt67,rt222,rt67,rt67,rt138,rt138,rt137,rt95],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt1,rt2,(211101148,1215109),(190858577,1361309),(140734073,1892643),rt1,rt351,rt2,rt0,rt2,rt2,rt2,rt2,rt1,rt3,rt1,rt0,rt2,(102226031,2653355),(56954824,4871694),rt1,(236948638,1069055),rt686,rt687] [rt154,rt154,rt154,rt154,rt154,rt154,rt87,rt87,rt688,rt688,rt319,rt119,rt119,rt119,rt319,rt119,rt119,rt119,rt319,rt119,(93398221,2916764),rt689,rt689,rt686,rt687],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [(245897425,1018489),(198304363,1299602),rt0,rt0,rt4,(124190582,2162409),rt4,rt0,rt1,rt0,(215506546,1190216),rt0,rt1,rt0,rt1,rt2,rt0,rt10,rt1,(98372371,2765136),(53287300,5215322),rt3,(235162591,1079147),rt690,rt691] [rt155,rt155,rt155,rt155,rt155,rt155,rt692,rt692,rt693,rt693,rt320,rt120,rt120,rt120,rt320,rt120,rt120,rt120,rt320,rt120,(88025607,3102963),rt694,rt694,rt690,rt691],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt4,rt2,rt4,rt6,rt322,rt0,rt8,rt2,rt4,rt6,rt1,rt2,rt0,rt4,rt12,rt4,rt6,rt4,rt695,rt178,rt3,rt990,rt241,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt4,rt2,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt242,rt242,rt241,rt76],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,(213334673,1202489),rt107,rt0,rt1,rt0,rt2,(232406343,1094722),rt1,rt1,rt1,rt2,rt2,rt0,rt0,rt1,(106086631,2552440),rt178,rt3,rt1,rt696,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt697,rt697,rt696,rt76],
quote90 11937 120657428859 4758387073 166638528 1574020 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt0,(198619682,1296989),rt0,rt0,rt0,rt1,(253488406,981609),rt1,rt1,rt3,rt10,rt1,rt3,rt0,rt3,(115709973,2325339),(60951784,4542478),rt3,(243198011,1033742),(142499890,1866035),(138075268,1932707)] [rt719,rt719,rt719,rt719,rt719,rt719,(66897311,4127564),(66897311,4127564),(171179291,1524403),(171179291,1524403),(102780210,2637280),rt383,rt383,rt383,(102780210,2637280),rt383,rt383,rt383,(102780210,2637280),rt383,rt383,(142499961,1866034),(142499961,1866034),(142499890,1866035),(138075268,1932707)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt0,rt0,rt0,rt4,rt1,rt0,rt0,rt8,rt1,rt6,rt2,rt0,rt2,rt4,rt0,rt1,rt0,rt695,rt178,rt2,rt1,rt241,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt242,rt242,rt241,rt76],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,(201675311,1271665),rt0,rt0,rt0,rt4,rt1,rt4,rt3,rt0,rt0,rt2,rt4,rt1,rt0,(116421754,2311664),(61326724,4512817),rt3,(243527899,1031878),rt699,rt700] [rt156,rt156,rt156,rt156,rt156,rt156,rt701,rt701,rt0,rt2,rt321,rt102,rt102,rt102,rt321,rt102,rt102,rt102,rt321,rt102,rt102,rt702,rt702,rt699,rt700],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt6,rt4,rt6,rt4,rt2,rt2,rt8,rt2,rt0,rt6,rt2,rt2,rt1,rt2,rt4,rt1,rt0,(108452248,2496001),rt178,rt2,rt2,rt703,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt704,rt704,rt703,rt76],
quote90 11937 127095412750 4250934957 196703688 1312868 0 0 0 0 0 0 [rt4,rt6,rt6,rt8,rt0,rt0,rt2,rt6,rt1,rt1,rt21,rt2,rt12,rt0,rt12,rt1,rt4,rt4,rt6,(124057476,2164966),(65814294,4195016),rt10,rt1,(144766784,1831877),(138594754,1924879)] [rt720,rt720,rt720,rt720,rt720,rt720,(75096740,3659401),(75096740,3659401),(184835347,1411227),(184835347,1411227),(110979639,2435702),rt515,rt515,rt515,(110979639,2435702),rt515,rt515,rt515,(110979639,2435702),rt515,(107926554,2508543),(144766855,1831876),(144766855,1831876),(144766784,1831877),(138594754,1924879)],
quote90 11375 147510093762 252621178 250671290 991514 0 0 0 0 0 0 [rt3,rt2,rt2,rt2,rt1,rt2,rt1,rt1,rt0,rt0,rt4,rt0,rt10,rt0,rt2,rt1,rt2,rt1,rt1,(146143402,1811134),(79385704,3455824),rt3,rt3,(150764560,1755409),(140044656,1903031)] [rt721,rt721,rt721,rt721,rt721,rt721,(97981589,2776472),(97981589,2776472),(222949808,1148157),(222949808,1148157),(133864488,1996156),rt516,rt516,rt516,(133864488,1996156),rt516,rt516,rt516,(133864488,1996156),rt516,(130181834,2051647),(150764631,1755408),(150764631,1755408),(150764560,1755409),(140044656,1903031)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt4,rt0,rt6,rt8,rt2,rt0,rt1,rt6,rt0,rt4,rt1,rt4,rt0,rt0,rt6,rt1,rt2,rt2,(106984013,2531031),rt178,rt0,(239153810,1056595),rt707,rt76] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt125,rt125,rt38,rt14,rt14,rt14,rt38,rt14,rt14,rt14,rt38,rt14,rt179,rt708,rt708,rt707,rt76],
quote90 11937 117031232235 5288209659 148180898 1784932 0 0 0 0 0 0 [rt0,rt0,rt1,rt3,rt0,rt2,rt3,rt0,rt1,rt3,rt1,rt0,rt1,rt1,rt3,rt10,rt0,rt1,rt1,(110585266,2445111),(62410292,4432735),rt10,(240822875,1047163),(141108197,1887006),(138231087,1930359)] [rt722,rt722,rt722,rt722,rt722,rt722,(69356728,3974385),(69356728,3974385),(175275422,1490456),(175275422,1490456),(105239627,2572648),rt517,rt517,rt517,(105239627,2572648),rt517,rt517,rt517,(105239627,2572648),rt517,(102344452,2649920),(141108268,1887005),(141108268,1887005),(141108197,1887006),(138231087,1930359)],
quote90 11937 121404591603 2379954536 170441645 1530563 0 0 0 0 0 0 [rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt2,(116765897,2305052),(69316135,3976914),rt1,rt1,(142786643,1861714),(138968873,1919242)] [rt723,rt723,rt723,rt723,rt723,rt723,(81001736,3383097),(81001736,3383097),(194670052,1329721),(194670052,1329721),(116884635,2302771),rt518,rt518,rt518,(116884635,2302771),rt518,rt518,rt518,(116884635,2302771),rt518,(113669102,2371537),(142786714,1861713),(142786714,1861713),(142786643,1861714),(138968873,1919242)],
quote90 11937 115643669140 1490276275 140095607 1902264 0 0 0 0 0 0 [rt3,rt0,rt1,(250474038,992628),(226455984,1128345),(166982666,1570088),rt1,rt2,rt3,rt2,rt4,rt0,rt1,rt2,rt4,rt1,rt1,rt2,rt1,(108340409,2498669),(62153065,4450855),rt3,rt0,(140498571,1896192),(138203607,1930773)] [rt724,rt724,rt724,rt724,rt724,rt724,(68922978,4001400),(68922978,4001400),(174553016,1496443),(174553016,1496443),(104805877,2582997),rt519,rt519,rt519,(104805877,2582997),rt519,rt519,rt519,(104805877,2582997),rt519,(101922634,2662156),(140498642,1896191),(140498642,1896191),(140498571,1896192),(138203607,1930773)],
quote90 11937 114343783999 2705455634 142052965 1872770 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt2,(169315678,1543429),rt0,rt1,rt0,rt2,(238534301,1060095),rt2,rt1,rt0,rt2,rt4,rt4,rt3,rt0,(108883863,2485704),(62615092,4418308),rt3,(240034329,1051619),(140646155,1893968),(138252967,1930029)] [rt41,rt41,rt41,rt41,rt41,rt41,(69702073,3952877),(69702073,3952877),(175850590,1485689),(175850590,1485689),(105584972,2564409),rt520,rt520,rt520,(105584972,2564409),rt520,rt520,rt520,(105584972,2564409),rt520,(102680296,2640179),(140646225,1893967),(140646225,1893967),(140646155,1893968),(138252967,1930029)]]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216238737708668,38687234448645992,34043230408449508,46271901433585432,28875902450111904,42596588588686160,40803585118750352,48281946571523200⟩,⟨20216238426676400,35289054223500152,29618592762780172,41227556372545664,26015120376946424,38492148068617632,34552610792449996,43565786297062928⟩,⟨11086952245458502,26634029869810380,26300114372201072,33628726411477668,24004840911251512,31644954652564868,29723100263472776,36083103594975016⟩,⟨11086947966643250,25024766679000812,26300110093385820,32870146500526768,21393459982709372,30854131582982096,29723095984657524,35424783181846372⟩,⟨8477923401894136,23223531473248156,24917091512839256,31236007990611912,19407365883183160,28997770091644928,28520981422689516,33933949674582044⟩,⟨7025718934452767,23223530861755896,21629257279157972,29633512075646900,18165383171544420,28341606000789404,26122234927825756,32570213024814244⟩,⟨6185332491339336,20209135247501440,21629252673796200,28143926420714320,17055189167572146,25967921188476424,25776616657181848,31122069758528400⟩,⟨6185332332193208,20209135088355312,19698762491842964,27152077364916580,16149367618739946,25488022200915716,24270798431001884,30200657389525008⟩,⟨916190085768780,18476076301129520,16768425192980354,23594902849318372,12128108296797370,24147669864510280,22012776590152320,28765860272934332⟩,⟨916187701050916,16497495187920306,16768422808262490,22825719883604676,12128105912079506,22793350683430404,22012774205434456,28004947050719904⟩,⟨916186977695296,16497494464564686,16768422084906870,22825719160249056,12128105188723886,22793349960074784,22012773482078836,28004946327364284⟩,⟨332698618945701,14568376903040762,16768418783662014,22075764792533264,12058500859664986,21472887782376960,22012770180833980,27263054959560280⟩,⟨332692432731425,14568370716826486,14029125903328352,20824527291403572,11189916729693728,20961436345841480,19885230722244880,25892576938698520⟩,⟨332692264653403,8739995019390704,8550552347011559,14321409158159220,6847026842830784,13672464678273712,13264483913092460,18235047374381976⟩,⟨2688234992,4699750277937257,4462365485443408,9162113075145672,5109870776718085,9856820885534080,9572233573926500,14319183682742494⟩]
private theorem credit : claim92 p_11_9_9_0_0 mn introIndices startCap (flat92 49477994131706648) qs92 = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg 49477994131706648 ≤ 94503846985899929 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 vx1 94503846985899929 := approve _ lg mn tickets _ success 49477994131706648 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_11_9_9_0_0 94503846985899929 ≤ 98101421341717630 := by decide +kernel
end p_11_9_9_0_0_v
namespace p_15_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324814427259,31120599831,3131697744,194125389],
vx0,
![2245164210167,21544791375,21360014296,0],
![0,145048675026,839303013,0],
vx0,
![0,0,0,866302414],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,190021972198,0],
![29421750031764,919260553319,0,1246699100],
![16858968663692,0,0,1268],
![0,321984295531,0,0],
![20542468543445,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076836118,114304833348,18469751726,464365620]
  | some i => match i.val with
    | 1 => ![339162335895,51041107850,8669967153,546763034]
    | 3 => ![763680101007,58411093628,12815879078,268669756]
    | 4 => ![603370894802,54961492473,11187855209,351848656]
    | 5 => ![1614577591110,113686544529,15386828014,568760112]
    | 7 => ![1614577596639,113673906740,15573434385,562667710]
    | 9 => ![1678471107904,113561164468,18842183235,540990158]
    | 10 => ![1614577591110,113686544529,15386828014,568760112]
    | 12 => ![1730318991673,113518621684,16666463410,523865846]
    | 13 => ![1614577596639,113673906740,16578821642,562667965]
    | 15 => ![1832262892442,113793748774,20280977910,508395033]
    | 16 => ![2504621685526,121967478997,23911062949,402189438]
    | 17 => ![1614577596639,113673906740,15954821735,562667710]
    | 18 => ![1755286832673,113498128876,16910302509,515619462]
    | 23 => ![1840992846673,113835921608,17568336289,491201778]
    | 24 => ![1683267567182,113557225340,16041437984,542045496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1018,rt725,(183619641,1421302),rt1019,rt521,rt522,(156203735,1693256),(77137618,3562530),rt2,rt1,rt2,rt3,rt2,rt1,rt1,rt2,rt2,rt0,rt0,rt1020,rt1021,rt10,rt1,rt89,rt85] [rt19,rt19,rt19,rt19,rt19,rt19,(55293268,5018850),(55293268,5018850),(190203921,1366735),(190203921,1366735),rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt97,rt97,rt89,rt85],
quote90 11937 58410308293 8100120899 250671290 991514 194179929 1333783 157785143 1675186 113414803 2377604 [rt1,rt1,rt0,(204704743,1251253),(185075526,1409237),(136469803,1956898),rt1,(102729666,2638747),rt1,rt2,rt0,rt1,rt1,rt1,rt4,rt3,rt1,rt2,rt2,(91391793,2986301),(75818716,3625132),rt3,rt1,(146238445,1809701),(144196198,1840475)] [rt726,rt726,rt726,rt726,rt726,rt726,(73246316,3758077),(73246316,3758077),rt1,rt2,(168195323,1556231),rt384,rt384,rt384,(168195323,1556231),rt384,rt384,rt384,(168195323,1556231),rt384,rt384,(146238516,1809700),(146238516,1809700),(146238445,1809701),(144196198,1840475)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt233,rt0,rt2,(180037718,1450988),rt2,rt199,rt4,(92680137,2941651),rt1,rt4,(191822169,1353323),rt1,rt0,rt3,rt1,rt1,rt4,rt0,rt0,(87561149,3119060),(72762645,3784497),rt3,(247803043,1007721),(145198174,1825377),(143869703,1845394)] [rt13,rt13,rt13,rt13,rt13,rt13,(66434366,4156397),(66434366,4156397),rt0,rt0,(161415772,1633699),rt523,rt523,rt523,(161415772,1633699),rt523,rt523,rt523,(161415772,1633699),rt523,(75763971,3627731),(145198245,1825375),(145198245,1825375),(145198174,1825377),(143869703,1845394)],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt6,rt2,rt6,rt6,rt322,rt2,(114311831,2356202),rt4,rt0,rt4,rt1,rt4,rt0,rt12,rt6,rt6,rt6,rt12,(95806641,2839559),rt886,rt1,rt1,rt1022,rt299] [rt5,rt5,rt5,rt5,rt5,rt5,rt1023,rt1023,rt0,rt0,rt2,rt207,rt207,rt207,rt0,rt207,rt207,rt207,rt0,rt207,rt90,rt1024,rt1024,rt1022,rt299],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt4,rt1,rt1,rt107,rt6,(115463726,2330070),rt2,rt2,rt2,rt10,rt0,rt1,rt0,rt0,rt4,rt1,rt0,(96245717,2826823),rt886,rt1,rt1,(147556603,1792065),rt299] [rt5,rt5,rt5,rt5,rt5,rt5,rt727,rt727,rt0,rt1,rt524,rt90,rt90,rt90,rt524,rt90,rt90,rt90,rt524,rt90,rt90,(147556674,1792064),(147556674,1792064),(147556603,1792065),rt299],
quote90 11937 113560369418 5017194784 159679445 1653540 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt0,(190325017,1365731),rt0,(135641186,1969384),rt2,rt3,rt1,rt1,rt0,rt10,rt1,rt0,rt3,rt0,rt3,rt8,(80990729,3383546),rt3,(255392673,974914),(149645260,1768199),(144748750,1832149)] [rt728,rt728,rt728,rt728,rt728,rt728,(84719847,3231361),(84719847,3231361),(227457421,1122686),(227457421,1122686),(179668854,1454045),rt385,rt385,rt385,(179668854,1454045),rt385,rt385,rt385,(179668854,1454045),rt385,rt385,(149645331,1768198),(149645331,1768198),(149645260,1768199),(144748750,1832149)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt2,rt2,rt2,rt2,rt0,(114311831,2356202),rt4,rt4,rt2,rt8,rt2,rt1,rt0,rt0,rt1,rt0,rt0,(95806641,2839559),rt886,rt0,rt3,rt1022,rt299] [rt5,rt5,rt5,rt5,rt5,rt5,rt1023,rt1023,rt1,rt1,rt2,rt207,rt207,rt207,rt524,rt207,rt207,rt207,rt524,rt207,rt90,rt1024,rt1024,rt1022,rt299],
quote90 11937 113517828624 4837108916 141241144 1885002 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,(168348053,1554486),rt0,(122210819,2200444),rt0,rt2,(216481810,1184705),rt4,rt3,rt1,rt0,rt1,rt0,rt10,rt1,(98817550,2752223),(81979136,3343210),rt3,(253020023,983256),(148255024,1784085),(144854347,1830557)] [rt729,rt729,rt729,rt729,rt729,rt729,(86912517,3141878),(86912517,3141878),(230233301,1107001),(230233301,1107001),(181861524,1435873),rt386,rt386,rt386,(181861524,1435873),rt386,rt386,rt386,(181861524,1435873),rt386,rt386,(148255095,1784084),(148255095,1784084),(148255024,1784085),(144854347,1830557)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt6,rt4,rt12,rt2,rt6,(121669821,2210838),rt8,rt0,rt8,rt4,rt1,rt12,rt0,rt4,rt6,rt1,rt2,(98611334,2758205),rt886,rt0,rt2,(144643719,1833731),rt299] [rt5,rt5,rt5,rt5,rt5,rt5,rt727,rt727,rt6,rt2,rt4,rt90,rt90,rt90,rt4,rt90,rt90,rt90,rt4,rt90,rt90,(148199094,1784724),(148199094,1784724),(144643719,1833731),rt299],
quote90 11937 113792956309 4763563880 171872622 1518657 0 0 0 0 0 0 [rt6,rt8,rt4,rt4,rt0,rt0,rt1,(144522636,1835556),rt1,rt2,rt2,rt0,rt12,rt2,rt8,rt0,rt6,rt4,rt21,(107322290,2522960),(83922553,3263899),rt3,rt3,(150564618,1757693),(145061972,1827429)] [rt730,rt730,rt730,rt730,rt730,rt730,(91223770,2992124),(91223770,2992124),rt2,rt0,(186172777,1400143),rt387,rt387,rt387,rt0,rt387,rt387,rt387,rt0,rt387,rt387,rt2,rt2,(150564618,1757693),(145061972,1827429)],
quote90 11937 121966485126 1775546913 202636056 1263703 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt1,rt1,(166930569,1570683),rt0,rt1,rt3,rt0,rt0,rt1,rt1,rt1,rt1,rt1,rt2,(115863666,2322386),(96740130,2812482),rt3,rt1,(152884161,1731188),(146431338,1806795)] [rt731,rt731,rt731,rt731,rt731,rt731,(119658127,2249486),(119658127,2249486),rt1,rt0,(214607134,1195298),rt525,rt525,rt525,(214607134,1195298),rt525,rt525,rt525,(214607134,1195298),rt525,(100730483,2696736),(152884232,1731188),(152884232,1731188),(152884161,1731188),(146431338,1806795)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt12,rt12,rt50,rt2,(117817969,2284840),rt6,rt2,rt4,rt0,rt0,rt0,rt1,rt4,rt1,rt1,rt2,(97143099,2800793),rt886,rt0,(252243969,985984),(147800301,1789281),rt299] [rt5,rt5,rt5,rt5,rt5,rt5,rt727,rt727,rt2,rt0,rt524,rt90,rt90,rt90,rt2,rt90,rt90,rt90,rt524,rt90,rt90,(147800372,1789280),(147800372,1789280),(147800301,1789281),rt299],
quote90 11937 113497342835 5405534197 143307573 1853865 0 0 0 0 0 0 [rt0,rt1,rt2,rt3,rt0,(170811069,1527454),(250524950,992341),(123715995,2171526),rt10,rt0,(217738710,1177603),rt3,rt1,rt10,rt1,rt3,rt0,rt1,rt1,(99391288,2735581),(82455110,3323785),rt1,rt3,(148410832,1782304),(144905198,1829791)] [rt732,rt732,rt732,rt732,rt732,rt732,(87968412,3104945),(87968412,3104945),rt1,(231570044,1099448),(182917418,1427122),rt388,rt388,rt388,(182917418,1427122),rt388,rt388,rt388,(182917418,1427122),rt388,rt388,(148410903,1782303),(148410903,1782303),(148410832,1782304),(144905198,1829791)],
quote90 11937 113835122808 2797160270 148884129 1776896 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt2,rt2,rt2,(127777932,2093488),rt0,rt2,(221130636,1158437),rt1,rt1,rt2,rt2,rt1,rt0,rt1,rt0,(100939602,2690670),(84088977,3257107),rt3,rt3,(148831301,1777500),(145079752,1827161)] [rt733,rt733,rt733,rt733,rt733,rt733,(91592962,2979329),(91592962,2979329),rt0,rt1,(186541969,1397083),rt526,rt526,rt526,(186541969,1397083),rt526,rt526,rt526,rt0,rt526,(87557493,3119186),(148831371,1777499),(148831371,1777499),(148831301,1777500),(145079752,1827161)],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [rt0,rt3,rt3,rt235,rt1,rt293,rt0,(118352636,2274568),rt1,rt1,rt0,rt0,rt2,rt1,rt4,rt1,rt4,rt0,rt2,(97346901,2794882),(81082167,3379815),rt1,rt3,(147855647,1788648),(144758519,1832001)] [rt17,rt17,rt17,rt17,rt17,rt17,(84836776,3226589),(84836776,3226589),rt0,rt2,(179871697,1452364),rt527,rt527,rt527,(179871697,1452364),rt527,rt527,rt527,(179871697,1452364),rt527,(84426657,3243326),(147855718,1788647),(147855718,1788647),(147855647,1788648),(144758519,1832001)],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt0,rt0,rt1,(133342229,2004026),rt2,rt0,(225777111,1132181),rt1,rt2,rt2,rt0,rt0,rt0,rt4,rt4,(103060581,2629148),(85939748,3181577),rt3,rt3,(149407285,1770918),(145277479,1824182)] [rt22,rt22,rt22,rt22,rt22,rt22,(95581529,2846089),(95581529,2846089),rt0,rt2,(190647696,1363057),rt528,rt528,rt528,(190647696,1363057),rt528,rt528,rt528,(190647696,1363057),rt528,(89484604,3052398),(149407356,1770917),(149407356,1770917),(149407285,1770918),(145277479,1824182)]]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23749350948515736,42220346659453072,37576342619256592,49805013644392512,32409014660918984,46129700799493248,44336697329557424,51815058782330288⟩,⟨23749350724499416,38822166521323184,33151705060603196,44760668670368688,29548232674769444,42025260366440656,38085723090273024,47098898594885952⟩,⟨21753168665743116,29343493572272320,29833226841565412,37161838880842016,27518024034104932,35178067121929224,33256212732837124,39616216064339368⟩,⟨14613373918240134,28557826212594660,29833224691510948,36403261098651904,24926148326753568,34385183318924524,33256210582782660,38957897779971512⟩,⟨12011040393052082,26756648464406104,28449600445221896,34769043266629252,22940482874341108,32529129932031216,32054098413847456,37466906924760736⟩,⟨10552024790311604,26756648323166200,25161888293548000,33166564164944688,21698500632954696,31873165987652068,29655297111165540,36102898291789640⟩,⟨9710636426644180,23740987404754736,25161886014658804,31676902475010824,20587812721402712,29499773345729720,29309648000151920,34654844289237052⟩,⟨9710636298712680,23740987276823236,23230479688225476,30684912963297312,19681381235574668,29019874389383636,27803673564530824,33733331349194636⟩,⟨4448875907934068,22355908738564628,21299071256305616,29507932914366324,15660794118962660,27679537473123820,25545453052150300,32298449825113704⟩,⟨4448875736863384,20338214727422900,21299071085234932,28582990584640912,15660793947891976,26325312698767372,25545452881079616,31537548609202076⟩,⟨4448875621121772,20338214611681288,21299070969493320,28582990468899300,15660793832150364,26325312583025760,25545452765338004,31537548493460464⟩,⟨3865302624517219,18370961655842500,21299069507723804,27681170402441424,15591104865236506,25004942133052624,25545451303568488,30795668512971024⟩,⟨3865301928930943,18370960960256224,18393440998269764,26129468249088660,14722526225893246,24513535476191528,23479507544557216,29556392790733432⟩,⟨3865301607722471,11703115554468302,12582185049325764,18750128650675408,10379636185899852,17275758191412824,17018902837260174,22165848060833716⟩,⟨2253801068,5116562758100555,6085694859285431,11202255363584918,6891651657747586,12060222982800480,12977344263231946,18145915588284840⟩]
private theorem credit : claim92 p_15_0_0_0_0 mn introIndices startCap (flat92 53011107205754880) qs92 = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg 53011107205754880 ≤ 100734243903755540 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 vx1 100734243903755540 := approve _ lg mn tickets _ success 53011107205754880 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_0_0_0_0 100734243903755540 ≤ 104662645263378553 := by decide +kernel
end p_15_0_0_0_0_v
namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![356018980813,100238645344,168079012,587947141],
vx0,
![975554278227,55880508767,20496859268,0],
![0,0,0,687691841],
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
![0,960535225296,4948960908,124368312],
![29488639929098,0,178740260785,992824729],
![35749655800663,0,0,0],
![0,209182590232,0,1672],
![0,113121945442,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808749091,94560398452,17339097877,547400068]
  | some i => match i.val with
    | 1 => ![339162323400,51041097717,8669967116,546763224]
    | 3 => ![693581342800,59423138920,14009949316,259446018]
    | 4 => ![554279388081,53828834459,11911107823,328445965]
    | 5 => ![1021234710199,92055523982,15386820424,576817373]
    | 7 => ![1082221329199,92055428457,15573434937,574005068]
    | 9 => ![1072789710199,92909538726,16316040162,562815318]
    | 10 => ![1063100529412,92055523982,15386820446,576817373]
    | 12 => ![1110167640624,93613695236,16890943484,554153043]
    | 13 => ![1152087192199,92055296171,16578822237,558855868]
    | 15 => ![1235035259199,96659733086,18608126437,528277333]
    | 16 => ![1730573081199,102620633206,21484291467,484939353]
    | 17 => ![1110840477548,92683122670,15982513700,567840533]
    | 18 => ![1156645145199,94703324472,17605802452,543381148]
    | 23 => ![1209574945199,95999550504,18224520102,534058443]
    | 24 => ![1056808642199,92608477508,15922810232,568740408]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt915,rt916,rt855,rt856,rt857,(112678790,2395164),(55643818,4987424),rt2,rt0,rt866,rt0,rt4,rt1,rt4,rt10,rt2,rt2,rt0,rt867,rt868,rt3,rt605,rt137,rt95] [rt57,rt57,rt57,rt57,rt57,rt57,rt1025,rt1025,(162409308,1622346),(162409308,1622346),rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt138,rt138,rt137,rt95],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,rt1,rt858,rt859,(179428568,1456036),(88606671,3082825),rt0,rt2,rt0,rt0,rt2,rt2,rt0,rt3,rt1,rt0,rt2,(82002656,3342250),(43333886,6444286),rt0,rt1,rt606,rt607] [rt72,rt72,rt72,rt72,rt72,rt72,rt1026,rt1026,(192409208,1348458),(192409208,1348458),(96131370,2830140),rt529,rt529,rt529,(96131370,2830140),rt529,rt529,rt529,(96131370,2830140),rt529,(71061722,3877405),rt608,rt608,rt606,rt607],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt938,rt0,rt1,rt0,rt918,rt860,(153193047,1727659),(75650858,3633099),rt2,rt2,(168826286,1549021),rt0,rt0,rt0,rt2,rt3,rt1,rt0,rt0,(77064205,3566015),(40678294,6871975),rt1,(236032104,1074234),rt609,rt610] [rt73,rt73,rt73,rt73,rt73,rt73,rt1027,rt1027,(180617963,1446179),(180617963,1446179),(90240235,3026210),rt530,rt530,rt530,(90240235,3026210),rt530,rt530,rt530,(90240235,3026210),rt530,(66706909,4139422),rt611,rt611,rt609,rt610],
quote90 11937 92054728128 5893918705 124540803 2155680 0 0 0 0 0 0 [rt6,rt6,rt4,rt8,rt2,rt2,rt2,rt1028,rt6,rt0,rt2,rt0,rt2,rt0,rt2,rt6,rt6,rt21,rt6,(84827621,3226963),(44852978,6221832),rt3,(239630197,1053903),rt343,rt940] [rt5,rt5,rt5,rt5,rt5,rt5,rt1029,rt1029,rt2,rt0,(99501304,2732390),rt208,rt208,rt208,(99501304,2732390),rt208,rt208,rt208,(99501304,2732390),rt208,(73552827,3741335),rt344,rt344,rt343,rt940],
quote90 11937 92054626723 6096837245 131978186 2024579 0 0 0 0 0 0 [rt4,rt1,rt0,rt2,rt1,rt2,rt2,(97169783,2800019),rt0,rt2,rt0,rt3,rt2,rt3,rt1,rt0,rt1,rt0,rt0,(85266713,3209044),(46015601,6059421),rt3,(239833702,1052753),rt941,rt942] [rt734,rt734,rt734,rt734,rt734,rt734,rt1030,rt1030,(203586295,1257573),(203586295,1257573),(102080452,2657578),rt531,rt531,rt531,(102080452,2657578),rt531,rt531,rt531,(102080452,2657578),rt531,(75459371,3642188),rt943,rt943,rt941,rt942],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt0,(164808419,1594932),rt4,(101753767,2667054),rt0,rt1,(190623560,1363257),rt3,rt0,rt3,rt3,rt0,rt1,rt2,(327265238,722214),(87014019,3138022),(45835800,6082789),rt3,rt1,rt944,rt945] [rt134,rt134,rt134,rt134,rt134,rt134,(60424956,4584154),(60424956,4584154),rt1,rt0,(101681586,2669148),rt389,rt389,rt389,(101681586,2669148),rt389,rt389,rt389,(101681586,2669148),rt389,rt389,rt946,rt946,rt944,rt945],
quote90 11937 92054728128 6181597136 129646404 2059715 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt0,rt4,rt0,rt1028,rt1,rt2,rt2,rt6,rt2,rt0,rt0,rt1,rt0,rt2,rt2,(84827621,3226963),(45651093,6108786),rt2,rt1,rt343,rt947] [rt5,rt5,rt5,rt5,rt5,rt5,rt1031,rt1031,(202537903,1264516),(202537903,1264516),(101271833,2681033),rt208,rt208,rt208,(101271833,2681033),rt208,rt208,rt208,(101271833,2681033),rt208,(74861628,3670560),rt344,rt344,rt343,rt947],
quote90 11937 93612906172 5593572015 135386296 1973225 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt0,(105302556,2571147),rt0,rt1,(193586982,1338697),rt0,rt3,rt2,rt2,rt4,rt0,rt3,rt0,(88366734,3091141),(46548361,5990181),rt3,(241270462,1044634),(141370457,1883054),(137841214,1936233)] [rt735,rt735,rt735,rt735,rt735,rt735,(62005692,4461237),(62005692,4461237),rt0,rt0,(103262322,2623296),rt390,rt390,rt390,(103262322,2623296),rt390,rt390,rt390,(103262322,2623296),rt390,rt390,(141370528,1883053),(141370528,1883053),(141370457,1883054),(137841214,1936233)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt3,rt8,rt2,rt4,rt21,rt115,rt6,(103375878,2620002),rt2,rt0,rt2,rt6,rt0,rt8,rt0,rt21,rt12,rt0,rt1,(87632330,3116593),(47347496,5886323),rt4,rt0,rt948,rt949] [rt21,rt21,rt21,rt21,rt21,rt21,rt1032,rt1032,rt6,rt6,(105035113,2577528),rt532,rt532,rt532,rt8,rt532,rt532,rt532,(105035113,2577528),rt532,(77643500,3538518),rt950,rt950,rt948,rt949],
quote90 11937 96658945731 5423847147 150614043 1757129 0 0 0 0 0 0 [rt6,rt4,rt4,rt6,rt1,rt0,rt2,rt8,rt1,rt1,rt2,rt4,rt6,rt0,rt4,rt6,rt12,rt8,rt8,(92407163,2951111),(48928785,5692521),rt3,rt0,(142467699,1866520),(138095527,1932401)] [rt736,rt736,rt736,rt736,rt736,rt736,(67286396,4103331),(67286396,4103331),rt4,rt2,(108543026,2493835),rt533,rt533,rt533,(108543026,2493835),rt533,rt533,rt533,(108543026,2493835),rt533,(80236601,3415437),(142467769,1866519),(142467769,1866519),(142467699,1866520),(138095527,1932401)],
quote90 11937 102619840294 2929484041 182070192 1434144 0 0 0 0 0 0 [rt3,rt0,rt3,(325519508,728352),rt3,rt1,rt3,(133656553,1999289),rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt2,(99174611,2741866),(58375516,4746283),rt3,(246279566,1016330),(144305504,1838828),(139104769,1917194)] [rt737,rt737,rt737,rt737,rt737,rt737,(88242908,3095432),(88242908,3095432),(236793356,1069933),rt1,(129499538,2061928),rt534,rt534,rt534,(129499538,2061928),rt534,rt534,rt534,(129499538,2061928),rt534,(95727963,2841841),(144305575,1838827),(144305575,1838827),(144305504,1838828),(139104769,1917194)],
quote90 11937 92682338689 6119800577 135444960 1972341 0 0 0 0 0 0 [rt1,rt12,rt0,rt8,rt6,(161439470,1633429),(201882362,1269949),(99694964,2726773),rt8,rt1,rt4,rt6,rt2,rt2,rt2,rt4,rt0,rt0,rt1,(86229252,3169762),(46561188,5988514),rt1,(240279808,1050232),(140789991,1891800),(137842584,1936213)] [rt738,rt738,rt738,rt738,rt738,rt738,(62034146,4459232),(62034146,4459232),rt4,rt8,(103290777,2622471),rt535,rt535,rt535,(103290777,2622471),rt535,rt535,rt535,(103290777,2622471),rt535,(76354061,3599722),(140790062,1891799),(140790062,1891799),(140789991,1891800),(137842584,1936213)],
quote90 11937 94702541767 6029518456 141054279 1887818 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt0,rt0,(222173472,1152544),(109715266,2465868),rt3,rt3,rt0,rt1,rt0,rt3,rt3,rt1,rt1,rt2,rt2,(90048755,3032847),(47434389,5875030),rt1,rt1,(141827236,1876171),(137935873,1934807)] [rt739,rt739,rt739,rt739,rt739,rt739,(63971245,4322775),(63971245,4322775),(210616078,1217850),rt0,(105227875,2572929),rt391,rt391,rt391,(105227875,2572929),rt391,rt391,rt391,(105227875,2572929),rt391,rt391,(141827307,1876170),(141827307,1876170),(141827236,1876171),(137935873,1934807)],
quote90 11937 95998760220 3780245470 147509137 1792608 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,(249650913,997280),rt0,(229907440,1108842),(113534509,2374748),rt10,rt0,rt0,rt0,rt0,rt1,rt2,rt3,rt0,rt0,rt0,(91504561,2982393),(48443422,5750177),rt3,(242724744,1036417),(142222583,1870214),(138043673,1933183)] [rt740,rt740,rt740,rt740,rt740,rt740,(66209671,4170391),(66209671,4170391),(215096341,1192534),(215096341,1192534),(107466301,2519524),rt536,rt536,rt536,(107466301,2519524),rt536,rt536,rt536,(107466301,2519524),rt536,(79440670,3453215),(142222654,1870213),(142222654,1870213),(142222583,1870214),(138043673,1933183)],
quote90 11937 92607688218 2991097715 128879098 2072332 0 0 0 0 0 0 [rt3,rt1,rt3,(241254638,1044724),rt1,(160836399,1640320),(201136062,1276134),(99326421,2737463),rt3,rt0,(188596601,1380056),rt1,rt0,rt1,rt1,rt3,rt0,rt0,rt0,(86088772,3175495),(45531146,6125775),rt1,rt1,(140751842,1892375),(137732540,1937871)] [rt741,rt741,rt741,rt741,rt741,rt741,(59749115,4637619),(59749115,4637619),(202165385,1267603),(202165385,1267603),(101005745,2688751),rt537,rt537,rt537,(101005745,2688751),rt537,rt537,rt537,(101005745,2688751),rt537,(74664932,3680589),(140751912,1892374),(140751912,1892374),(140751842,1892375),(137732540,1937871)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt2,rt0,rt0,(108068938,2505146),rt0,rt4,(195897054,1319553),rt0,rt0,rt2,rt0,rt1,rt0,rt2,rt4,(89421214,3054595),(47323127,5889490),rt0,(241759180,1041873),rt951,rt952] [rt135,rt135,rt135,rt135,rt135,rt135,(63724423,4340162),(63724423,4340162),(210122058,1220642),(210122058,1220642),(104981053,2578817),rt538,rt538,rt538,(104981053,2578817),rt538,rt538,rt538,(104981053,2578817),rt538,(77603538,3540415),rt953,rt953,rt951,rt952]]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831959476250402,32302955187187728,27658951146991244,39887622172127168,22491623188653640,36212309327227896,34419305857292084,41897667310064936⟩,⟨13831958174344394,28904773971168148,23234312510448168,34843276120213652,19630840124614416,32107867816285624,28168330540117992,37181506044730920⟩,⟨13831957897013964,21621698132356144,19915834232139916,27244446271416524,17620560771190366,25260674512503716,23338820123411620,29698823454913864⟩,⟨10085624813436742,20815387951104608,19915830496300992,26485866903441948,17390031186987248,24469851985897272,23338816387572696,29040503584761548⟩,⟨7514146728451071,19326976306627696,19022170887370380,25086543193943680,15717574865480420,23136394696195692,22361298615685204,27598352419840936⟩,⟨7470592794292294,19326975662106352,16720565411065174,23934629171959144,14785366478114832,22703505598314332,20542554606343616,26391036246655156⟩,⟨5331467403059696,17120515474463764,16720562124831926,22592098324842040,13902881235542580,20913837135589876,20248552151242792,25094135312747036⟩,⟨5331467297511240,17000135565324420,15296925179061940,21908150362996300,13188596643953884,20587695241315004,19108808347717656,24349643970715800⟩,⟨121636563959194,15970383327534512,13873268116365908,21045360551176552,9872547110763488,19614750183654388,17323742608302924,23209080363225352⟩,⟨121636278275222,14184608758630786,13873267830681936,20237237174246312,9872546825079516,18517036875672848,17323742322618952,22545943429099416⟩,⟨121635965737454,14184608446093018,13873267518144168,20237236861708544,9872546512541748,18517036563135080,17323742010081184,22545943116561648⟩,⟨121635167998358,12443477722214662,13873266720405072,19449316050004336,9872545714802652,17446765568655856,17323741212342088,21899384086591640⟩,⟨121632340080246,12443474894296550,11581325300419174,18281673500787944,9150253216750888,17076148826186544,15748498603889758,20944270418901788⟩,⟨121632173166055,7398662377286553,6997447949369412,12282513849843938,5538804699168441,11258140659812318,10664499349019778,15006601529303894⟩,⟨2061785102,4347296869904486,3342767404611495,7690062212730879,4094225227834338,8490346934142009,7436990570660730,11833112276968400⟩]
private theorem credit : claim92 p_15_11_11_0_0 mn introIndices startCap (flat92 43093714260410064) qs92 = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg 43093714260410064 ≤ 83148746064454175 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 vx1 83148746064454175 := approve _ lg mn tickets _ success 43093714260410064 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_11_11_0_0 83148746064454175 ≤ 86746320420271876 := by decide +kernel
end p_15_11_11_0_0_v
namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![1582442790397,0,21027595839,0],
![0,4885086620,0,0],
vx0,
![0,122131809299,0,865067849],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,35533463159,223548291,0],
![47805256802214,907833614811,192136079671,1090888839],
![0,5566922864,0,0],
![0,309746548755,0,0],
![19802641601263,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543505253,104553439000,16762255521,553441263]
  | some i => match i.val with
    | 1 => ![339162325881,51041126940,8669967154,546762948]
    | 3 => ![738978229943,59395480719,13236652830,259662526]
    | 4 => ![598187407802,55423529064,11628541749,306567903]
    | 5 => ![1347123775874,103970998861,15386824305,569875901]
    | 7 => ![1347123775874,103893618040,15573434589,567027028]
    | 9 => ![1392268446299,104109527240,16066437831,561393028]
    | 10 => ![1347123775874,103970998861,15386824305,569875901]
    | 12 => ![1415227439874,104244909568,16334835531,558325628]
    | 13 => ![1347123775874,103893618040,16578821871,562668503]
    | 15 => ![1678733650783,107249604149,22170058246,524998953]
    | 16 => ![2331839496874,122124657520,27050349981,435881593]
    | 17 => ![1347123775874,103893618040,15954821941,562668503]
    | 18 => ![1483112117874,104686715616,16940078646,551409893]
    | 23 => ![1614255848371,106201153768,18437999616,534293488]
    | 24 => ![1386823105376,104077401720,15840269996,563976843]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt4,(174978671,1492915),rt591,rt592,rt593,rt864,rt865,rt4,rt3,rt2,rt3,rt0,rt10,rt3,rt1,rt4,rt0,rt2,(76136340,3610056),(52766464,5266335),rt1,rt481,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,(177612787,1471085),(177612787,1471085),(117056486,2299469),rt392,rt392,rt392,(117056486,2299469),rt392,rt392,rt392,(117056486,2299469),rt392,rt392,rt97,rt97,rt89,rt85],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt1,rt0,rt926,rt594,(136268633,1959930),rt869,rt870,rt0,rt1,(190333208,1365663),rt0,rt2,rt1,rt4,rt0,rt2,rt2,rt1,(86881482,3143145),(60388393,4587047),rt10,rt976,rt360,rt361] [rt59,rt59,rt59,rt59,rt59,rt59,rt275,rt275,rt1,rt0,(133964880,1994643),rt539,rt539,rt539,(133964880,1994643),rt539,rt539,rt539,(133964880,1994643),rt539,(75268106,3651267),rt363,rt363,rt360,rt361],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt2,rt0,rt4,rt871,rt596,rt0,rt872,rt4,rt1,(182043976,1434361),rt0,rt1,rt1,rt4,rt4,rt1,rt0,rt0,(83097691,3297561),(57704409,4805525),rt3,rt882,rt141,rt364] [rt13,rt13,rt13,rt13,rt13,rt13,rt276,rt276,rt2,rt0,(128010764,2089015),rt540,rt540,rt540,(128010764,2089015),rt540,rt540,rt540,(128010764,2089015),rt540,(71922789,3830372),rt142,rt142,rt141,rt364],
quote90 11937 103970179182 5470792442 130396745 2048409 0 0 0 0 0 0 [rt4,rt6,rt21,rt2,rt6,rt977,rt4,rt341,rt12,rt0,rt0,rt0,rt4,rt2,rt4,rt0,rt6,rt6,rt6,(91343184,2987985),rt887,rt1,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt0,rt1,rt209,rt210,rt210,rt210,rt209,rt210,rt210,rt210,rt209,rt210,rt91,rt169,rt169,rt168,rt53],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,rt107,rt2,rt874,rt0,rt4,rt4,rt3,rt2,rt1,rt0,rt0,rt1,rt1,rt0,(91782267,2972768),rt887,rt1,(252308639,985757),rt366,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt1,rt1,rt209,rt91,rt91,rt91,rt209,rt91,rt91,rt91,rt209,rt91,rt91,rt367,rt367,rt366,rt53],
quote90 11937 104108731661 5361866652 136156181 1961624 0 0 0 0 0 0 [rt1,rt4,rt1,rt1,rt0,(162287187,1623742),rt1,(114030137,2362923),rt2,rt3,rt0,rt10,rt0,rt3,rt1,rt1,rt3,rt0,rt1,(92942275,2932566),(64413864,4291595),rt3,rt3,(148153212,1785248),(144575950,1834752)] [rt742,rt742,rt742,rt742,rt742,rt742,(75972718,3617822),(75972718,3617822),(216818126,1182805),(216818126,1182805),(142894937,1860082),rt393,rt393,rt393,(142894937,1860082),rt393,rt393,rt393,(142894937,1860082),rt393,rt393,(148153283,1785247),(148153283,1785247),(148153212,1785248),(144575950,1834752)],
quote90 11937 103970179182 5793911888 130396745 2048409 0 0 0 0 0 0 [rt4,rt0,rt0,rt4,rt2,rt6,rt0,rt341,rt0,rt8,rt0,rt6,rt2,rt1,rt0,rt0,rt1,rt0,rt1,(91343184,2987985),rt887,rt0,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt0,rt0,rt209,rt210,rt210,rt210,rt209,rt210,rt210,rt210,rt209,rt210,rt91,rt169,rt169,rt168,rt53],
quote90 11937 104244127851 5189544975 138430738 1927350 0 0 0 0 0 0 [rt2,rt3,rt0,rt1,rt0,(164998276,1592763),rt2,(115686914,2325782),rt2,rt2,(204994211,1249617),rt0,rt3,rt4,rt1,rt2,rt0,rt1,rt2,(93573799,2910679),(64851544,4260763),rt3,rt0,(148324712,1783288),(144622710,1834048)] [rt743,rt743,rt743,rt743,rt743,rt743,(76943661,3571736),(76943661,3571736),rt2,rt1,(143865880,1845452),rt394,rt394,rt394,(143865880,1845452),rt394,rt394,rt394,(143865880,1845452),rt394,rt394,(148324783,1783287),(148324783,1783287),(148324712,1783288),(144622710,1834048)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt6,rt6,rt4,rt115,rt12,(117193001,2296847),rt2,rt0,rt4,rt12,rt1,rt12,rt4,rt4,rt8,rt0,rt0,(94147884,2890783),rt887,rt4,rt1,rt298,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt6,rt8,rt4,rt91,rt91,rt91,rt209,rt91,rt91,rt91,rt209,rt91,rt91,rt370,rt370,rt298,rt53],
quote90 11937 107248607289 5015759601 187881773 1385980 0 0 0 0 0 0 [rt6,rt6,rt4,rt8,rt1,rt0,rt2,rt6,rt0,rt0,rt0,rt2,rt6,rt2,rt4,rt2,rt2,rt4,rt6,(107303733,2523403),(69874921,3942231),rt3,rt1,(152053289,1740683),(145159382,1825961)] [rt744,rt744,rt744,rt744,rt744,rt744,(88087460,3100819),(88087460,3100819),rt0,rt0,(155009679,1706901),rt395,rt395,rt395,(155009679,1706901),rt395,rt395,rt395,(155009679,1706901),rt395,rt395,(150188376,1761993),(152053360,1740682),(152053289,1740683),(145159382,1825961)],
quote90 11937 122123856445 1766160448 229240183 1112613 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt0,rt2,rt0,(181832064,1436117),rt4,rt2,rt3,rt1,rt4,rt2,rt0,rt3,rt0,rt0,rt2,(118786774,2266227),(82325466,3329076),rt3,rt3,(155171686,1705049),(146489537,1805918)] [rt745,rt745,rt745,rt745,rt745,rt745,(115707599,2325384),(115707599,2325384),rt0,rt0,(182629818,1429506),rt396,rt396,rt396,(182629818,1429506),rt396,rt396,rt396,(182629818,1429506),rt396,rt396,(155171757,1705048),(155171757,1705048),(155171686,1705049),(146489537,1805918)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt4,rt0,rt4,rt6,rt50,rt1,rt875,rt2,rt1,rt6,rt0,rt2,rt2,rt2,rt4,rt4,rt1,rt2,(92679649,2941667),rt887,rt0,rt3,rt298,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt4,rt8,rt209,rt91,rt91,rt91,rt209,rt91,rt91,rt91,rt209,rt91,rt91,rt373,rt373,rt298,rt53],
quote90 11937 104685926952 5698071734 143559916 1850062 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt0,rt0,rt1,(119422981,2254004),rt10,rt1,rt4,rt3,rt1,rt10,rt3,rt3,rt0,rt4,rt0,(94997900,2863018),(66145669,4174378),rt3,rt3,(148711449,1778869),(144760968,1831965)] [rt746,rt746,rt746,rt746,rt746,rt746,(79814534,3435470),(79814534,3435470),rt1,(222647411,1149866),(146736753,1802193),rt541,rt541,rt541,(146736753,1802193),rt541,rt541,rt541,(146736753,1802193),rt541,(82443977,3324239),(148711520,1778868),(148711520,1778868),(148711449,1778869),(144760968,1831965)],
quote90 11937 106200367439 3217964398 156254162 1692680 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,(252575292,984819),(186242357,1399567),rt2,(128669407,2076361),rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt3,rt0,rt2,rt0,(98522420,2760784),(68645742,4018667),rt10,rt3,(149668587,1767932),(145028063,1827940)] [rt747,rt747,rt747,rt747,rt747,rt747,(85360665,3205209),(85360665,3205209),rt1,rt0,(152282884,1738059),rt542,rt542,rt542,(152282884,1738059),rt542,rt542,rt542,(152282884,1738059),rt542,(85560069,3197072),(149668658,1767931),(149668658,1767931),(149668587,1767932),(145028063,1827940)],
quote90 11937 104076618762 2243883307 134239499 1990505 0 0 0 0 0 0 [rt1,rt1,(310593454,780831),(240004026,1051790),rt1,(160002658,1649847),(228083981,1119146),(112634036,2396231),rt1,rt0,(202444901,1265287),rt2,rt0,rt4,rt1,rt3,rt1,rt0,rt0,(92410114,2951009),(64310056,4298907),rt3,rt3,(148008696,1786899),(144564860,1834920)] [rt748,rt748,rt748,rt748,rt748,rt748,(75742432,3628753),(75742432,3628753),(216468708,1184779),(216468708,1184779),(142664651,1863552),rt543,rt543,rt543,(142664651,1863552),rt543,rt543,rt543,(142664651,1863552),rt543,(80156069,3419259),(148008766,1786899),(148008766,1786899),(148008696,1786899),(144564860,1834920)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt2,(169315647,1543429),rt1,(118325307,2275093),rt0,rt0,(207197405,1237168),rt0,rt0,rt4,rt2,rt0,rt1,rt0,rt0,(94579492,2875824),(65848877,4192863),rt3,rt3,rt295,rt684] [rt41,rt41,rt41,rt41,rt41,rt41,rt604,rt604,rt1,rt0,(146078352,1812114),rt544,rt544,rt544,(146078352,1812114),rt544,rt544,rt544,(146078352,1812114),rt544,(82074056,3339336),rt296,rt296,rt295,rt684]]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16967350193087716,35438345904025044,30794341863828556,43023012888964480,25627013905490952,39347700044065216,37554696574129392,45033058026902240⟩,⟨16967349835878296,32040165632702052,26369704171982068,37978667781747552,22766231786148320,35243259477819532,31303722201651900,40316897706264824⟩,⟨10262577118858444,24225125669585028,23051225660817612,30379837700094144,20705732162039008,28396065941181416,26474211552089316,32834214883591564⟩,⟨10262573092458564,22779875389688888,23051221634417732,29621258041558624,19216350182238312,27600044909572060,26474207525689436,32175894722878292⟩,⟨7868114887476521,21187651028307708,21888613308898236,28094818468196064,17475221725526948,25988114670424296,25381073672545676,30706809609170688⟩,⟨7017877319394303,21187650901394388,19084513497700572,26713384853305076,16383504912471532,25442607311452296,23264063422304968,29416515308007744⟩,⟨5554645247300183,18550670832844692,19084509230285424,25293657889667564,15346954376361888,23356251240729684,22942555314535636,28042479549824656⟩,⟨5554644913228867,18550670498773376,17393275898340938,24450784173493392,14530928281535430,22955785872667952,21609785782788296,27206207635147876⟩,⟨596146148440881,16957577189127854,15139855659985832,23278475291453948,10963177637747704,21823335342741144,19591612255728008,25915288660708160⟩,⟨596140649185381,15114030164161146,15139850160730332,22361442228089364,10963172138492204,20599650102077928,19591606756472508,25202756242581656⟩,⟨596140438637437,15114029953613202,15139849950182388,22361442017541420,10963171927944260,20599649891529984,19591606545924564,25202756032033712⟩,⟨260668930982383,13316573987325026,15139846971462640,21467337163815316,10888840558866540,19406559164937716,19591603567204816,24508039307414736⟩,⟨260666215924551,13316571272267194,12659981249658100,20108873919342436,10101565871372846,18955446436723388,17735128565490664,23394907236566168⟩,⟨260666090851170,7971218714705701,7700255111091301,13423975084890826,6165205884120147,12386780264427478,11889124062098614,16636871544861988⟩,⟨507442002,4508774773307044,3919241250486440,8428015516351482,4590661816978238,9146638593244302,8509902560022676,13065879336288740⟩]
private theorem credit : claim92 p_15_11_1_0_0 mn introIndices startCap (flat92 46229110051844288) qs92 = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg 46229110051844288 ≤ 91800542654853050 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 vx1 91800542654853050 := approve _ lg mn tickets _ success 46229110051844288 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_11_1_0_0 91800542654853050 ≤ 95398117010670751 := by decide +kernel
end p_15_11_1_0_0_v
namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![733228679113,91019527762,10585024499,0],
![0,0,7595773474,0],
vx0,
![0,0,0,1008296372],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,962912644387,5045426331,124368312],
![29581782225545,0,178643795362,1043205077],
vx0,
![16110597925500,331765273359,0,0],
![19545915578717,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541089462,105684797752,17927269281,480101395]
  | some i => match i.val with
    | 1 => ![339162325804,51041102788,8669967115,546763224]
    | 3 => ![738978223027,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541608,332517888]
    | 5 => ![1347123775873,103893738186,15386824305,567558638]
    | 7 => ![1347123775873,103893628685,15573434493,562667717]
    | 9 => ![1374234340873,104752391415,18043815036,551361150]
    | 10 => ![1347123775873,103893738186,15386824305,567558638]
    | 12 => ![1391829816873,104878185519,18314448921,544395832]
    | 13 => ![1347123775873,103893624761,16578821666,562667717]
    | 15 => ![1514378045442,106040504529,19926149881,498376424]
    | 16 => ![2055777326747,114936518152,23481045205,396414585]
    | 17 => ![1347123775873,103893618040,15954821808,562667717]
    | 18 => ![1427731245873,104710965792,17954719586,530184312]
    | 23 => ![1522839418873,105145484416,17393840944,495573102]
    | 24 => ![1342911486873,103894683752,15338712536,570186410]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt924,(174978671,1492915),rt591,rt592,rt593,rt864,rt865,rt0,(298092542,824784),rt866,rt1,rt0,rt3,(243893898,1029810),rt0,rt4,rt0,rt1,rt867,rt868,rt1,rt605,rt137,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt925,rt925,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt138,rt138,rt137,rt95],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt975,rt0,rt0,rt594,rt4,rt869,rt870,rt0,rt1,rt4,rt2,rt0,rt3,rt0,rt1,rt0,rt0,rt0,(80183134,3417974),(44199318,6314418),rt1,(237477627,1066066),(139148074,1916541),rt927] [rt59,rt59,rt59,rt59,rt59,rt59,rt275,rt275,rt928,rt928,rt595,rt193,rt193,rt193,rt595,rt193,rt193,rt193,rt595,rt193,(72480912,3799885),(139148145,1916540),(139148145,1916540),(139148074,1916541),rt927],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,(191653009,1354725),rt1,(180037671,1450988),rt2,rt596,rt0,rt872,rt0,rt0,rt929,rt0,rt2,rt0,rt0,rt4,rt2,rt0,rt1,rt930,(41515334,6732604),rt3,(235723962,1075975),rt749,rt931] [rt13,rt13,rt13,rt13,rt13,rt13,rt276,rt276,rt932,rt932,rt597,rt83,rt83,rt83,rt597,rt83,rt83,rt83,rt597,rt83,(68079543,4053932),rt750,rt750,rt749,rt931],
quote90 11937 103892927116 5473535719 130396745 2048409 0 0 0 0 0 0 [rt6,rt8,rt4,rt2,rt12,rt977,rt0,rt341,rt4,rt0,rt0,rt0,rt6,rt1,rt21,rt2,rt2,rt6,rt6,rt340,rt277,rt1,rt969,(138274310,1929707),rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt279,rt279,rt84,rt24,rt24,rt24,rt84,rt24,rt24,rt24,rt84,rt24,rt280,rt167,rt167,(138274310,1929707),rt136],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt107,rt2,rt874,rt1,rt0,rt0,rt3,rt0,rt1,rt0,rt1,rt2,rt4,rt0,(85083919,3216503),rt277,rt3,(239748983,1053231),(140478958,1896487),rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt279,rt279,rt84,rt194,rt194,rt194,rt84,rt194,rt194,rt194,rt84,rt194,rt280,(140479029,1896486),(140479029,1896486),(140478958,1896487),rt136],
quote90 11937 104751596542 5338423367 152913615 1730852 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,(182260696,1432565),rt4,(126236170,2123109),rt1,rt3,rt0,rt10,rt1,rt1,(319264969,750343),rt0,rt1,rt4,rt10,(90896579,3003463),(47880992,5816987),rt3,(242442964,1038009),(142057476,1872702),rt933] [rt224,rt224,rt224,rt224,rt224,rt224,rt934,rt934,rt935,rt935,rt598,rt163,rt163,rt163,rt598,rt163,rt163,rt163,rt598,rt163,rt163,(142057547,1872700),(142057547,1872700),(142057476,1872702),rt933],
quote90 11937 103892927116 5796425388 130396745 2048409 0 0 0 0 0 0 [rt6,rt1,rt1,rt0,rt1,rt8,rt2,rt341,rt2,rt0,(185433339,1406271),rt12,rt3,rt0,rt0,rt2,rt0,rt1,rt2,rt340,rt277,rt1,rt969,rt200,rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt2,rt279,rt84,rt24,rt24,rt24,rt84,rt24,rt24,rt24,rt84,rt24,rt280,rt167,rt167,rt200,rt136],
quote90 11937 104877388752 5165478642 155207119 1704644 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt0,rt2,rt0,(127906746,2091013),rt2,rt1,(200524185,1281205),rt2,rt10,rt1,rt0,rt0,rt0,rt3,rt0,(91533363,2981394),(48216426,5777141),rt1,(242738093,1036341),(142230405,1870096),rt936] [rt225,rt225,rt225,rt225,rt225,rt225,rt937,rt937,rt2,rt2,rt599,rt164,rt164,rt164,rt599,rt164,rt164,rt164,rt599,rt164,rt164,(142230476,1870095),(142230476,1870095),(142230405,1870096),rt936],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt4,rt2,rt4,rt115,rt2,rt6,rt6,rt1,rt6,rt4,rt2,rt6,rt2,rt8,rt8,rt1,rt0,(87449536,3122928),rt277,rt0,rt4,(141121378,1886807),rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt6,rt2,rt84,rt195,rt195,rt195,rt84,rt195,rt195,rt195,rt84,rt195,rt280,(141121449,1886806),(141121449,1886806),(141121378,1886807),rt136],
quote90 11937 106039565304 5062351739 168865600 1548572 0 0 0 0 0 0 [rt0,rt6,rt8,rt2,rt3,rt2,rt2,rt4,rt3,rt1,rt2,rt1,rt8,rt1,rt8,rt1,rt0,rt12,rt12,(95325601,2853512),(50552637,5504092),rt1,(244495673,1026410),(143260246,1854578),(138269011,1929787)] [rt751,rt751,rt751,rt751,rt751,rt751,(81136788,3377586),(81136788,3377586),(170161009,1533769),rt2,(112145359,2407890),rt545,rt545,rt545,(112145359,2407890),rt545,rt545,rt545,(112145359,2407890),rt545,(82899498,3305650),(143260316,1854577),(143260316,1854577),(143260246,1854578),(138269011,1929787)],
quote90 11937 114935728523 2194898752 198991836 1293904 0 0 0 0 0 0 [rt3,rt4,rt1,rt0,rt0,rt0,rt1,(159799318,1652170),rt2,rt3,rt1,rt1,rt0,rt0,rt0,rt3,rt1,rt0,rt0,(103690061,2610889),(60873654,4548659),rt3,(248372332,1004504),(145531744,1820350),(139371657,1913172)] [rt752,rt752,rt752,rt752,rt752,rt752,(104032807,2601441),(104032807,2601441),rt1,rt1,(135041378,1978422),rt546,rt546,rt546,(135041378,1978422),rt546,rt546,rt546,(135041378,1978422),rt546,(99824573,2723013),(145531815,1820349),(145531815,1820349),(145531744,1820350),(139371657,1913172)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt1,rt4,rt8,rt50,rt4,rt875,rt6,rt2,rt4,rt0,rt1,rt1,rt0,rt4,rt0,rt0,rt2,(85981301,3179881),rt277,rt2,(240164891,1050881),(140722656,1892815),rt136] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt4,rt6,rt84,rt196,rt196,rt196,rt84,rt196,rt196,rt196,rt84,rt196,rt280,(140722727,1892814),(140722727,1892814),(140722656,1892815),rt136],
quote90 11937 104710184171 5697266398 152158565 1739480 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt0,(181360737,1440023),rt3,(125686195,2133675),rt3,rt1,(198669911,1296572),rt1,rt1,rt3,rt3,rt3,rt4,rt2,rt0,(90686942,3010729),(48900834,5695841),rt3,(242345804,1038558),(142000546,1873559),(138092541,1932446)] [rt753,rt753,rt753,rt753,rt753,rt753,(77472447,3546637),(77472447,3546637),(164601012,1597302),(164601012,1597302),(108481018,2495315),rt547,rt547,rt547,(108481018,2495315),rt547,rt547,rt547,(108481018,2495315),rt547,(80190764,3417612),(142000617,1873558),(142000617,1873558),(142000546,1873559),(138092541,1932446)],
quote90 11937 105144693629 3276149877 147405361 1793793 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt2,rt0,(122223984,2200191),rt0,rt0,(195778786,1320533),rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt2,(89367228,3056466),(50713937,5486653),rt3,(241734159,1042014),(141642157,1878960),(138286244,1929528)] [rt754,rt754,rt754,rt754,rt754,rt754,(81494613,3362983),(81494613,3362983),rt2,rt4,(112503184,2399353),rt548,rt548,rt548,(112503184,2399353),rt548,rt548,rt548,(112503184,2399353),rt548,(83164008,3294855),(141642228,1878959),(141642228,1878959),(141642157,1878960),(138286244,1929528)],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [rt1,(247398526,1010007),rt3,rt1,rt0,(154936422,1707738),rt1,(109538003,2470097),rt3,rt2,rt0,rt0,rt1,rt1,rt4,rt3,rt0,rt2,rt2,(84531631,3239042),(47283868,5894592),rt1,rt1,(140328976,1898747),(137919792,1935049)] [rt248,rt248,rt248,rt248,rt248,rt248,rt1033,rt1033,(159158278,1659495),(159158278,1659495),(104893961,2580895),rt549,rt549,rt549,(104893961,2580895),rt549,rt549,rt549,(104893961,2580895),rt549,(77539158,3543471),(140329047,1898746),(140329047,1898746),(140328976,1898747),(137919792,1935049)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt0,rt0,rt1,(125516748,2136930),rt1,rt2,(198528414,1297745),rt0,rt0,rt0,rt1,rt0,rt4,rt0,rt2,(90622353,3012967),(51604243,5390397),rt3,rt1,rt1034,(138381359,1928094)] [rt45,rt45,rt45,rt45,rt45,rt45,rt1035,rt1035,rt0,rt0,(114478229,2352232),rt550,rt550,rt550,(114478229,2352232),rt550,rt550,rt550,(114478229,2352232),rt550,(84623990,3235273),rt1036,rt1036,rt1034,(138381359,1928094)]]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905486218572560,37376481929509888,32732477889313400,44961148914449328,27565149930975796,41285836069550048,39492832599614240,46971194052387088⟩,⟨18905485978328100,33978301775151852,28307840314431876,39916803924197360,24704367928598124,37181395620269328,33241858344101704,42255033848714624⟩,⟨12210587184358682,26162121784026024,24989361815806848,32317973855083452,22643868317028248,30334202096170652,28412347707078552,34772351038580800⟩,⟨12210583794244694,24718012180964016,24989358425692860,31559394832833816,21157094076226456,29538181700847188,28412344316964564,34114031514153420⟩,⟨9814198965155044,23127045303830712,23827649235774336,30033070946559872,19413360024174776,27926678917978848,27319211971193504,32644986630446416⟩,⟨8953700523540999,23127044761401004,21024958639220772,28651865275584332,18322545725038284,27381265464850488,25202463493889680,31354795083030144⟩,⟨7503543905795203,20489400865396600,21024955038602856,27232504610351676,17288052138861320,25294981273281588,24881113365989540,29980824216506240⟩,⟨7503543642769631,20489400602371028,19334778383976328,26389616379206720,16472676189746904,24894515976265600,23548880277439888,29144637151713352⟩,⟨2534577074096578,19501645564897276,17644599730541350,25372574602835420,12901608563403400,23762133363519672,21531145976012328,27853858327564552⟩,⟨2534576873746754,17589862999386808,17644599530191526,24501816670396124,12901608363053576,22538412058931396,21531145775662504,27141439834082084⟩,⟨2534576733899450,17589862859539504,17644599390344222,24501816530548820,12901608223206272,22538411919084092,21531145635815200,27141439694234780⟩,⟨2199354012510197,15725873494114884,17644597830951226,23652826182368588,12827525640394358,21345282283058604,21531144076422204,26446830299037456⟩,⟨2199352164150173,15725871645754860,15070388679517698,22331665552632944,12040251819598470,20929027931813860,19709416897918784,25354725640949000⟩,⟨2199351581721365,10187839536437176,9671048527861930,15690386347432084,8103891374990343,14449005048813858,13953839566873882,18721333834654292⟩,⟨3170332180,4749439401787941,4781364730323783,9530800961779544,5582571944214984,10382491364256730,10363933504206586,15163852924248334⟩]
private theorem credit : claim92 p_15_11_8_0_0 mn introIndices startCap (flat92 48167242175858360) qs92 = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg 48167242175858360 ≤ 89844177317820892 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 vx1 89844177317820892 := approve _ lg mn tickets _ success 48167242175858360 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_11_8_0_0 89844177317820892 ≤ 93623578628693961 := by decide +kernel
end p_15_11_8_0_0_v
namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx22,
vx0,
![1085785260295,182642019774,16332164131,0],
vx0,
vx0,
![529570339952,0,0,1221927915],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1230572654501,197055068338,0],
![30702524092186,0,0,824919676],
![16821765843227,0,0,0],
vx0,
![20485259491773,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1239853697377,96802541732,18680725942,459172756]
  | some i => match i.val with
    | 1 => ![339162324337,51041105712,8669967154,546762984]
    | 3 => ![693581342800,59423138920,14009949350,259446018]
    | 4 => ![554279390378,53828834459,11911107675,328445965]
    | 5 => ![1021234710199,91976459540,15386820463,562668085]
    | 7 => ![1082221329199,91976459540,15573434342,562667710]
    | 9 => ![1073911645199,92930672502,16191172146,534586252]
    | 10 => ![1063100530121,91976459540,15386820463,562667710]
    | 12 => ![1077509202199,92998450944,16245454171,532707818]
    | 13 => ![1152087192199,92055114548,16578821748,558854950]
    | 15 => ![1325824727529,95237675144,17755784026,485074306]
    | 16 => ![1685374209067,103077518318,21685081519,424841351]
    | 17 => ![1124792993199,92781879088,16061493116,538710690]
    | 18 => ![1205369530199,94286462220,17170561967,502049454]
    | 23 => ![1208089929727,95963182580,18202145501,472126942]
    | 24 => ![1056120260199,92595500174,15912436799,543876428]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt915,rt0,rt855,rt856,rt857,(141629448,1879151),(69940439,3938653),rt0,rt1,(142590291,1864673),rt4,rt1,rt1,(228615860,1116140),rt1,rt0,rt1,(244801041,1024684),(65088245,4244088),(45109551,6185491),rt3,rt1,rt89,rt85] [rt57,rt57,rt57,rt57,rt57,rt57,rt15,rt15,(155407369,1702356),(155407369,1702356),(122400480,2196800),rt397,rt397,rt397,(122400480,2196800),rt397,rt397,rt397,(122400480,2196800),rt397,rt397,rt97,rt97,rt89,rt85],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,(228809788,1115045),rt0,rt1,rt858,rt859,(208379226,1230490),(102903292,2633710),rt0,rt2,(170115972,1534284),rt1,rt2,rt1,rt2,rt1,rt0,rt2,rt1,(77652909,3538072),(51866048,5362092),rt3,(250880572,990778),rt1037,rt1038] [rt72,rt72,rt72,rt72,rt72,rt72,rt576,rt576,rt2,(185407269,1406487),(146028720,1812862),rt398,rt398,rt398,(146028720,1812862),rt398,rt398,rt398,(146028720,1812862),rt398,rt398,rt1039,rt1039,rt1037,rt1038],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt938,rt0,rt1,(183141893,1425262),rt918,rt860,rt2,(89947480,3036356),rt0,rt1,(159297201,1657908),rt3,rt1,rt1,rt1,rt1,rt0,rt1,rt4,(72714458,3787129),(49210456,5659062),rt3,(248591759,1003264),rt1040,rt1041] [rt73,rt73,rt73,rt73,rt73,rt73,rt578,rt578,rt0,(173616024,1504208),(136741810,1952800),rt399,rt399,rt399,(136741810,1952800),rt399,rt399,rt399,(136741810,1952800),rt399,rt399,rt1042,rt1042,rt1040,rt1041],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt8,rt4,rt2,rt4,rt6,rt939,rt1,rt922,rt12,rt0,rt0,rt2,rt4,rt2,rt6,rt4,rt2,rt6,rt2,(80477874,3404476),(53385140,5205739),rt3,rt1,rt755,rt1043] [rt5,rt5,rt5,rt5,rt5,rt5,rt223,rt223,rt2,rt0,(151341155,1748820),rt400,rt400,rt400,(151341155,1748820),rt400,rt400,rt400,rt4,rt400,rt400,rt401,rt401,rt755,rt1043],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt0,rt4,rt1,(111466405,2424089),rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt0,rt0,rt2,rt0,(80916965,3386557),(54547762,5091867),rt1,rt1,rt1044,rt1045] [rt5,rt5,rt5,rt5,rt5,rt5,rt580,rt580,rt0,(193200663,1341899),(152166880,1739385),rt402,rt402,rt402,(152166880,1739385),rt402,rt402,rt402,(152166880,1739385),rt402,rt402,rt1046,rt1046,rt1044,rt1045],
quote90 11937 92929887202 5769524383 130964827 2039849 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt0,(163547127,1609345),rt1,(115279598,2333607),rt1,rt0,rt0,rt2,rt2,rt1,rt3,rt1,(230312248,1106555),rt1,rt1,(82370465,3327239),(54389353,5107383),rt3,rt3,(148282555,1783770),(144323008,1838564)] [rt756,rt756,rt756,rt756,rt756,rt756,(82634018,3316484),(82634018,3316484),rt2,rt2,(154900231,1708151),rt403,rt403,rt403,(154900231,1708151),rt403,rt403,rt403,(154900231,1708151),rt403,rt403,(148282626,1783769),(148282626,1783769),(148282555,1783770),(144323008,1838564)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt4,rt0,rt0,rt2,rt2,rt8,rt2,rt922,rt1,rt0,rt0,rt6,rt1,rt1,rt0,rt0,rt2,rt2,rt2,(80477874,3404476),(54183255,5127569),rt2,rt3,rt755,rt1047] [rt5,rt5,rt5,rt5,rt5,rt5,rt223,rt223,rt0,(192152271,1350588),(151341155,1748820),rt404,rt404,rt404,rt6,rt404,rt404,rt404,rt4,rt404,rt404,rt401,rt401,rt755,rt1047],
quote90 11937 92997659909 5616953723 131403549 2033238 0 0 0 0 0 0 [rt0,rt4,rt0,rt2,rt1,rt2,rt2,(115614674,2327170),rt1,rt0,(180730631,1445245),rt2,rt1,rt2,rt0,rt2,rt2,rt3,rt1,(82498188,3322027),(54457934,5100665),rt3,rt3,(148317240,1783374),(144330335,1838453)] [rt757,rt757,rt757,rt757,rt757,rt757,(82874205,3306682),(82874205,3306682),(196976054,1310610),(196976054,1310610),(155140418,1705407),rt405,rt405,rt405,(155140418,1705407),rt405,rt405,rt405,rt2,rt405,rt405,(148317311,1783373),(148317311,1783373),(148317240,1783374),(144330335,1838453)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt12,rt4,rt6,rt115,rt2,rt8,rt2,rt4,rt4,rt8,rt2,rt6,rt1,rt8,rt12,rt0,rt0,(83282583,3290016),(55879658,4966605),rt2,rt0,rt1048,(144482225,1836165)] [rt21,rt21,rt21,rt21,rt21,rt21,rt583,rt583,rt4,rt8,(156615496,1688551),rt406,rt406,rt406,rt2,rt406,rt406,rt406,rt4,rt406,rt406,rt1049,rt1049,rt1048,(144482225,1836165)],
quote90 11937 95236886613 5478648201 150472674 1758744 0 0 0 0 0 0 [rt2,rt4,rt6,rt8,rt0,rt0,rt2,(124937698,2148055),rt1,rt1,(188515837,1380725),rt2,rt8,rt0,rt12,rt0,rt21,rt0,rt2,(86051906,3177000),(59191723,4681714),rt3,rt3,rt1050,rt1051] [rt249,rt249,rt249,rt249,rt249,rt249,(89557081,3049887),(89557081,3049887),rt0,rt1,(161823294,1629043),rt407,rt407,rt407,(161823294,1629043),rt407,rt407,rt407,rt4,rt407,rt407,rt1052,rt1052,rt1050,rt1051],
quote90 11937 103076726680 2902232899 183771805 1420041 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt3,rt1,rt0,(149192621,1773371),rt2,rt2,rt2,rt1,rt2,rt10,rt0,rt1,rt0,rt2,rt1,(95297311,2854333),(66046029,4180583),rt3,(259058185,962026),(151793040,1743656),(145568349,1819799)] [rt758,rt758,rt758,rt758,rt758,rt758,(106943353,2532001),(106943353,2532001),rt1,rt2,(179209566,1457851),rt408,rt408,rt408,(179209566,1457851),rt408,rt408,rt408,(179209566,1457851),rt408,rt408,(151793111,1743656),(151793111,1743656),(151793040,1743656),(145568349,1819799)],
quote90 11937 92781089910 6116545600 136114276 1962255 0 0 0 0 0 0 [rt0,rt6,rt0,rt2,rt4,(162237240,1624313),rt0,(114479112,2352211),rt21,rt0,rt4,rt1,rt3,rt2,rt4,rt2,rt2,rt2,rt2,(82065339,3339692),(55359331,5012537),rt1,(252925592,983588),rt1053,rt1054] [rt250,rt250,rt250,rt250,rt250,rt250,(82060218,3339901),(82060218,3339901),rt12,rt2,rt4,rt409,rt409,rt409,(154326431,1714708),rt409,rt409,rt409,(154326431,1714708),rt409,rt409,rt1055,rt1055,rt1053,rt1054],
quote90 11937 94285679100 6043358227 145513165 1820630 0 0 0 0 0 0 [rt1,rt0,rt2,rt3,rt1,(173439957,1505667),rt1,(121325217,2217458),rt1,rt1,rt4,rt0,rt1,rt2,rt3,rt0,rt0,rt1,rt3,(84674913,3233195),(56895413,4876939),rt0,rt1,(148908363,1776619),(144590743,1834530)] [rt759,rt759,rt759,rt759,rt759,rt759,rt21,rt21,(202173290,1267538),rt2,(159233816,1658632),rt410,rt410,rt410,(159233816,1658632),rt410,rt410,rt410,(159233816,1658632),rt410,rt410,(148908434,1776618),(148908434,1776618),(148908363,1776619),(144590743,1834530)],
quote90 11937 95962393150 3782249910 147328037 1794677 0 0 0 0 0 0 [rt3,rt0,rt10,rt0,(249344413,999011),rt2,rt0,(127693016,2095119),rt0,rt1,rt0,rt3,rt0,rt10,rt1,rt4,rt1,rt0,rt0,(87102168,3134967),(56947274,4872361),rt3,rt3,rt1056,rt1057] [rt151,rt151,rt151,rt151,rt151,rt151,(91532132,2981437),(91532132,2981437),rt1,rt2,(163798344,1606474),rt411,rt411,rt411,(163798344,1606474),rt411,rt411,rt411,(163798344,1606474),rt411,rt411,rt1058,rt1058,rt1056,rt1057],
quote90 11937 92594718551 2991942705 128795140 2073945 0 0 0 0 0 0 [rt1,rt1,rt3,(241097473,1045612),(217978542,1176248),(160731622,1641517),(229957059,1108562),(113559012,2374163),rt3,rt0,(179014048,1459472),rt3,rt1,rt1,rt1,rt0,rt0,rt0,rt2,(81714618,3354005),(54050184,5140602),rt3,rt3,(148104449,1785805),(144286773,1839110)] [rt236,rt236,rt236,rt236,rt236,rt236,(81400678,3366816),(81400678,3366816),rt0,rt0,(153666891,1722244),rt412,rt412,rt412,(153666891,1722244),rt412,rt412,rt412,(153666891,1722244),rt412,rt412,(148104520,1785804),(148104520,1785804),(148104449,1785805),(144286773,1839110)],
quote90 11937 96801755586 4522627301 151201667 1750414 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt1,rt4,rt1,(130647216,2044635),rt0,rt1,rt2,rt3,rt1,rt1,rt4,rt2,rt2,rt0,rt0,(88228240,3095940),(57552806,4818907),rt1,rt3,rt1059,rt1060] [rt152,rt152,rt152,rt152,rt152,rt152,(93649744,2908047),(93649744,2908047),rt0,rt0,(165915957,1582277),rt413,rt413,rt413,(165915957,1582277),rt413,rt413,rt413,(165915957,1582277),rt413,rt413,rt1061,rt1061,rt1059,rt1060]]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15907896606097770,34378892317035096,29734888276838612,41963559301974528,24567560318501008,38288246457075264,36495242987139456,43973604439912304⟩,⟨15907895292790610,30980711089614368,25310249628894380,36919213238659872,21706777243060636,34183804934731840,30244267658564208,39257443163177136⟩,⟨12192266264320772,24126641449647000,21991771475660488,29320383514937096,19696498014710988,27336611756024288,25414757366932192,31774760698434436⟩,⟨12192263890950500,22891326557093836,21991769102290216,28561805509431172,19468637852149792,26545790591886500,25414754993561920,31116442190750772⟩,⟨9617083983689560,21403256464649512,21100902616045124,27162838984119952,17796614542034322,25212674854217508,24437521110570072,29674357127018232⟩,⟨9552348474792868,21403256190133320,18804138615057820,26010922205709672,16867122158615314,24779786126341316,22620112146518444,28467122876097324⟩,⟨7441345442440840,19197817141395472,18804137549219652,24669748408875752,15983201079135452,22991138802521584,22326574655183304,27170596935530368⟩,⟨7441345047893304,19197816746847936,17383788141324762,23985756605893180,15271379381530030,22675028269546872,21187830528437700,26426296968651436⟩,⟨2198308318461823,18057634830445648,15963437662069904,23140037537181924,11949218865266120,21702001686565524,19403076531893768,25290299007338748⟩,⟨2198308138329235,16270668282765594,15963437481937316,22331406385205732,11949218685133532,20603096399807652,19403076351761180,24626949815888416⟩,⟨2198308000683963,16270668145120322,15963437344292044,22331406247560460,11949218547488260,20603096262162380,19403076214115908,24626949678243144⟩,⟨2198306337568683,14528374273646254,15963435681176764,21542989386897660,11949216884372980,19531662120087444,19403074551000628,23980182729093064⟩,⟨2198305649837107,14528373585914678,13669246769510510,20373886180290852,11226926526507752,19161047517804668,17828059253449334,23026548920633164⟩,⟨2198305495042043,9480193442797998,9080870166846084,14369399745855414,7615478021044429,13339671725323764,12744911671465016,17090143020640804⟩,⟨3066399858,4597764468835556,4153260948232931,8751022350668629,5112145564615798,9762511890712808,9265403446448872,13915769772545882⟩]
private theorem credit : claim92 p_15_15_6_0_0 mn introIndices startCap (flat92 45169651902569832) qs92 = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg 45169651902569832 ≤ 87980816681467041 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 vx1 87980816681467041 := approve _ lg mn tickets _ success 45169651902569832 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_15_6_0_0 87980816681467041 ≤ 91760217992340110 := by decide +kernel
end p_15_15_6_0_0_v
namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2367153954973,15615649914,23365251603,0],
vx0,
![0,138941438129,0,0],
![0,0,0,810200337],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![29545222403072,917691956322,190021972197,1205783784],
![37277964835829,196477940591,0,0],
vx24,
![0,116970460552,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541097391,105684797752,17927268689,480100672]
  | some i => match i.val with
    | 1 => ![339162335895,51041102788,8669967155,546762948]
    | 3 => ![738978220802,59395480719,13236652831,259662526]
    | 4 => ![598187407802,55423529064,11628541750,306567903]
    | 5 => ![1347123775874,103893625805,15386824367,562667773]
    | 7 => ![1347123775874,103893625805,15573434572,562667773]
    | 9 => ![1369703399703,103976537937,18513216647,553668601]
    | 10 => ![1347123775874,103893625805,15386824367,562667773]
    | 12 => ![1416210912874,104250709088,16251632017,535132501]
    | 13 => ![1347123775874,103893625805,16578821872,562667773]
    | 15 => ![1514378506874,105047854078,19906446942,522967290]
    | 16 => ![2140237057874,113650051040,22888707812,423408250]
    | 17 => ![1347123775874,103893625805,15954821942,562667773]
    | 18 => ![1450343972480,104452010720,16565802842,521528701]
    | 23 => ![1522649536295,105143293496,17391675047,495635936]
    | 24 => ![1342911486874,103919443630,15338712537,564866697]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt924,rt0,rt591,rt592,rt593,rt864,rt865,rt1,rt1,rt2,rt3,rt2,rt3,rt0,rt0,rt2,rt2,rt2,rt1020,rt1021,rt3,rt481,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt1062,rt1062,rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt97,rt97,rt89,rt85],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt975,rt0,rt926,rt594,rt4,rt869,rt870,rt0,rt2,rt0,rt1,rt0,rt1,rt4,rt1,rt2,rt0,rt0,(92381848,2951988),(75347809,3647484),rt3,rt976,rt360,rt361] [rt59,rt59,rt59,rt59,rt59,rt59,rt275,rt275,rt0,rt0,rt760,rt171,rt171,rt171,rt760,rt171,rt171,rt171,rt760,rt171,rt171,rt363,rt363,rt360,rt361],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,(191653009,1354725),rt1,rt0,rt871,rt596,rt0,rt872,rt2,rt1,(194093748,1334498),rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt0,(88598058,3083123),(72663826,3789894),rt1,rt1,rt141,rt364] [rt13,rt13,rt13,rt13,rt13,rt13,rt276,rt276,rt4,rt0,rt761,rt172,rt172,rt172,rt761,rt172,rt172,rt172,rt761,rt172,rt172,rt142,rt142,rt141,rt364],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt6,rt21,rt4,rt6,rt2,rt4,rt341,rt6,rt0,rt2,rt0,rt4,rt1,rt8,rt12,rt2,rt4,rt2,rt1063,rt300,rt3,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt1,rt4,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt169,rt169,rt168,rt53],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt4,rt2,rt0,rt1,rt0,rt107,rt0,rt874,rt1,rt0,rt2,rt3,rt1,rt10,rt0,rt0,rt0,rt0,rt0,(97282633,2796746),rt300,rt10,rt0,rt366,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt1,(232275972,1095459),rt301,rt18,rt18,rt18,rt301,rt18,rt18,rt18,rt301,rt18,rt18,rt367,rt367,rt366,rt53],
quote90 11937 103975657995 5366719435 156891593 1685396 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt2,(187002123,1393270),rt4,rt4,rt0,rt1,rt0,rt3,rt2,rt3,rt3,rt0,rt3,rt2,rt3,(104199767,2597457),(78943109,3476832),rt10,rt3,(149716649,1767383),(144529993,1835445)] [rt762,rt762,rt762,rt762,rt762,rt762,(75018430,3663118),(75018430,3663118),(248791601,1002135),(248791601,1002135),(175126438,1491690),rt414,rt414,rt414,(175126438,1491690),rt414,rt414,rt414,(175126438,1491690),rt414,rt414,(149716720,1767382),(149716720,1767382),(149716649,1767383),(144529993,1835445)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt8,rt0,rt0,rt0,rt2,rt6,rt0,rt341,rt1,rt2,rt0,rt6,rt1,rt4,rt4,rt2,rt2,rt1,rt1,rt1063,rt300,rt0,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt0,rt2,rt2,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt2,rt18,rt18,rt169,rt169,rt168,rt53],
quote90 11937 104249927338 5189324572 137725620 1937975 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,rt0,(164157833,1602366),(233226010,1090090),rt6,rt1,rt2,(216615097,1183952),rt0,rt3,rt0,rt1,rt0,rt4,rt1,rt0,(98878391,2750459),(79829708,3434750),rt1,rt3,rt1064,rt1065] [rt251,rt251,rt251,rt251,rt251,rt251,rt1066,rt1066,rt4,rt1,rt888,rt173,rt173,rt173,rt0,rt173,rt173,rt173,rt888,rt173,rt173,rt1067,rt1067,rt1064,rt1065],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt2,rt6,rt2,rt2,rt12,rt8,rt2,rt0,rt2,rt6,rt1,rt8,rt4,rt6,rt8,rt0,rt1,(99648250,2728128),rt300,rt0,rt2,rt682,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt12,rt6,rt6,rt18,rt18,rt18,rt4,rt18,rt18,rt18,rt6,rt18,rt18,rt370,rt370,rt682,rt53],
quote90 11937 105046988706 5100602079 168698627 1550480 0 0 0 0 0 0 [rt2,rt4,rt4,rt6,rt0,rt0,rt0,rt21,rt0,rt2,rt2,rt0,rt8,rt1,rt8,rt0,rt8,rt4,rt6,(107477955,2519246),(81701135,3354555),rt1,rt3,(150606892,1757210),(144824647,1831005)] [rt763,rt763,rt763,rt763,rt763,rt763,(81136801,3377585),(81136801,3377585),rt0,rt4,rt4,rt415,rt415,rt415,rt0,rt415,rt415,rt415,rt0,rt415,rt415,rt2,(150606963,1757209),(150606892,1757210),(144824647,1831005)],
quote90 11937 113649261891 2271630486 170456489 1530393 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt2,rt1,rt1,(156142913,1693951),rt0,rt0,rt3,rt1,rt0,rt2,rt0,rt3,rt4,rt0,rt0,(114495040,2351831),(93632251,2908653),rt3,rt3,(152512490,1735435),(146099308,1811798)] [rt764,rt764,rt764,rt764,rt764,rt764,(107604646,2516223),(107604646,2516223),rt2,rt0,(207712653,1234256),rt416,rt416,rt416,rt1,rt416,rt416,rt416,rt1,rt416,rt416,(152512561,1735435),(152512561,1735435),(152512490,1735435),(146099308,1811798)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt0,rt4,rt6,rt50,rt1,rt875,rt8,rt0,rt6,rt0,rt4,rt1,rt0,rt8,rt2,rt2,rt1,(98180015,2770716),rt300,rt1,(252724546,984295),rt298,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt6,rt8,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt301,rt18,rt18,rt373,rt373,rt298,rt53],
quote90 11937 104451221824 5705863905 140388088 1897856 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt4,rt2,rt1,(117112637,2298391),rt10,rt1,rt1,rt3,rt0,rt10,rt3,rt3,rt1,rt0,rt2,(99617618,2729016),(80480409,3404373),rt3,rt1,(148472295,1781602),(144694230,1832970)] [rt765,rt765,rt765,rt765,rt765,rt765,(78428758,3501246),(78428758,3501246),rt1,rt1,(178536766,1463427),rt417,rt417,rt417,(178536766,1463427),rt417,rt417,rt417,(178536766,1463427),rt417,rt417,(148472366,1781601),(148472366,1781601),(148472295,1781602),(144694230,1832970)],
quote90 11937 105142503431 3276270594 147387002 1794003 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,(238242074,1061746),rt0,rt1,(122210612,2200448),rt2,rt0,rt1,rt1,rt4,rt1,rt1,rt3,rt3,rt2,rt4,(101560846,2672650),(81858813,3348120),rt3,(254291452,978785),(149000009,1775572),(144841492,1830751)] [rt766,rt766,rt766,rt766,rt766,rt766,(81486592,3363310),(81486592,3363310),rt1,rt0,(181594600,1438085),rt418,rt418,rt418,(181594600,1438085),rt418,rt418,rt418,(181594600,1438085),rt418,rt418,(149000080,1775571),(149000080,1775571),(149000009,1775572),(144841492,1830751)],
quote90 11937 103918655913 2254174774 129989013 2054553 0 0 0 0 0 0 [rt3,(247398526,1010007),rt1,rt1,(210119298,1220657),(154936422,1707738),(221814514,1154572),(109538003,2470097),rt3,rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt2,(96730345,2812766),(78432359,3501075),rt10,rt1,(147688212,1790561),(144475427,1836267)] [rt248,rt248,rt248,rt248,rt248,rt248,rt1033,rt1033,(230957307,1102910),(230957307,1102910),(173993397,1501081),rt419,rt419,rt419,(173993397,1501081),rt419,rt419,rt419,(173993397,1501081),rt419,rt419,(147688282,1790561),(147688282,1790561),(147688212,1790561),(144475427,1836267)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt1,rt4,rt0,rt2,rt0,rt0,rt0,(125516748,2136930),rt0,rt0,(225252402,1135146),rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt0,(102821067,2636095),(82752735,3311639),rt10,rt1,rt971,(144936994,1829312)] [rt45,rt45,rt45,rt45,rt45,rt45,rt1035,rt1035,rt4,rt0,(183577665,1421650),rt420,rt420,rt420,(183577665,1421650),rt420,rt420,rt420,(183577665,1421650),rt420,rt420,rt972,rt972,rt971,(144936994,1829312)]]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18904986358182664,37375982069119984,32731978028923504,44960649054059424,27564650070585900,41285336209160160,39492332739224352,46970694191997184⟩,⟨18904986052851308,33977801849675064,28307340388955080,39916303998720560,24703868003121332,37180895694792544,33241358418624908,42254533923237832⟩,⟨18278167862425920,25461001970472412,24988861877701708,32317473916978312,22643368378923100,30333702158065508,28411847768973396,34771851100475640⟩,⟨12218645253176542,24717513504980544,24988859749709388,31558896156850340,21156598822380600,29537683024863712,28411845640981076,34113532838169928⟩,⟨9813700389607882,23127635590846176,23827928854310404,30032671358518416,19412861448627612,27926291841739224,27318713395646344,32644498191199932⟩,⟨8949413448383539,23127635303352468,21025082873876192,28651663917490264,18322047404427116,27380989707553128,25202035918195172,31354357461504552⟩,⟨7512634452780041,20489085041772988,21025080625665316,27232365197037304,17287629455744200,25294665449657980,24880729589652064,29980412508156304⟩,⟨7512633916685149,20489084505678096,19336024317959764,26389454641534372,16473046002735630,24894199879572672,23548627601913784,29144257010731220⟩,⟨2534196616873443,19501344268430164,17646965968274086,25372446703538312,12901228106180266,23761832067052556,21531165458701504,27853535012577720⟩,⟨2534196046325795,17589552413200068,17646965397726438,24501969430425684,12901227535632618,22538101472744648,21531164888153856,27141154773987684⟩,⟨2534195829700035,17589552196574308,17646965181100678,24501969213799924,12901227319006858,22538101256118888,21531164671528096,27141154557361924⟩,⟨2199068099607924,15725553358586508,17646962845678266,23653252093376652,12827239727492086,21344962147530224,21531162336105684,26446582045598180⟩,⟨2199067977293500,15725553236272084,15072313599018784,22331968848597204,12039967632741796,20928709522331080,19709531049639348,25354508748296488⟩,⟨2199067777015442,10049199460354806,9923015150050612,15690845303290370,8103607570284419,14448701032919330,13954229349581606,18721415302464232⟩,⟨1725210866,4749437956666627,4781363285202469,9530799516658230,5582570499093670,10382489919135416,10363932059085272,15163851479127020⟩]
private theorem credit : claim92 p_15_3_0_0_0 mn introIndices startCap (flat92 48166741013777888) qs92 = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg 48166741013777888 ≤ 94695200018983061 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 vx1 94695200018983061 := approve _ lg mn tickets _ success 48166741013777888 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_3_0_0_0 94695200018983061 ≤ 98474601329856130 := by decide +kernel
end p_15_3_0_0_0_v
namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2135167147219,16653372688,23365251603,0],
![0,137903715356,0,0],
![231986807755,0,0,0],
![0,0,0,810200337],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,190021972198,0],
![29759547160847,918345402733,0,1145756352],
![0,312794954731,0,0],
![37063640078054,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543510616,104553439000,16762255521,553441262]
  | some i => match i.val with
    | 1 => ![339162335894,51041102788,8669967154,546762948]
    | 3 => ![738978220801,59395480719,13236652830,259662526]
    | 4 => ![598187407801,55423529064,11628541749,306567903]
    | 5 => ![1347123775873,103893625804,15386824367,569158557]
    | 7 => ![1347123775873,103893625804,15573434571,567027027]
    | 9 => ![1367111894873,103961244877,18847801126,554701309]
    | 10 => ![1347123775873,103893625804,15386824367,569158557]
    | 12 => ![1416210912873,104250709088,16251632016,559277147]
    | 13 => ![1347123775873,103893625804,16578821871,562667773]
    | 15 => ![1683014146100,107321014561,22175121266,509481977]
    | 16 => ![2345706809873,122528562568,26792609496,438826922]
    | 17 => ![1347123775873,103893625804,15954821941,562668502]
    | 18 => ![1483116559488,104686774224,16940130291,551409892]
    | 23 => ![1613989640873,106198081288,18434957256,534327917]
    | 24 => ![1386857459873,104077607736,15840661451,563972147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt924,(174978671,1492915),rt591,rt592,rt593,rt864,rt865,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt2,rt2,rt1,rt1020,rt1021,rt1,rt481,rt89,rt85] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt1062,rt1062,rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt97,rt97,rt89,rt85],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt975,rt4,rt926,rt594,(136268633,1959930),rt869,rt870,rt1,rt0,(202382980,1265800),rt4,rt2,rt2,rt0,rt3,rt0,rt2,rt0,(92381848,2951988),(75347809,3647484),rt1,rt976,rt360,rt361] [rt59,rt59,rt59,rt59,rt59,rt59,rt275,rt275,rt0,rt0,rt760,rt171,rt171,rt171,rt760,rt171,rt171,rt171,rt760,rt171,rt171,rt363,rt363,rt360,rt361],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt0,rt1,rt0,rt871,rt596,(178611738,1462806),rt872,rt0,rt0,(194093748,1334498),rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt4,(88598058,3083123),(72663826,3789894),rt3,rt882,rt141,rt364] [rt13,rt13,rt13,rt13,rt13,rt13,rt276,rt276,rt1,rt4,rt761,rt172,rt172,rt172,rt761,rt172,rt172,rt172,rt761,rt172,rt172,rt142,rt142,rt141,rt364],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt4,rt6,rt8,rt12,rt4,rt977,rt0,rt8,rt4,rt0,rt1,rt2,rt12,rt1,rt4,rt2,rt8,rt6,rt4,rt1063,rt300,rt1,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt0,rt2,rt4,rt18,rt18,rt18,rt301,rt18,rt18,rt18,rt0,rt18,rt18,rt169,rt169,rt168,rt53],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt0,rt107,rt0,rt874,rt1,rt1,rt1,rt3,rt0,rt3,rt0,rt0,rt0,rt0,rt1,(97282633,2796746),rt300,rt10,rt1,rt366,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt1,rt1,rt0,rt18,rt18,rt18,rt301,rt18,rt18,rt18,rt301,rt18,rt18,rt367,rt367,rt366,rt53],
quote90 11937 103960374742 5367276768 159727056 1652996 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt0,(190381766,1365261),rt2,(131199046,2036320),rt1,rt1,rt0,rt3,rt0,rt3,rt1,rt0,rt1,rt1,rt10,(104987025,2578675),(78893704,3479177),rt1,(255879376,973202),(149930441,1764940),(144524715,1835524)] [rt767,rt767,rt767,rt767,rt767,rt767,(74908831,3668320),(74908831,3668320),rt3,rt3,rt0,rt421,rt421,rt421,(175016839,1492599),rt421,rt421,rt421,(175016839,1492599),rt421,rt421,(149930512,1764939),(149930512,1764939),(149930441,1764940),(144524715,1835524)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt4,rt2,rt2,rt0,rt0,rt2,rt1,rt341,rt2,rt4,rt4,rt12,rt2,rt2,rt1,rt1,rt2,rt1,rt0,rt1063,rt300,rt0,rt3,rt168,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt0,rt1,rt301,rt18,rt18,rt18,rt301,rt18,rt18,rt18,rt4,rt18,rt18,rt169,rt169,rt168,rt53],
quote90 11937 104249927338 5189324572 137725620 1937975 0 0 0 0 0 0 [rt0,rt0,rt1,(246236789,1016571),rt0,(164157833,1602366),rt2,rt6,rt0,rt1,(216615097,1183952),rt1,rt3,rt4,rt2,rt0,rt0,rt3,rt4,(98878391,2750459),(79829708,3434750),rt10,rt3,rt1064,rt1065] [rt251,rt251,rt251,rt251,rt251,rt251,rt1066,rt1066,rt0,rt1,rt888,rt173,rt173,rt173,rt888,rt173,rt173,rt173,rt888,rt173,rt173,rt1067,rt1067,rt1064,rt1065],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt8,rt12,rt8,rt115,rt4,(117193001,2296847),rt6,rt1,rt8,rt12,rt0,rt8,rt0,rt4,rt4,rt1,rt0,(99648250,2728128),rt300,rt2,rt2,rt682,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt6,rt4,rt8,rt18,rt18,rt18,rt6,rt18,rt18,rt18,rt12,rt18,rt18,rt370,rt370,rt682,rt53],
quote90 11937 107320075760 5013005463 187924686 1385624 0 0 0 0 0 0 [rt6,rt6,rt4,rt4,rt4,rt0,rt2,rt8,rt0,rt2,rt1,rt2,rt6,rt2,rt4,rt0,rt6,rt4,rt8,(112816014,2391890),(84915939,3223359),rt0,(259507861,960445),(152056524,1740646),(145168100,1825830)] [rt768,rt768,rt768,rt768,rt768,rt768,(88268484,3094546),(88268484,3094546),rt0,rt2,rt2,rt422,rt422,rt422,(188376492,1381880),rt422,rt422,rt422,rt2,rt422,rt422,(151056051,1752078),(152056595,1740645),(152056524,1740646),(145168100,1825830)],
quote90 11937 122527773529 1742068677 227055936 1124955 0 0 0 0 0 0 [rt3,rt2,rt10,rt1,rt2,rt0,rt0,(180241070,1449303),rt1,rt0,rt1,rt0,rt0,rt4,rt0,rt3,rt2,rt1,rt0,(123680691,2172205),(97549240,2789012),rt3,rt3,rt978,rt979] [rt237,rt237,rt237,rt237,rt237,rt237,(116294047,2314117),(116294047,2314117),rt1,rt0,(216402055,1185156),rt423,rt423,rt423,(216402055,1185156),rt423,rt423,rt423,(216402055,1185156),rt423,rt423,rt980,rt980,rt978,rt979],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt0,rt2,rt4,rt2,rt0,rt875,rt4,rt4,rt2,rt0,rt2,rt2,rt2,rt2,rt1,rt2,rt1,(98180015,2770716),rt300,rt4,(252724546,984295),rt298,rt53] [rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt6,rt6,rt301,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt373,rt373,rt298,rt53],
quote90 11937 104685979166 5698070000 143560354 1850056 0 0 0 0 0 0 [rt4,rt4,rt2,rt1,rt2,(171112363,1524957),rt1,(119423300,2253998),rt3,rt3,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt0,rt0,(100498388,2703468),(81105172,3378876),rt10,rt3,rt981,rt982] [rt238,rt238,rt238,rt238,rt238,rt238,(79814725,3435461),(79814725,3435461),(239954038,1052073),(239954038,1052073),rt0,rt424,rt424,rt424,(179922733,1451941),rt424,rt424,rt424,(179922733,1451941),rt424,rt424,rt983,rt983,rt981,rt982],
quote90 11937 106197291501 3218133934 156228379 1692975 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,(252533615,984966),rt2,rt0,(128650627,2076722),rt1,rt4,(227869352,1120359),rt1,rt1,rt3,rt2,rt1,rt1,rt0,rt0,(104015628,2601851),(83600081,3277059),rt3,rt3,rt984,rt985] [rt239,rt239,rt239,rt239,rt239,rt239,(85349401,3205669),(85349401,3205669),rt4,rt1,(185457409,1406072),rt425,rt425,rt425,(185457409,1406072),rt425,rt425,rt425,rt0,rt425,rt425,rt986,rt986,rt984,rt985],
quote90 11937 104076820954 2243870134 134242818 1990455 0 0 0 0 0 0 [rt1,rt3,(310601133,780804),(240009960,1051757),rt1,(160006614,1649802),(228088876,1119118),(112636453,2396174),rt3,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt1,rt1,(97911401,2778507),(79270127,3461310),rt3,rt1,rt987,rt988] [rt240,rt240,rt240,rt240,rt240,rt240,(75743882,3628684),(75743882,3628684),rt1,(233777245,1086975),(175851890,1485678),rt426,rt426,rt426,(175851890,1485678),rt426,rt426,rt426,(175851890,1485678),rt426,rt426,rt989,rt989,rt987,rt988],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,(169315647,1543429),rt0,(118325307,2275093),rt0,rt2,(219247177,1169079),rt2,rt0,rt2,rt0,rt0,rt2,rt0,rt1,(100079859,2715608),(80808294,3390992),rt3,rt1,rt295,rt684] [rt41,rt41,rt41,rt41,rt41,rt41,rt604,rt604,rt1,rt4,(179264141,1457399),rt427,rt427,rt427,(179264141,1457399),rt427,rt427,rt427,(179264141,1457399),rt427,rt427,rt296,rt296,rt295,rt684]]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16967062553338216,35438058264275544,30794054224079056,43022725249214976,25626726265741452,39347412404315712,37554408934379904,45032770387152752⟩,⟨16967062248347900,32039878045171656,26369416584451668,37978380194217160,22765944198617924,35242971890289128,31303434614121504,40316610118734424⟩,⟨16340237424834076,23523078931925712,23050938073288932,30379550112565536,20705444574510328,28395778353652736,26473923964560632,32833927296062884⟩,⟨10269370625417668,22779589012482792,23050935257211640,29620971664352592,19218674329882868,27599758532365968,26473921148483340,32175608345672200⟩,⟨7867827896417514,21188265121712012,21888970309672460,28094613393906528,17474934734467970,25988217805643396,25380786681486696,30706558084137000⟩,⟨7015609273904145,21188264672851072,19084741378160532,26713343290606684,16383217599464932,25442768188153892,23263834654010480,29416350228557948⟩,⟨5561993921425401,18550749555415120,19084738364115968,25293667723349044,15349427425725820,23356329963300108,22942362926438996,28042318141503976⟩,⟨5561993385368809,18550749019358528,17394394772723056,24450802416300712,14533807430977528,22955864393253100,21610007896120744,27206088527599300⟩,⟨596028134251532,16941958009272480,15157327195719390,23278219488547468,10963059623558352,21823476678533604,19591998509883256,25915240714131520⟩,⟨596024264920112,15100159224445742,15157323326387970,22363185501714292,10963055754226932,20599763845261312,19591994640551836,25202758849955228⟩,⟨596023730218448,15100158689744078,15157322791686306,22363184967012628,10963055219525268,20599763310559648,19591994105850172,25202758315253564⟩,⟨260670586231435,13304405040445594,15157319184995758,21471026995757868,10888842214115592,19406643464026748,19591990499159624,24508088663589264⟩,⟨260666560192023,13304401014406182,12674540392495624,20109919310499744,10101566215640318,18954621776981328,17736504620690608,23395034551663036⟩,⟨260666129857892,7964031043035095,7708990429240054,13425046750238480,6165205923126869,12383612880785978,11893113468697840,16637413061985332⟩,⟨521746360,4508774787611405,3919241264790798,8428015530655843,4590661831282596,9146638607548662,8509902574327034,13065879350593102⟩]
private theorem credit : claim92 p_15_3_1_0_0 mn introIndices startCap (flat92 46228817207908328) qs92 = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg 46228817207908328 ≤ 92741897640579589 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 vx1 92741897640579589 := approve _ lg mn tickets _ success 46228817207908328 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_3_1_0_0 92741897640579589 ≤ 96339471996397290 := by decide +kernel
end p_15_3_1_0_0_v
namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![356018980813,100238645344,168079013,587947141],
![0,0,0,567688542],
![1359625491238,0,25681312898,0],
vx0,
![1249854062849,0,0,0],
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
![29516161903902,911446100227,190021972198,1148351728],
vx0,
![37307025334999,305068426763,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1239853680248,96802541732,18680725799,459172755]
  | some i => match i.val with
    | 1 => ![339162335893,51041126173,8669967154,546762936]
    | 3 => ![693581342800,59423138920,14009949175,259446018]
    | 4 => ![554279377459,53828834459,11911107564,328445965]
    | 5 => ![1021234710199,91976459540,15386820602,562667710]
    | 7 => ![1082221329199,91976459540,15573434277,562667710]
    | 9 => ![1073996097199,92932261430,16181771191,534542108]
    | 10 => ![1063100521000,91976459540,15386820602,562667710]
    | 12 => ![1077617222199,93000477330,16236327091,532651392]
    | 13 => ![1152087043012,92055277939,16578821642,558854950]
    | 15 => ![1325824712675,95237675144,17755784026,485074306]
    | 16 => ![1813351895204,101112976298,20821713523,434707110]
    | 17 => ![1124792993199,92781879088,16061493116,538710690]
    | 18 => ![1266274152199,93065369538,16288223077,530852880]
    | 23 => ![1208089928980,95963182580,18202145501,472126942]
    | 24 => ![1066554992199,92401275400,15757091435,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt4,rt916,rt855,rt856,rt857,(112678790,2395164),(55643818,4987424),rt0,rt0,(178843364,1460886),rt2,rt1,rt0,rt1,rt1,rt4,rt2,rt1,rt1020,rt1021,rt3,rt481,rt89,rt85] [rt57,rt57,rt57,rt57,rt57,rt57,rt1025,rt1025,(194919145,1327657),(194919145,1327657),rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt68,rt247,rt68,rt68,rt97,rt97,rt89,rt85],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,(228809788,1115045),rt1,(214942524,1193403),rt858,rt859,(179428568,1456036),(88606671,3082825),rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt1,rt2,rt0,rt4,(94201370,2888929),(74482378,3690560),rt1,rt1,rt1037,rt1038] [rt72,rt72,rt72,rt72,rt72,rt72,rt1026,rt1026,(224919045,1137030),(224919045,1137030),(165230806,1590106),rt428,rt428,rt428,(165230806,1590106),rt428,rt428,rt428,(165230806,1590106),rt428,rt428,rt1039,rt1039,rt1037,rt1038],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt938,rt0,rt1,rt0,rt2,rt860,(153193047,1727659),(75650858,3633099),rt0,rt1,(195550274,1322427),rt2,rt1,rt1,rt2,rt3,rt0,rt1,rt1,(89262919,3060081),(71826785,3835616),rt3,(248591759,1003264),rt1040,rt1041] [rt73,rt73,rt73,rt73,rt73,rt73,rt1027,rt1027,rt0,(213127800,1203658),(159339672,1657423),rt429,rt429,rt429,(159339672,1657423),rt429,rt429,rt429,(159339672,1657423),rt429,rt429,rt1042,rt1042,rt1040,rt1041],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt4,rt12,rt8,rt6,rt6,rt939,rt2,rt1028,rt2,rt0,rt0,rt0,rt4,rt1,rt4,rt8,rt6,rt6,rt4,(97026336,2804180),(76001469,3616458),rt3,rt1,rt2,rt1043] [rt5,rt5,rt5,rt5,rt5,rt5,rt1029,rt1029,rt0,rt0,rt4,rt430,rt430,rt430,(168600740,1551598),rt430,rt430,rt430,(168600740,1551598),rt430,rt430,rt401,rt401,rt2,rt1043],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt107,rt2,(97169783,2800019),rt0,rt2,rt4,rt1,rt2,rt1,rt2,rt1,rt0,rt1,rt0,(97465427,2791444),(77164092,3561274),rt3,rt3,rt1044,rt1045] [rt5,rt5,rt5,rt5,rt5,rt5,rt1030,rt1030,(232712439,1092992),(232712439,1092992),(171179889,1524398),rt431,rt431,rt431,(171179889,1524398),rt431,rt431,rt431,(171179889,1524398),rt431,rt431,rt1046,rt1046,rt1044,rt1045],
quote90 11937 92931478621 5769466349 130975129 2039694 0 0 0 0 0 0 [rt2,rt2,rt0,rt4,rt1,(163452169,1610430),rt1,(100924947,2691095),rt0,rt3,rt0,rt3,rt0,rt3,rt10,rt2,rt3,rt2,rt3,(98896807,2749924),(77007293,3568716),rt10,rt3,(148276548,1783839),(144323180,1838561)] [rt769,rt769,rt769,rt769,rt769,rt769,(60475980,4580118),(60475980,4580118),rt2,rt0,(170832047,1527280),rt432,rt432,rt432,(170832047,1527280),rt432,rt432,rt432,(170832047,1527280),rt432,rt432,(148276619,1783838),(148276619,1783838),(148276548,1783839),(144323180,1838561)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt4,rt0,rt4,rt2,rt4,rt4,rt2,rt1028,rt1,rt12,rt2,rt6,rt3,rt0,rt2,rt0,rt0,rt0,rt0,(97026336,2804180),(76799584,3578575),rt0,rt3,rt755,rt1047] [rt5,rt5,rt5,rt5,rt5,rt5,rt1031,rt1031,rt0,rt0,rt2,rt433,rt433,rt433,(170371269,1531367),rt433,rt433,rt433,rt2,rt433,rt433,rt401,rt401,rt755,rt1047],
quote90 11937 92999692178 5616876489 131416704 2033040 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt0,rt4,rt1,(101261712,2681327),rt4,rt0,rt1,rt0,rt3,rt0,rt2,rt0,rt0,rt3,rt0,(99025174,2746201),(77076320,3565440),rt1,rt3,(148311408,1783440),(144330555,1838450)] [rt770,rt770,rt770,rt770,rt770,rt770,(60629110,4568004),(60629110,4568004),rt0,rt0,(170985177,1526011),rt434,rt434,rt434,(170985177,1526011),rt434,rt434,rt434,(170985177,1526011),rt434,rt434,(148311479,1783439),(148311479,1783439),(148311408,1783440),(144330555,1838450)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt8,rt12,rt6,rt115,rt6,(103375878,2620002),rt4,rt0,rt2,rt8,rt0,rt4,rt1,rt4,rt4,rt2,rt0,(99831044,2722825),(78495987,3498055),rt1,rt0,rt1048,rt85] [rt21,rt21,rt21,rt21,rt21,rt21,rt1032,rt1032,rt4,rt6,rt4,rt435,rt435,rt435,rt21,rt435,rt435,rt435,rt6,rt435,rt435,rt1049,rt1049,rt1048,rt85],
quote90 11937 95236886613 5478648201 150472674 1758744 0 0 0 0 0 0 [rt2,rt8,rt21,rt8,rt0,rt4,rt0,rt8,rt4,rt4,rt2,rt1,rt21,rt0,rt2,rt0,rt12,rt4,rt0,(102600367,2642497),(81808052,3350191),rt3,rt3,rt1050,rt1051] [rt249,rt249,rt249,rt249,rt249,rt249,(71125927,3873898),(71125927,3873898),rt1,rt0,rt0,rt436,rt436,rt436,rt0,rt436,rt436,rt436,rt0,rt436,rt436,rt1052,rt1052,rt1050,rt1051],
quote90 11937 101112184234 3019408693 176455128 1480679 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt3,rt0,rt1,(129566568,2060918),rt3,rt1,(240572670,1048577),rt0,rt1,rt1,rt2,rt10,rt1,rt0,rt0,(109814319,2463505),(91102073,2996342),rt1,rt1,(151241367,1749960),(145828996,1815871)] [rt771,rt771,rt771,rt771,rt771,rt771,(91743671,2974106),(91743671,2974106),rt3,rt3,(202099737,1268147),rt437,rt437,rt437,(202099737,1268147),rt437,rt437,rt437,(202099737,1268147),rt437,rt437,(151241438,1749959),(151241438,1749959),(151241367,1749960),(145828996,1815871)],
quote90 11937 92781089910 6116545600 136114276 1962255 0 0 0 0 0 0 [rt2,rt6,rt1,rt8,rt0,(162237240,1624313),rt0,(100182491,2712631),rt2,rt2,rt6,rt2,rt1,rt1,rt2,rt4,rt1,rt1,rt0,(98613800,2758133),(77975661,3522752),rt2,(252925592,983588),rt1053,rt1054] [rt250,rt250,rt250,rt250,rt250,rt250,(62624195,4417667),(62624195,4417667),rt8,rt0,(172980262,1509477),rt438,rt438,rt438,rt0,rt438,rt438,rt438,rt2,rt438,rt438,rt1055,rt1055,rt1053,rt1054],
quote90 11937 93064580291 6083898504 138035717 1933303 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt1,(164527442,1598143),(205703728,1245608),(101582059,2672035),rt3,rt1,rt2,rt1,rt1,rt3,rt1,rt3,rt1,rt0,rt2,(99147283,2742659),(80672802,3396521),rt1,rt3,(148344568,1783061),(144714785,1832660)] [rt772,rt772,rt772,rt772,rt772,rt772,(68607502,4021049),(68607502,4021049),rt1,(236728106,1070301),(178963569,1459890),rt439,rt439,rt439,(178963569,1459890),rt439,rt439,rt439,(178963569,1459890),rt439,rt439,(148344639,1783061),(148344639,1783061),(148344568,1783061),(144714785,1832660)],
quote90 11937 95962393150 3782249910 147328037 1794677 0 0 0 0 0 0 [rt3,rt0,rt0,rt3,(249344413,999011),(183859992,1419311),rt1,(113396395,2378043),rt3,rt0,(227069742,1124877),rt1,rt1,rt0,rt4,rt1,rt1,rt4,rt0,(103650629,2612033),(79563604,3447380),rt1,(255260000,975380),rt1056,rt1057] [rt151,rt151,rt151,rt151,rt151,rt151,(66146869,4174303),(66146869,4174303),(247480479,1009544),(247480479,1009544),(176502936,1480283),rt440,rt440,rt440,(176502936,1480283),rt440,rt440,rt440,(176502936,1480283),rt440,rt440,rt1058,rt1058,rt1056,rt1057],
quote90 11937 92400483578 3004597343 130067672 2053368 0 0 0 0 0 0 [rt3,rt3,rt3,(238743756,1058912),rt1,(159162478,1659447),(199064585,1293301),(98303469,2767135),rt0,rt0,rt2,rt4,rt1,rt1,rt0,rt3,rt0,rt0,rt0,(97897561,2778909),(76865438,3575449),rt10,rt1,(148005187,1786939),(144308025,1838790)] [rt773,rt773,rt773,rt773,rt773,rt773,(60161291,4605013),(60161291,4605013),(233744221,1087162),(233744221,1087162),(170517357,1529889),rt441,rt441,rt441,(170517357,1529889),rt441,rt441,rt441,(170517357,1529889),rt441,rt441,(148005258,1786939),(148005258,1786939),(148005187,1786939),(144308025,1838790)],
quote90 11937 96801755586 4522627301 151201667 1750414 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt0,rt0,rt0,(116350595,2313031),rt2,rt1,(229536652,1110937),rt0,rt2,rt3,rt2,rt3,rt1,rt2,rt4,(104776701,2583693),(80169135,3418639),rt3,rt1,rt1059,rt1060] [rt152,rt152,rt152,rt152,rt152,rt152,(67490173,4090639),(67490173,4090639),rt1,(250169133,994351),(177846240,1469150),rt442,rt442,rt442,(177846240,1469150),rt442,rt442,rt442,(177846240,1469150),rt442,rt442,rt1061,rt1061,rt1059,rt1060]]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15907910759860058,34378906470797384,29734902430600900,41963573455736816,24567574472263296,38288260610837552,36495257140901744,43973618593674592⟩,⟨15907909505235294,30980725302059052,25310263841339064,36919227451104552,21706791455505320,34183819147176524,30244281871008892,39257457375621824⟩,⟨15907909346917268,23697649582259304,21991785682043084,29320397721319692,19696512221093584,27336625962406884,25414771573314788,31774774904817032⟩,⟨12192278706392968,22891341372536304,21991783917732684,28561820324873640,19468652667592260,26545805407328968,25414769809004388,31116457006193240⟩,⟨9617098822353864,21403271303313816,21100917454709428,27162853822784256,17796629380698626,25212689692881812,24437535949234376,29674371965682536⟩,⟨9552363389017922,21403271104358384,18804153529282884,26010937119934736,16867137072840378,24779801040566380,22620127060743508,28467137790322388⟩,⟨7441360365840544,19197832064795176,18804152472619356,24669763332275456,15983216002535156,22991153725921288,22326589578583008,27170611858930072⟩,⟨7441359539490288,19197831238444920,17383802632921746,23985771097490164,15271393873127014,22675042761143856,21187845020034684,26426311460248420⟩,⟨2198309189514995,18057635701498820,15963438533123076,23140038408235096,11949219736319292,21702002557618696,19403077402946940,25290299878391920⟩,⟨2198309055063311,16270669199499670,15963438398671392,22331407301939808,11949219601867608,20603097316541728,19403077268495256,24626950732622492⟩,⟨2198308928677635,16270669073113994,15963438272285716,22331407175554132,11949219475481932,20603097190156052,19403077142109580,24626950606236816⟩,⟨2198307265562355,14528375201639926,15963436609170436,21542990314891332,11949217812366652,19531663048081116,19403075478994300,23980183657086736⟩,⟨2198305544427607,14528373480505178,13669246664101010,20373886074881352,11226926421098252,19161047412395168,17828059148039834,23026548815223664⟩,⟨2198305391089191,9480193338845146,9080870062893232,14369399641902562,7615477917091577,13339671621370912,12744911567512166,17090142916687952⟩,⟨2978416174,4597764380851872,4153260860249247,8751022262684945,5112145476632114,9762511802729124,9265403358465188,13915769684562198⟩]
private theorem credit : claim92 p_15_3_2_0_0 mn introIndices startCap (flat92 45169670562288728) qs92 = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg 45169670562288728 ≤ 90096584488689679 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 vx1 90096584488689679 := approve _ lg mn tickets _ success 45169670562288728 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_3_2_0_0 90096584488689679 ≤ 93875985799562748 := by decide +kernel
end p_15_3_2_0_0_v
namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316281774105,31192869097,3048864158,197756172],
vx0,
![666013947592,0,12843679671,0],
![0,103307841694,0,0],
![0,0,4694703969,0],
![0,0,0,1087110725],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,171897965401,9189585157,1175134570],
![29640603678423,791268216633,174499636536,0],
![35597692051338,0,0,0],
![0,341292022256,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076832471,114304837573,18469751748,464366219]
  | some i => match i.val with
    | 1 => ![339162328557,51041128462,8669967114,546763224]
    | 3 => ![767009083291,58285707578,12759173039,270022592]
    | 4 => ![649613274802,55817115410,11628541607,332517888]
    | 5 => ![1614577605483,113674024731,15386827398,567558638]
    | 7 => ![1614577605483,113673906740,15573434329,562667710]
    | 9 => ![1663988348542,115989832198,20114662790,545773552]
    | 10 => ![1614577605483,113674024731,15386827398,567558638]
    | 12 => ![1685629664542,116288707047,20447523774,538625784]
    | 13 => ![1614577605483,113673913053,16578821740,562668564]
    | 15 => ![1832262918867,116137038089,20278682190,493614924]
    | 16 => ![2507051714537,122012884164,23892041730,382660699]
    | 17 => ![1614577605483,113673906740,15954821718,562667710]
    | 18 => ![1732101957894,114667731073,18334337496,523277022]
    | 23 => ![1840853422542,114311660032,17568284849,491240226]
    | 24 => ![1683267563535,113673664066,16041438189,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt482,(174978732,1492915),rt483,rt484,rt485,rt2,(73906013,3722043),rt2,rt3,rt866,rt1,rt1,rt3,rt1,rt0,rt0,rt1,rt0,rt867,rt868,rt1,rt605,rt137,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,(52976808,5245733),(52976808,5245733),rt1068,rt1068,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt138,rt138,rt137,rt95],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt1,rt4,rt0,(178261934,1465705),(131445639,2032604),(200774810,1279128),(99148025,2742637),rt4,rt0,rt0,rt0,rt2,rt0,rt0,rt3,rt4,rt1,rt0,(79059653,3471301),(44733687,6238729),rt3,rt0,rt1069,rt1070] [rt252,rt252,rt252,rt252,rt252,rt252,(71070640,3876918),(71070640,3876918),rt1071,rt1071,rt774,rt211,rt211,rt211,rt774,rt211,rt211,rt211,rt774,rt211,(73357205,3752020),rt1072,rt1072,rt1069,rt1070],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt1,rt2,rt294,rt199,rt2,(92168819,2959371),rt1,rt1,rt929,rt2,rt1,rt0,rt2,rt0,rt2,rt0,rt4,rt930,(42495699,6573218),rt3,(235723962,1075975),rt749,rt1073] [rt13,rt13,rt13,rt13,rt13,rt13,(66067846,4179225),(66067846,4179225),rt1074,rt1074,rt775,rt83,rt83,rt83,rt775,rt83,rt83,rt83,rt775,rt83,(69687208,3953802),rt750,rt750,rt749,rt1073],
quote90 11937 113673213661 5126230689 130396771 2048409 0 0 0 0 0 0 [rt12,rt2,rt6,rt4,rt4,rt2,rt2,(113800513,2368402),rt6,rt0,rt0,rt0,rt12,rt0,rt2,rt8,rt12,rt4,rt2,rt340,rt302,rt1,rt1,rt200,rt95] [rt5,rt5,rt5,rt5,rt5,rt5,rt1075,rt1075,rt218,rt4,rt80,rt24,rt24,rt24,rt80,rt24,rt24,rt24,rt80,rt24,rt303,rt167,rt167,rt200,rt95],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt107,rt0,(114952408,2340919),rt2,rt2,rt2,rt3,rt0,rt3,rt4,rt4,rt2,rt2,rt0,(85083911,3216504),rt302,rt10,rt1,rt1076,rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt776,rt776,rt218,rt218,rt80,rt212,rt212,rt212,rt80,rt212,rt212,rt212,rt80,rt212,rt303,rt1077,rt1077,rt1076,rt157],
quote90 11937 115989040049 4928628711 170463172 1530338 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt2,(203178349,1259878),rt0,(142984681,1858730),rt0,rt3,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt1,rt3,(95769155,2840646),(50447687,5515438),rt3,rt1,(143380699,1852763),rt1078] [rt777,rt777,rt777,rt777,rt777,rt777,(83746509,3271083),(83746509,3271083),(141679189,1878402),(141679189,1878402),(111912539,2413445),rt443,rt443,rt443,(111912539,2413445),rt443,rt443,rt443,(111912539,2413445),rt443,rt443,(143380770,1852762),(143380770,1852762),(143380699,1852763),rt1078],
quote90 11937 113673213661 5478210593 130396771 2048409 0 0 0 0 0 0 [rt4,rt0,rt2,rt0,rt2,rt6,rt2,(113800513,2368402),rt0,rt2,rt0,rt0,rt2,rt1,rt0,rt2,(236671509,1070621),rt0,rt1,rt340,rt302,rt2,rt1,rt200,rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt1075,rt1075,rt218,rt4,rt80,rt24,rt24,rt24,rt80,rt24,rt24,rt24,rt80,rt24,rt303,rt167,rt167,rt200,rt157],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt0,rt1,rt0,(145039380,1827769),rt1,rt0,rt1,rt1,rt3,rt4,rt2,rt2,rt0,rt3,rt0,(96552357,2817929),(50860250,5470834),rt3,(245064235,1023197),rt1079,rt1080] [rt253,rt253,rt253,rt253,rt253,rt253,(84661733,3233733),(84661733,3233733),rt1081,rt1081,rt778,rt174,rt174,rt174,rt778,rt174,rt174,rt174,rt778,rt174,rt174,rt1082,rt1082,rt1079,rt1080],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt8,rt4,rt4,rt4,rt4,(121158503,2220661),rt4,rt1,rt12,rt12,rt1,rt6,rt2,rt2,rt0,rt4,rt0,(87449529,3122928),rt302,rt0,rt2,(138161063,1931414),rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt776,rt776,rt8,rt8,rt80,rt551,rt551,rt551,rt8,rt551,rt551,rt551,rt80,rt551,rt303,rt1083,rt1083,(138161063,1931414),rt157],
quote90 11937 116136247636 4673261844 171853167 1518818 0 0 0 0 0 0 [rt8,rt6,rt2,rt4,rt0,rt4,rt1,rt4,rt0,rt0,rt1,rt1,rt6,rt0,rt8,rt0,rt6,rt4,rt6,(96155083,2829452),(53655608,5179248),rt3,(244880111,1024237),(143485504,1851184),rt1084] [rt254,rt254,rt254,rt254,rt254,rt254,(90862922,3004630),(90862922,3004630),rt1085,rt1085,rt779,rt552,rt552,rt552,rt779,rt552,rt552,rt552,rt779,rt552,(87987952,3104268),(143485575,1851183),(143485575,1851183),(143485504,1851184),rt1084],
quote90 11937 122012092783 1772826629 202474858 1265039 0 0 0 0 0 0 [rt3,rt0,rt1,rt2,rt0,rt2,rt0,(166301836,1577867),rt2,rt2,(229274650,1112418),rt0,rt2,rt0,rt0,rt3,rt1,rt0,rt0,(104657105,2586546),(66519509,4151094),rt1,(248820525,1001972),(145794360,1816393),(139974832,1904083)] [rt780,rt780,rt780,rt780,rt780,rt780,(119207442,2258145),(119207442,2258145),(186815902,1394813),rt0,(147566075,1791957),rt553,rt553,rt553,(147566075,1791957),rt553,rt553,rt553,(147566075,1791957),rt553,(109083012,2480952),(145794431,1816392),(145794431,1816392),(145794360,1816393),(139974832,1904083)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt0,rt2,rt8,rt4,rt1,(117306650,2294663),rt6,rt2,rt4,rt2,rt0,rt0,rt2,rt4,rt1,rt1,rt2,(85981293,3179882),rt302,rt1,(240164887,1050881),rt1086,rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt776,rt776,rt4,rt218,rt80,rt213,rt213,rt213,rt80,rt213,rt213,rt213,rt80,rt213,rt303,rt1087,rt1087,rt1086,rt157],
quote90 11937 114666918471 5366704481 155375671 1702718 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt1,(185195266,1408244),rt3,(131995020,2024326),rt1,rt10,rt2,rt3,rt0,rt3,rt3,rt0,rt1,rt2,rt1,(91580154,2979773),(51746180,5375052),rt1,(242759779,1036219),(142243111,1869904),(138396523,1927866)] [rt781,rt781,rt781,rt781,rt781,rt781,(86627070,3153527),(86627070,3153527),(145325926,1823452),(145325926,1823452),(114793100,2344720),rt554,rt554,rt554,(114793100,2344720),rt554,rt554,rt554,(114793100,2344720),rt554,(84856747,3225774),(142243182,1869903),(142243182,1869903),(142243111,1869904),(138396523,1927866)],
quote90 11937 114310851750 2770939561 148883694 1776901 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt2,rt2,(127266296,2103318),rt1,rt2,rt0,rt1,rt4,rt4,rt2,rt1,rt2,rt0,rt1,(89777676,3042241),(53819372,5163209),rt3,(241924389,1040939),(141753621,1877280),(138618013,1924528)] [rt782,rt782,rt782,rt782,rt782,rt782,(91226214,2992039),(91226214,2992039),(151148357,1751023),(151148357,1751023),(119392245,2254595),rt555,rt555,rt555,(119392245,2254595),rt555,rt555,rt555,(119392245,2254595),rt555,(88256503,3094961),rt1088,rt1088,(141753621,1877280),(138618013,1924528)],
quote90 11937 113672857950 1618676959 135944316 1964816 0 0 0 0 0 0 [rt3,rt1,rt3,rt235,rt317,rt293,rt1,(117841317,2284391),rt3,rt1,rt2,rt2,rt2,rt1,rt1,rt1,rt0,rt0,rt2,(86185096,3171564),(50815221,5475702),rt10,(240259343,1050348),rt1089,rt1090] [rt17,rt17,rt17,rt17,rt17,rt17,(84470256,3241547),(84470256,3241547),rt1091,rt1091,rt783,rt214,rt214,rt214,rt783,rt214,rt214,rt214,rt783,rt214,(83330100,3288077),rt1092,rt1092,rt1089,rt1090],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt4,rt0,rt1,rt0,rt0,rt2,(132830910,2011730),rt2,rt2,(201324702,1274571),rt2,rt2,rt2,rt0,rt2,rt1,rt2,rt0,(91898776,2968730),(55672802,4984865),rt3,rt1,(142329638,1868601),(138816024,1921545)] [rt22,rt22,rt22,rt22,rt22,rt22,(95215009,2856720),(95215009,2856720),rt2,rt6,(123503870,2175602),rt556,rt556,rt556,(123503870,2175602),rt556,rt556,rt556,(123503870,2175602),rt556,(91295877,2989625),(142329709,1868599),(142329709,1868599),(142329638,1868601),(138816024,1921545)]]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23752149751018812,42223145461956144,37579141421759664,49807812446895584,32411813463422056,46132499601996304,44339496132060496,51817857584833360⟩,⟨23752149502842072,38824965299665832,33154503838945848,44763467448711336,29551031453112096,42028059144783312,38088521868615680,47101697373228608⟩,⟨21756490389322252,29346292590072752,29836025583725692,37164637623002272,27402285053857424,35180865864089504,33259011474997404,39619014806499648⟩,⟨14619217332667700,28560678244228884,29836022342871788,36406058750012728,24929368810114456,34375711276211572,33259008234143500,38960695431332352⟩,⟨12013838002803276,26759446074157300,28452674942524608,34771880411730240,22943280484092304,32522403997073060,32056896023598648,37468838757720176⟩,⟨10517903871095960,26759445482386972,25164906962810016,33169392952445328,21701297792175496,31867521823153208,29658119441981936,36103396865936896⟩,⟨9714463504031796,23736912992355188,25164903517031940,31679765432362924,20591071301200368,29495698933330172,29312484267036792,34655922844647248⟩,⟨9714463157752700,23736912646076092,23233598169127828,30686908531082860,19684686971823892,29015799758636496,27806581539119776,33733895677922596⟩,⟨4449438101053433,22351994624925060,21302288798476180,29509105264166476,15661356312082026,27675623359484252,25548397165005820,32298635973622224⟩,⟨4449437967621157,20334805024014296,21302288665043904,28584393416290220,15661356178649750,26321902995358764,25548397031573544,31538045551895144⟩,⟨4449437852205485,20334804908598624,21302288549628232,28584393300874548,15661356063234078,26321902879943092,25548396916157872,31538045436479472⟩,⟨3865799509644547,18368043658145896,21302287029967036,27682797859630476,15591601750363836,25002024135356024,25548395396496676,30796468385730840⟩,⟨3865796499838167,18368040648339516,18396202766773576,26130335816243336,14723020796800470,24510615164274820,23482058333651272,29556621789655672⟩,⟨3865796110237547,12430527255910444,11250445869237028,18750505561414832,10380130688414928,17274235933419564,17020681705745718,22166058109883776⟩,⟨3787209252,5116564291508739,6085696392693615,11202256896993102,6891653191155770,12060224516208664,12977345796640130,18145917121693024⟩]
private theorem credit : claim92 p_15_8_8_0_0 mn introIndices startCap (flat92 53013911481589840) qs92 = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg 53013911481589840 ≤ 95873561115402234 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 vx1 95873561115402234 := approve _ lg mn tickets _ success 53013911481589840 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_8_8_0_0 95873561115402234 ≤ 99801962475025247 := by decide +kernel
end p_15_8_8_0_0_v
namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316279999311,31192982732,3048847195,197757833],
vx0,
![666015722386,103375283333,6312360562,0],
![0,0,11226040041,0],
vx0,
![0,0,0,1087109063],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,171830410128,9189579370,124368312],
![45566530759167,791335771907,174499642323,1043203406],
vx0,
![0,206529202768,0,1672],
![19671764970594,134695264216,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229542,114030155864,17927272374,480101502]
  | some i => match i.val with
    | 1 => ![339162328557,51041128461,8669967114,546763225]
    | 3 => ![767009083291,58285707578,12759173039,270022592]
    | 4 => ![649613274802,55817115410,11628541545,332517889]
    | 5 => ![1614577605483,113673906740,15386827398,567558639]
    | 7 => ![1614577605483,113673906740,15573434329,562667710]
    | 9 => ![1663988357399,115922285659,20114665254,545773552]
    | 10 => ![1614577605483,113673906740,15386827398,567558639]
    | 12 => ![1685629664542,116221151772,20447523800,538625784]
    | 13 => ![1614577605483,113673906740,16578821740,562667710]
    | 15 => ![1832262918867,116069464140,20278668165,493614924]
    | 16 => ![2507050721010,122012869346,23892032382,390221987]
    | 17 => ![1614577605483,113673906740,15954821718,562667710]
    | 18 => ![1731821624775,114608151502,18351556599,523369582]
    | 23 => ![1840853185343,114244101264,17568283489,491240226]
    | 24 => ![1683267563535,113606108792,16041438189,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt482,(174978732,1492915),rt483,rt484,rt485,(149659524,1768036),(73905908,3722049),rt0,rt1,rt866,rt3,rt2,rt1,rt1,rt3,rt0,rt2,rt0,rt867,rt868,rt1,rt1,rt137,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,(52976733,5245740),(52976733,5245740),rt1068,rt1068,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt51,rt177,rt51,rt51,rt138,rt138,rt137,rt95],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,(209889050,1221958),rt1,(197168497,1309015),(178261934,1465705),(131445639,2032604),(200774598,1279130),(99147921,2742640),rt0,rt2,(173197757,1507675),rt1,rt0,rt0,rt1,rt3,rt2,rt0,rt1,(79059653,3471301),(44733687,6238729),rt10,rt1,rt1069,rt1070] [rt252,rt252,rt252,rt252,rt252,rt252,(71070565,3876922),(71070565,3876922),rt1071,rt1071,rt774,rt211,rt211,rt211,rt774,rt211,rt211,rt211,rt774,rt211,(73357205,3752020),rt1072,rt1072,rt1069,rt1070],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt233,rt2,rt2,rt0,rt294,rt199,(186641705,1396257),(92168714,2959375),rt1,rt0,rt929,rt1,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt930,(42495699,6573218),rt3,rt0,rt749,rt1073] [rt13,rt13,rt13,rt13,rt13,rt13,(66067771,4179229),(66067771,4179229),rt1074,rt1074,rt775,rt83,rt83,rt83,rt775,rt83,rt83,rt83,rt775,rt83,(69687208,3953802),rt750,rt750,rt749,rt1073],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt12,rt6,rt4,rt4,rt322,rt0,(113800408,2368404),rt12,rt0,rt4,rt2,rt6,rt1,rt4,rt4,rt4,rt4,rt2,rt340,rt302,rt10,rt0,rt200,rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt1093,rt1093,rt218,rt218,rt80,rt24,rt24,rt24,rt80,rt24,rt24,rt24,rt80,rt24,rt303,rt167,rt167,rt200,rt157],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt1,rt107,rt1,(114952303,2340922),rt2,rt1,rt0,rt3,rt2,rt3,rt0,rt0,rt2,rt1,rt1,(85083911,3216504),rt302,rt3,rt1,rt1076,rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt784,rt784,rt218,rt218,rt80,rt212,rt212,rt212,rt80,rt212,rt212,rt212,rt80,rt212,rt303,rt1077,rt1077,rt1076,rt157],
quote90 11937 115921486830 4931092167 170463191 1530337 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt2,(203178372,1259878),rt2,(142984591,1858732),rt0,rt3,rt0,rt3,rt0,rt3,rt1,rt0,(267775704,931376),rt0,rt1,(95769160,2840646),(50447690,5515438),rt3,rt1,(143380701,1852763),rt1078] [rt785,rt785,rt785,rt785,rt785,rt785,(83746440,3271086),(83746440,3271086),(141679197,1878402),(141679197,1878402),(111912545,2413445),rt444,rt444,rt444,(111912545,2413445),rt444,rt444,rt444,(111912545,2413445),rt444,rt444,(143380772,1852762),(143380772,1852762),(143380701,1852763),rt1078],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt2,rt6,rt0,(113800408,2368404),rt4,rt0,rt0,rt2,rt1,rt1,rt0,rt2,rt0,rt0,rt0,rt340,rt302,rt1,rt969,rt200,rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt1093,rt1093,rt218,rt218,rt80,rt24,rt24,rt24,rt80,rt24,rt24,rt24,rt80,rt24,rt303,rt167,rt167,rt200,rt157],
quote90 11937 116220227920 4734407419 173284029 1506960 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt0,rt4,rt2,(145039275,1827771),rt0,rt2,(211519404,1212746),rt1,rt3,rt4,rt0,rt2,rt2,rt10,rt0,(96552357,2817929),(50860250,5470834),rt10,rt1,rt1079,rt1080] [rt253,rt253,rt253,rt253,rt253,rt253,(84661658,3233736),(84661658,3233736),rt1081,rt1081,rt778,rt174,rt174,rt174,rt778,rt174,rt174,rt174,rt778,rt174,rt174,rt1082,rt1082,rt1079,rt1080],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt21,rt21,rt2,rt2,rt2,rt8,rt8,rt1,rt4,rt6,rt1,rt8,rt0,rt8,rt6,rt0,rt1,(87449529,3122928),rt302,rt0,rt1,(141121376,1886807),rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt784,rt784,rt12,rt12,rt80,rt557,rt557,rt557,rt80,rt557,rt557,rt557,rt80,rt557,rt303,rt1083,rt1083,(141121376,1886807),rt157],
quote90 11937 116068679739 4675865668 171853048 1518819 0 0 0 0 0 0 [rt8,rt4,rt2,rt4,rt0,rt0,rt0,(143996956,1843477),rt1,rt0,rt0,rt1,rt6,rt0,rt2,rt4,rt6,rt4,rt6,(96155050,2829453),(53655608,5179248),rt1,(244880096,1024238),(143485495,1851184),rt1084] [rt254,rt254,rt254,rt254,rt254,rt254,(90862847,3004632),(90862847,3004632),rt1085,rt1085,rt779,rt558,rt558,rt558,rt779,rt558,rt558,rt558,rt779,rt558,(87987952,3104268),(143485566,1851183),(143485566,1851183),(143485495,1851184),rt1084],
quote90 11937 122012074218 1772827736 202474779 1265039 0 0 0 0 0 0 [rt10,rt4,rt2,rt1,rt1,rt2,rt0,(166301673,1577869),rt0,rt0,(229274602,1112418),rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt4,(104657083,2586547),(66519490,4151095),rt1,(248820515,1001972),(145794354,1816393),(139974830,1904083)] [rt786,rt786,rt786,rt786,rt786,rt786,(119207325,2258147),(119207325,2258147),rt0,rt0,(147566033,1791958),rt559,rt559,rt559,(147566033,1791958),rt559,rt559,rt559,(147566033,1791958),rt559,(109082981,2480953),(145794425,1816392),(145794425,1816392),(145794354,1816393),(139974830,1904083)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt8,rt0,rt8,rt2,rt50,rt0,(117306546,2294665),rt8,rt1,rt4,rt0,rt0,rt2,rt0,rt8,rt0,rt0,rt1,(85981293,3179882),rt302,rt0,rt1,rt1086,rt157] [rt5,rt5,rt5,rt5,rt5,rt5,rt784,rt784,rt218,rt218,rt80,rt213,rt213,rt213,rt80,rt213,rt213,rt213,rt80,rt213,rt303,rt1087,rt1087,rt1086,rt157],
quote90 11937 114607366524 5368681596 155521591 1701051 0 0 0 0 0 0 [rt0,rt4,rt0,rt3,rt0,rt2,rt3,(132101203,2022726),rt3,rt3,(200715447,1279620),rt3,rt0,rt3,rt3,rt3,rt0,rt1,rt1,(91620669,2978369),(51740836,5375629),rt10,(242778556,1036113),(142254114,1869739),(138395952,1927875)] [rt787,rt787,rt787,rt787,rt787,rt787,(86615140,3154014),(86615140,3154014),(145310917,1823678),(145310917,1823678),(114781245,2345003),rt560,rt560,rt560,(114781245,2345003),rt560,rt560,rt560,(114781245,2345003),rt560,(84847984,3226132),(142254185,1869737),(142254185,1869737),(142254114,1869739),(138395952,1927875)],
quote90 11937 114243295858 2774663033 148883682 1776901 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt0,rt0,rt2,(127266183,2103320),rt1,rt2,(196677956,1313081),rt0,rt0,rt1,rt1,rt3,rt2,rt0,rt2,(89777673,3042241),(53819369,5163209),rt1,(241924387,1040939),(141753620,1877280),(138618012,1924528)] [rt788,rt788,rt788,rt788,rt788,rt788,(91226133,2992042),(91226133,2992042),rt4,(151148350,1751023),(119392239,2254595),rt561,rt561,rt561,(119392239,2254595),rt561,rt561,rt561,(119392239,2254595),rt561,(88256498,3094961),rt1088,rt1088,(141753620,1877280),(138618012,1924528)],
quote90 11937 113605302677 1623078265 135944316 1964816 0 0 0 0 0 0 [rt3,(258732812,963170),rt3,rt235,rt317,rt293,rt4,(117841212,2284393),rt3,rt1,rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt0,(86185096,3171564),(50815221,5475702),rt10,rt1,rt1089,rt1090] [rt17,rt17,rt17,rt17,rt17,rt17,(84470181,3241550),(84470181,3241550),rt1091,rt1091,rt783,rt214,rt214,rt214,rt783,rt214,rt214,rt214,rt783,rt214,(83330100,3288077),rt1092,rt1092,rt1089,rt1090],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt2,rt4,rt4,(129482164,2062190),rt6,rt1,rt0,rt0,rt0,rt1,rt2,rt4,rt0,rt1,rt2,(90622353,3012967),(54587629,5087963),rt3,rt1,rt1034,(138700090,1923292)] [rt45,rt45,rt45,rt45,rt45,rt45,(92814580,2936991),(92814580,2936991),rt2,rt2,(121096536,2221852),rt562,rt562,rt562,(121096536,2221852),rt562,rt562,rt562,(121096536,2221852),rt562,(89516340,3051299),rt1036,rt1036,rt1034,(138700090,1923292)]]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22090677547573004,40561673258510336,35917669218313852,48146340243449776,30750341259976248,44471027398550504,42678023928614696,50156385381387544⟩,⟨22090677299396264,37163493096220016,31493031635500040,43101995245265520,27889559249666288,40366586941337488,36427049665169872,45440225169782800⟩,⟨20095022412915872,27684820394370788,28174553385792920,35503165425069520,25740812855924656,33519393666156720,31597539277064628,37957542608566864⟩,⟨12957754024551926,26899207733701600,28174551393379592,34744587800520540,23267901282703144,32714240326719372,31597537284651300,37299224481840144⟩,⟨10352367053311076,25097975124665100,26791204687703004,33110409585431060,21281809534600100,30860933576735008,30395425074106456,35807367856332904⟩,⟨8856435405188460,25097974965210244,23503437001369768,31507922533823008,20039827274998764,30206051774999472,27996648987957088,34441926487874888⟩,⟨8053002453099843,22075444166675616,23503434865350404,30018296408580284,18929605697045888,27834230107650600,27651015160661772,32994453766719468⟩,⟨8053002105902531,22075443819478304,21572130466621768,29025439531144888,18023221746186404,27354330932038704,26145112950188248,32072426634555736⟩,⟨2787971718733902,20690528538734596,19640824707111144,27847638999025212,13999889929762490,26014157273293792,23886931398289876,30637169654243896⟩,⟨2787971586058978,18673338905214528,19640824574436220,26922927396838844,13999889797087566,24660436876559004,23886931265614952,29876579295545984⟩,⟨2787971465482534,18673338784638084,19640824453859776,26922927276262400,13999889676511122,24660436755982560,23886931145038508,29876579174969540⟩,⟨2204333248134615,16706577501652868,19640822934198580,26021332073827544,13930135488853902,23340557978862996,23886929625377312,29135002184935932⟩,⟨2204332316775163,16706576570293416,16734740388495134,24468872047105648,13061556613737466,22849151086228720,21820594662663800,27895157700308124⟩,⟨2204332121482115,10769063329175866,9588981552190480,17089042187490554,8718666699659496,15612772006684984,15359218334485772,20504594477346016⟩,⟨16798629992,4922497257475488,5373628078824259,10296108537669754,6137878487713822,11110842143858006,11511489767908090,16484453424052272⟩]
private theorem credit : claim92 p_15_9_8_0_0 mn introIndices startCap (flat92 51352439283444128) qs92 = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg 51352439283444128 ≤ 94211494243043540 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 vx1 94211494243043540 := approve _ lg mn tickets _ success 51352439283444128 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_15_9_8_0_0 94211494243043540 ≤ 97990895553916609 := by decide +kernel
end p_15_9_8_0_0_v
namespace p_16_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![3962463918031,33922564109,29388748047,0],
![0,12623369867,13770739551,0],
![1727505907912,151592600018,0,0],
vx23,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,629106094682,123924071357,2620182893],
![9577906563768,0,0,0],
![0,575907666187,6527458992,0],
![29799712010230,0,30962005389,0],
![22461283544191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852259,128838233082,18721401214,458202164]
  | some i => match i.val with
    | 1 => ![339162336179,51041092931,8669967171,546762873]
    | 3 => ![803086279161,56926898139,12144633249,290033651]
    | 4 => ![1454303354800,53771267400,19235937716,329658229]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![2235692552400,131172696206,22896174898,526100280]
    | 10 => vx10
    | 12 => ![2293299151320,142743318038,17454598477,511432368]
    | 13 => ![2094334906200,131217734240,16578821825,562667710]
    | 15 => ![2454535936498,133051683282,20667996725,477028172]
    | 16 => ![3350924657259,155057425526,24618835860,344581365]
    | 17 => ![2094334906200,131217734240,15954821594,562667710]
    | 18 => ![2342996314620,133877875278,17829210721,500798114]
    | 23 => ![2454321341259,143748413670,18039293013,477073918]
    | 24 => ![2454321341259,143748413670,18039293013,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt954,rt0,rt619,rt620,rt621,rt2,(94017022,2895318),rt10,rt3,rt3,rt3,rt0,rt3,rt1,rt0,rt4,rt3,rt0,rt622,rt623,(288016224,860211),(196529113,1314314),rt789,rt445] [rt19,rt19,rt19,rt19,rt19,rt19,rt624,rt624,rt3,rt3,rt3,rt42,rt42,rt42,rt3,rt42,rt42,rt42,rt1,rt42,rt625,rt219,rt219,rt789,rt445],
quote90 11937 56926111571 8129025190 238130002 1062380 184009540 1418071 155700362 1699008 107474576 2519327 [rt1,(207085052,1237803),rt2,(194534439,1330845),rt0,(129689600,2059064),rt1,(115465579,2330034),rt1,rt2,rt3,rt0,rt2,rt2,rt1,rt1,rt1,rt1,rt0,(145564471,1819857),(157554784,1677818),(293505428,840912),(201775459,1270835),(141830586,1876120),(142777180,1861857)] [rt139,rt139,rt139,rt139,rt139,rt139,rt626,rt626,rt3,rt3,rt3,rt111,rt111,rt111,rt3,rt111,rt111,rt111,rt1,rt111,(126623161,2115674),(118714914,2267608),(119604506,2250517),(141830586,1876120),(142777180,1861857)],
quote90 11937 53770483330 8066898768 215122537 1192386 215122537 1192386 170456489 1530393 93382026 2917325 [rt3,rt1,rt4,rt0,rt2,rt876,rt2,(159239064,1658572),rt2,rt1,rt3,rt4,rt3,rt1,rt0,rt0,rt1,rt1,rt1,rt627,(169969322,1535960),rt3,(209139834,1226192),(143769251,1846908),(144103488,1841872)] [rt158,rt158,rt158,rt158,rt158,rt158,rt790,rt790,rt1,rt3,rt0,rt103,rt103,rt103,rt3,rt103,rt103,rt103,rt0,rt103,rt103,(123246099,2180554),(123969816,2166650),(143769251,1846908),(144103488,1841872)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt4,rt1,rt21,rt8,rt4,rt50,rt1,rt161,rt8,rt0,rt0,rt2,rt6,rt2,rt4,rt4,rt6,rt4,rt6,rt96,rt92,rt1094,rt791,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt2,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt0,rt7,rt7,rt889,rt304,rt126,rt127],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt4,rt0,rt4,rt50,rt0,rt161,rt4,rt1,rt3,rt3,rt2,rt3,rt0,rt0,rt3,rt0,rt1,rt96,rt92,rt1094,rt791,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,(284504001,872560),rt3,rt140,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt889,rt304,rt126,rt127],
quote90 11937 131171807461 4374960348 194035310 1334982 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt2,rt0,rt0,(177545199,1471645),rt1,rt3,rt3,rt1,rt1,rt1,rt3,rt0,rt3,rt0,rt1,rt1095,rt1096,rt3,(207397351,1236038),rt1097,rt1098] [rt104,rt104,rt104,rt104,rt104,rt104,rt446,rt446,rt3,rt3,rt305,rt69,rt69,rt69,rt305,rt69,rt69,rt69,rt3,rt69,rt69,(117362524,2293590),(122936941,2186494),rt1097,rt1098],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt2,rt50,rt0,rt161,rt2,rt4,rt2,rt8,rt1,rt4,rt0,rt1,rt0,rt2,rt0,rt96,rt92,rt2,rt1,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt0,rt3,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt889,rt304,rt126,rt127],
quote90 11937 142742527989 3726458689 147920254 1787910 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt877,rt1,(143955220,1844106),rt1,rt0,rt0,rt2,rt1,rt4,rt0,rt0,rt4,rt1,rt1,rt878,rt879,rt3,(208048804,1232357),rt1099,rt1100] [rt74,rt74,rt74,rt74,rt74,rt74,rt285,rt285,rt3,rt3,rt197,rt52,rt52,rt52,rt197,rt52,rt52,rt52,rt197,rt52,rt52,(121664001,2210949),(123323097,2179075),rt1099,rt1100],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt12,rt6,rt4,rt115,rt4,rt908,rt6,rt2,rt0,rt6,rt1,rt4,rt2,rt6,rt1,rt0,rt2,rt629,rt2,rt0,rt0,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt0,rt0,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt0,rt7,rt7,rt889,rt304,rt126,rt127],
quote90 11937 133050787888 4021436176 175152444 1491475 0 0 0 0 0 0 [rt4,rt6,rt4,rt4,rt0,rt0,rt0,(163791012,1606558),rt0,rt2,rt2,rt1,rt2,rt0,rt4,rt0,rt4,rt2,rt12,rt630,rt0,rt3,(209872172,1222054),rt1101,rt445] [rt39,rt39,rt39,rt39,rt39,rt39,rt184,rt184,rt0,rt0,rt2,rt28,rt28,rt28,rt1,rt28,rt28,rt28,rt2,rt28,rt28,(118061045,2280170),(124403917,2158310),rt1101,rt445],
quote90 1718 155056507290 5765707 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt2,rt1,rt1,rt572,rt1,rt909,rt0,rt2,rt1,rt4,rt1,rt0,rt0,rt0,rt0,rt3,rt4,rt631,rt632,(312114526,775483),(220009104,1164774),rt1102,rt1103] [rt40,rt40,rt40,rt40,rt40,rt40,rt185,rt185,rt3,rt3,rt3,rt43,rt43,rt43,rt3,rt43,rt43,rt43,rt348,rt43,rt633,(126241789,2123001),(130412689,2048169),rt1102,rt1103],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt2,rt4,rt1,rt8,rt12,rt2,rt3,rt161,rt8,rt2,rt2,rt0,rt0,rt0,rt0,rt12,rt0,rt2,rt1,rt96,rt92,rt0,rt791,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt1,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt1,rt7,rt7,rt889,rt304,rt126,rt127],
quote90 11937 133876990744 4728933287 151094935 1751633 0 0 0 0 0 0 [rt0,rt3,rt3,rt0,rt0,rt634,rt1,(146267642,1809261),rt3,rt1,rt3,rt2,rt4,rt3,rt3,rt3,rt3,rt0,rt2,rt635,rt636,(301388420,813195),(208610810,1229181),rt1104,rt1105] [rt60,rt60,rt60,rt60,rt60,rt60,rt228,rt228,rt3,rt3,rt198,rt29,rt29,rt29,rt198,rt29,rt29,rt29,rt3,rt29,rt29,(118368191,2274269),(123656232,2172675),rt1104,rt1105],
quote90 11937 143747508052 1148482011 152875292 1731290 0 0 0 0 0 0 [rt1,rt3,rt2,rt0,rt574,rt336,rt0,rt186,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt2,rt2,rt3,rt0,rt637,rt229,(301720304,812029),(209869745,1222068),rt447,rt448] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt1,rt3,rt3,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt132,rt44,rt230,(122037608,2203772),rt1106,rt447,rt448],
quote90 0 143747508052 0 152875292 1731290 0 0 0 0 0 0 [rt3,rt1,rt3,(273322565,911873),rt1,rt336,rt3,rt186,rt1,rt2,rt1,rt2,rt2,rt2,rt2,rt4,rt4,rt2,rt2,rt637,rt229,(301720304,812029),rt1,rt447,rt448] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt3,rt3,rt3,rt44,rt44,rt44,rt132,rt44,rt44,rt44,rt132,rt44,rt230,(122037608,2203772),rt1106,rt447,rt448],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt0,rt913,rt0,rt914,rt0,rt4,rt3,rt1,rt3,rt1,rt2,rt0,rt4,rt3,rt3,(159404764,1656679),(172989644,1509399),rt3,(210931507,1216068),(144240907,1839801),(144426164,1837009)] [rt58,rt58,rt58,rt58,rt58,rt58,rt337,rt337,rt1,(303237531,806694),rt1,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,(139027804,1918354),rt219,(125031849,2146246),(144240907,1839801),(144426164,1837009)]]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180868891662696,51651864602600032,47007860562403536,59236531587539456,41840532604065936,55561218742640200,53768215272704376,61246576725477232⟩,⟨33180868099377632,48253683896201384,42583222435481400,54192186045246888,38979750049647648,51456777741318864,47517240465151240,56530415969764168⟩,⟨19492243255640724,36624562587991656,39264744027634120,46593356066910720,33443774632712180,43610323493264352,42687729918905824,49047733250408064⟩,⟨19492241145683084,34851215143632776,39264741917676480,45834778324817432,32055906060376028,42557994395986400,42687727808948184,48389415006137040⟩,⟨16558082608539190,32745618259814556,37467239598379744,43898918086003688,29304746217007604,40372662853410976,41287119094494848,46754061213767072⟩,⟨16072714862027112,32258992089786156,33285399220323868,41668249140678096,27856252735957512,39505944260414528,38253676866343064,45044872172866040⟩,⟨13905001531368664,29246745455902512,33285397003265340,40108209830818216,26949824528596644,36715549763886624,37871499445744600,43498512428894424⟩,⟨13905001275394880,29246745199928728,30862847313304468,38750526527979968,25862755689520524,36093149148914168,36036002949142144,42325632230476768⟩,⟨8243860902706888,26974044605968676,28440295346310448,37195539667628176,20971332218310728,34396366149189188,33354431156626292,40540851051348656⟩,⟨8243860724200028,24863601193291472,28440295167803588,36209033086719320,20971332039803868,32883686091146728,33354430978119432,39731113419915328⟩,⟨8243860503200172,24863600972291616,28440294946803732,36209032865719464,20971331818804012,32883685870146872,33354430757119576,39731113198915472⟩,⟨7161520184324758,22805916553146724,28440292680974924,35247186857548704,20856246116458040,31408820721770852,33354428491290768,38941616916483368⟩,⟨7161510783711242,22805907152533208,24893821197586384,33016464684128824,19841812572723540,30771559160518512,30798976287665472,37351881551772112⟩,⟨7161510537161230,13521261397222444,17800896785486314,24374843076178496,14769691610568610,22338328782791584,22970025047277740,28541980981715180⟩,⟨9302941712,5743979490835736,8663404841793464,14407375029687486,9134928124236176,14931617777847448,17798323663087928,23595013316699200⟩]
private theorem credit : claim92 p_16_0_0_0_0 mn introIndices startCap (flat92 62442620956458368) qs92 = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg 62442620956458368 ≤ 124922187900229051 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 vx1 124922187900229051 := approve _ lg mn tickets _ success 62442620956458368 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_16_0_0_0_0 124922187900229051 ≤ 129137268625343268 := by decide +kernel
end p_16_0_0_0_0_v
namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![5689969825942,16128465657,43159487598,0],
![0,9936450765,0,0],
![0,172073617573,0,0],
vx23,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,568370334272,118409628525,0],
![6286499157706,0,0,2659912435],
![0,25317269728,10803864363,0],
![30506618134902,459134979160,20158887465,0],
![22856032845581,152191177709,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852260,128838338021,18721401214,458201712]
  | some i => match i.val with
    | 1 => ![339162336180,51041092931,8669967171,546762873]
    | 3 => ![803086279162,56926898139,12144633249,290033651]
    | 4 => ![1471964133801,52578399607,19235937716,354778694]
    | 5 => ![2094334906201,131217756481,15954821594,562667710]
    | 7 => vx31
    | 9 => ![2237393122260,130511602351,22706926819,525667206]
    | 10 => vx31
    | 12 => ![2293299129149,138215114797,17454598477,511432368]
    | 13 => ![2094334906201,131217756481,16578821825,562667710]
    | 15 => ![2454535936499,144704107333,20667996725,477028172]
    | 16 => ![3350924657260,152682240523,24618836317,344581365]
    | 17 => vx31
    | 18 => ![2342996314621,133877816995,17829210721,500798114]
    | 23 => ![2454321341260,139395793045,18039292774,477073918]
    | 24 => ![2454321341260,139395793045,18039292774,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1107,rt954,rt0,rt619,rt620,rt621,(190384529,1365238),(94017022,2895318),rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt1,rt0,rt1,rt1,rt622,rt623,rt1108,rt1109,rt449,rt450] [rt19,rt19,rt19,rt19,rt19,rt19,rt624,rt624,rt1,rt0,rt3,rt42,rt42,rt42,rt1,rt42,rt42,rt42,rt3,rt42,rt625,rt70,rt70,rt449,rt450],
quote90 11937 56926111571 8129025190 238130002 1062380 184009540 1418071 155700362 1699008 107474576 2519327 [rt0,rt1,rt0,(194534439,1330845),rt0,(129689600,2059064),(233817856,1086746),(115465579,2330034),rt0,rt2,rt1,rt4,rt1,rt1,rt0,rt3,rt2,rt1,rt0,(145564471,1819857),(157554784,1677818),rt3,(164554133,1597838),(134136557,1992056),(138317400,1929058)] [rt139,rt139,rt139,rt139,rt139,rt139,rt626,rt626,rt0,rt1,rt1,rt111,rt111,rt111,rt3,rt111,rt111,rt111,rt3,rt111,(126623161,2115674),(115191324,2335303),(116691469,2306482),(134136557,1992056),(138317400,1929058)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt10,rt3,rt0,rt1,rt1,rt876,rt0,(159239064,1658572),rt0,rt0,rt10,rt0,rt1,rt2,rt0,rt4,rt0,rt0,rt3,rt627,(170306001,1532113),rt3,(172118229,1516621),(136127798,1962052),(139679677,1908531)] [rt226,rt226,rt226,rt226,rt226,rt226,rt955,rt955,rt3,rt10,rt3,rt165,rt165,rt165,rt1,rt165,rt165,rt165,(287179234,863154),rt165,rt165,(119722509,2248250),(122055451,2203429),(136127798,1962052),(139679677,1908531)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt8,rt0,rt6,rt12,rt6,rt2,rt1,rt161,rt2,rt2,rt2,rt4,rt8,rt1,rt8,rt4,rt6,rt8,rt4,rt96,rt92,(272931414,913249),rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt1,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt890,rt306,rt128,rt129],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt0,rt50,rt2,rt161,rt2,rt1,rt10,rt3,rt0,rt3,rt0,rt0,rt3,rt2,rt0,rt96,rt92,(272931414,913249),rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt3,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt890,rt306,rt128,rt129],
quote90 11937 130510771684 4399066269 192431512 1348273 0 0 0 0 0 0 [rt2,rt3,rt0,rt2,rt1,rt0,rt0,(176377001,1481326),rt4,rt1,rt1,rt3,rt0,rt10,rt1,rt1,rt3,rt1,rt3,(168782471,1549522),(167064340,1569154),rt3,(170195256,1533378),(135621577,1969680),(139333354,1913749)] [rt227,rt227,rt227,rt227,rt227,rt227,rt956,rt956,rt3,rt1,rt628,rt166,rt166,rt166,rt628,rt166,rt166,rt166,rt628,rt166,rt166,(115702822,2325476),(120691800,2229627),(135621577,1969680),(139333354,1913749)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt2,rt0,rt0,rt50,rt0,rt161,rt2,rt6,rt2,rt6,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt96,rt92,rt0,rt2,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,(251962701,986973),rt3,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt140,rt7,rt7,rt890,rt306,rt128,rt129],
quote90 11937 138214265262 3898549973 147920254 1787910 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt0,rt877,rt0,(143955220,1844106),rt2,rt0,rt1,rt2,rt3,rt1,rt2,rt0,rt0,rt3,rt0,rt878,rt879,rt3,(170827478,1527318),rt1110,rt1111] [rt74,rt74,rt74,rt74,rt74,rt74,rt285,rt285,rt1,rt3,rt197,rt52,rt52,rt52,rt3,rt52,rt52,rt52,rt197,rt52,rt52,(118140411,2278645),(121140132,2221014),rt1110,rt1111],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt6,rt2,rt4,rt115,rt4,rt908,rt4,rt2,rt4,rt8,rt4,rt4,rt0,rt8,rt1,rt2,rt0,rt629,rt4,rt0,rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt0,rt0,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt0,rt7,rt7,rt890,rt306,rt128,rt129],
quote90 11937 144703259241 3572391756 170456489 1530393 0 0 0 0 0 0 [rt8,rt8,rt8,rt6,rt0,rt1,rt0,(163791012,1606558),rt0,rt0,rt0,rt1,rt6,rt2,rt12,rt1,rt8,rt12,rt8,rt630,(171203864,1524199),rt1,(172650846,1512207),rt1112,rt1113] [rt39,rt39,rt39,rt39,rt39,rt39,rt184,rt184,rt1,rt1,rt0,rt28,rt28,rt28,rt2,rt28,rt28,rt28,rt0,rt28,rt28,(120193701,2239197),(122433150,2196172),rt1112,rt1113],
quote90 4757 152681408055 44195495 208634130 1229050 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt0,rt1,rt2,rt909,rt0,rt1,rt0,rt2,rt10,rt0,rt3,rt3,rt0,rt3,rt2,rt631,rt632,(295938293,832358),(182787778,1428197),rt1114,rt1115] [rt40,rt40,rt40,rt40,rt40,rt40,rt185,rt185,rt3,rt3,rt348,rt43,rt43,rt43,rt1,rt43,rt43,rt43,rt348,rt43,rt633,(122718199,2190696),(129621627,2060089),rt1114,rt1115],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt2,rt6,rt6,rt50,rt4,rt161,rt4,rt0,rt0,rt0,rt4,rt2,rt1,rt8,rt0,rt0,rt0,rt96,rt92,rt2,rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt0,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt0,rt7,rt7,rt890,rt306,rt128,rt129],
quote90 11937 133876990744 4728933287 151094935 1751633 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,rt634,rt3,(146267642,1809261),rt0,rt1,rt3,rt2,rt1,rt3,rt1,rt3,rt10,rt2,rt0,rt635,rt636,rt3,(171389484,1522661),rt1116,rt1117] [rt60,rt60,rt60,rt60,rt60,rt60,rt228,rt228,rt1,rt1,rt198,rt29,rt29,rt29,rt198,rt29,rt29,rt29,rt3,rt29,rt29,(116767983,2305012),(121538671,2213357),rt1116,rt1117],
quote90 11937 139394971328 1388380388 152875292 1731290 0 0 0 0 0 0 [rt10,rt0,rt2,rt0,rt574,rt336,rt4,rt186,rt1,rt1,rt1,rt2,rt2,rt4,rt4,rt2,rt0,rt3,rt2,rt637,rt229,(279522400,890075),rt0,rt452,rt453] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt3,rt1,rt1,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt3,rt44,rt230,(118514018,2271467),rt1118,rt452,rt453],
quote90 4846 139394971328 50083631 152875292 1731290 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt574,rt336,(298818060,822233),rt186,rt3,rt0,rt3,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt637,rt229,rt3,(172648419,1512227),rt452,rt453] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt1,rt0,rt132,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt132,rt44,rt230,(118514018,2271467),rt1118,rt452,rt453],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt3,(301958031,811193),rt0,rt1,rt2,rt913,rt1,rt914,rt4,rt1,rt3,rt4,rt1,rt0,rt0,rt0,rt4,rt3,rt3,(159404764,1656679),(172989644,1509399),(281241421,884031),(173710181,1503428),(136546878,1955737),(139966384,1904211)] [rt58,rt58,rt58,rt58,rt58,rt58,rt337,rt337,rt1,rt3,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,(139027804,1918354),rt6,(123184364,2181740),(136546878,1955737),(139966384,1904211)]]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180870707877260,51651866418814584,47007862378618104,59236533403754032,41840534420280496,55561220558854752,53768217088918944,61246578541691792⟩,⟨33180869915586476,48253685712410232,42583224251690248,54192187861455736,38979751865856504,51456779557527712,47517242281360080,56530417785973008⟩,⟨19492244885092284,36624564217443216,39264745657085680,46593357696362288,33706257131897320,43580019112316152,42687731548357384,49047734879859632⟩,⟨19492241110520188,34851215108469888,39264741882513584,45834778289654544,32055906025213140,42557994360823512,42687727773785288,48389414970974144⟩,⟨16558080791242480,32745616442517848,37467237781083032,43898916268706976,29304744399710892,40372661036114248,41287117277198128,46754059396470360⟩,⟨16072721276923784,32258998504682916,33285405635220620,41668255555574856,27856259150854280,39505950675311272,38253683281239824,45044878587762800⟩,⟨13905006187751920,29246750112285760,33285401659648588,40108214487201472,26949829184979900,36715554420269872,37871504102127856,43498517085277680⟩,⟨13905005998025088,29246749922558928,30862852035934676,38750531250610176,25862760412150736,36093153871544360,36036007671772344,42325636953106976⟩,⟨8243863628911504,26974047332173288,28440298072515064,37195542393832784,20971334944515344,34396368875393796,33354433882830912,40540853777553264⟩,⟨8243863450401368,24863603919492812,28440297894004928,36209035812920656,20971334766005208,32883688817348060,33354433704320776,39731116146116656⟩,⟨8243863181846308,24863603650937752,28440297625449868,36209035544365592,20971334497450148,32883688548793000,33354433435765716,39731115877561600⟩,⟨7161521046727481,22805917415549452,28440293543377652,35247187719951428,20856246978860764,31408821584173580,33354429353693500,38941617778886080⟩,⟨7161516308281889,22805912677103860,24893826722157032,33016470208699504,19841818097294188,30771564685089164,30798981812236124,37351887076342760⟩,⟨14988318832,16114534829369552,16639677339555790,24374848629355496,14769697163745598,22338334335968572,22970030600454724,28541986534892172⟩,⟨14862860952,5743985050754976,8663410401712704,14407380589606726,9134933684155416,14931623337766688,17798329223007168,23595018876618440⟩]
private theorem credit : claim92 p_16_16_0_0_0 mn introIndices startCap (flat92 62442622772691008) qs92 = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg 62442622772691008 ≤ 122652608127490417 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 vx1 122652608127490417 := approve _ lg mn tickets _ success 62442622772691008 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_16_16_0_0_0 122652608127490417 ≤ 126867688852604634 := by decide +kernel
end p_16_16_0_0_0_v
namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
![5689969825942,24638616090,32549043218,0],
![0,173565784418,10607640552,0],
vx0,
![0,0,0,427195437],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4908528032,808057732,0],
![9577906563768,624197566651,123116013625,2620182893],
![0,427470054465,6527458992,0],
![29799712010230,0,30962005389,0],
![22461283544191,148383066748,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183260,128783688106,18469757325,464365693]
  | some i => match i.val with
    | 1 => ![339162336180,51041092931,8669967171,546762873]
    | 3 => ![803201585642,56922552225,12142667714,289987371]
    | 4 => ![1450679778142,54016021478,19235937848,324504299]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![2235692552401,131172635598,22896174963,526100280]
    | 10 => vx14
    | 12 => ![2293299151321,142688773062,17454598477,511432368]
    | 13 => ![2094334906201,131217807094,16578821825,562667710]
    | 15 => ![2454535936499,148211999662,20667996725,477028172]
    | 16 => ![3350924657260,155002880550,24618835860,344808031]
    | 17 => vx14
    | 18 => ![2342996314621,133877809114,17829210729,500798114]
    | 23 => ![2454321341260,143688990018,18036489680,477073918]
    | 24 => ![2454321341260,143688990018,18036489680,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1107,rt2,rt0,rt619,rt620,rt621,rt0,(94034330,2894718),rt1,rt3,rt3,rt1,rt1,rt3,rt3,rt2,rt0,rt1,rt2,rt622,rt623,(288016224,860211),(196529113,1314314),rt789,rt445] [rt19,rt19,rt19,rt19,rt19,rt19,rt792,rt792,rt1,rt3,rt3,rt42,rt42,rt42,rt1,rt42,rt42,rt42,rt3,rt42,rt625,rt219,rt219,rt789,rt445],
quote90 11937 56921765569 8129109827 238091462 1062598 183979759 1418318 155675163 1699296 107457182 2519742 [rt2,(207053350,1237982),rt4,(194504658,1331092),(175853531,1485665),(129669746,2059364),rt0,(115470754,2329935),rt0,rt2,rt3,rt2,rt0,rt0,rt2,rt3,rt0,rt0,rt2,(145559846,1819927),(157556984,1677793),(293502323,840922),(201776764,1270824),(141830929,1876115),(142777415,1861853)] [rt159,rt159,rt159,rt159,rt159,rt159,rt793,rt793,rt3,rt3,rt3,rt121,rt121,rt121,rt1,rt121,rt121,rt121,rt3,rt121,(126624929,2115640),(118713658,2267632),(119605279,2250502),(141830929,1876115),(142777415,1861853)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt3,rt1,rt0,rt0,rt1,rt876,rt1,(159256372,1658374),rt0,rt1,rt0,rt2,rt1,rt2,rt2,rt0,rt1,rt3,rt10,rt627,(169900246,1536749),(304708121,801524),rt1,(143758464,1847071),(144096108,1841983)] [rt794,rt794,rt794,rt794,rt794,rt794,(103584850,2613941),(103584850,2613941),rt10,rt10,rt3,rt454,rt454,rt454,rt3,rt454,rt454,rt454,(286495028,865560),rt454,rt454,(123246099,2180554),(123945527,2167117),(143758464,1847071),(144096108,1841983)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt2,rt6,rt6,rt50,rt0,rt255,rt12,rt2,rt0,rt1,rt8,rt2,rt4,rt6,rt6,rt4,rt12,rt96,rt92,rt1094,rt791,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt2,rt0,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt0,rt7,rt7,rt891,rt304,rt126,rt127],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt1,rt50,rt0,rt255,rt1,rt0,rt3,rt3,rt0,rt0,rt0,rt2,rt3,rt0,rt0,rt96,rt92,rt1094,rt1,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt3,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt891,rt304,rt126,rt127],
quote90 11937 131171807461 4374960348 194035310 1334982 0 0 0 0 0 0 [rt2,rt1,rt1,rt4,rt1,rt0,rt2,(177562507,1471501),rt2,rt3,rt1,rt3,rt0,rt1,rt1,rt0,rt3,rt1,rt1,rt1095,rt1096,rt1,(207397351,1236038),rt1097,rt1098] [rt104,rt104,rt104,rt104,rt104,rt104,rt446,rt446,rt3,rt1,rt305,rt69,rt69,rt69,rt305,rt69,rt69,rt69,rt305,rt69,rt69,(117382802,2293200),(122936941,2186494),rt1097,rt1098],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt8,rt0,rt0,rt0,rt0,rt4,rt0,rt255,rt0,rt4,rt2,rt6,rt2,rt4,rt0,rt1,rt0,rt0,rt0,rt96,rt92,rt0,rt791,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt3,rt3,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt3,rt7,rt7,rt891,rt304,rt126,rt127],
quote90 11937 142687983015 3728531606 147920254 1787910 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt877,rt2,(143972527,1843845),rt0,rt0,rt0,rt1,rt3,rt1,rt0,rt1,rt0,rt1,rt0,rt878,rt879,rt1,(208048804,1232357),rt1099,rt1100] [rt74,rt74,rt74,rt74,rt74,rt74,rt285,rt285,rt3,rt3,rt197,rt52,rt52,rt52,rt197,rt52,rt52,rt52,rt197,rt52,rt52,(121664001,2210949),(123323097,2179075),rt1099,rt1100],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt12,rt6,rt4,rt115,rt12,(138566499,1925305),rt8,rt2,rt0,rt4,rt0,rt8,rt2,rt4,rt1,rt3,rt2,rt629,rt92,rt1,rt0,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt2,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt891,rt304,rt126,rt127],
quote90 11937 148211211664 3437207861 175152444 1491475 0 0 0 0 0 0 [rt4,rt6,rt6,rt8,rt1,rt0,rt1,(163808320,1606360),rt1,rt4,rt0,rt2,rt8,rt4,rt6,rt0,rt4,rt4,rt4,rt630,rt0,(305873074,797428),(209872172,1222054),rt1101,(144235380,1839884)] [rt39,rt39,rt39,rt39,rt39,rt39,rt184,rt184,rt0,rt1,rt0,rt28,rt28,rt28,rt4,rt28,rt28,rt28,rt1,rt28,rt28,(123717291,2171501),(124403917,2158310),rt1101,(144235380,1839884)],
quote90 1788 155001962316 6241687 208634130 1229050 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt3,rt572,rt2,(188196215,1383374),rt0,rt1,rt1,rt0,rt3,rt2,rt4,rt0,rt1,rt3,rt2,rt631,rt632,(312114526,775483),rt1,rt1102,rt1103] [rt40,rt40,rt40,rt40,rt40,rt40,rt185,rt185,rt3,rt3,rt3,rt43,rt43,rt43,rt3,rt43,rt43,rt43,rt348,rt43,rt633,(126241789,2123001),(130412689,2048169),rt1102,rt1103],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt8,rt2,rt1,rt255,rt2,rt0,rt1,rt2,rt0,rt1,rt2,rt4,rt0,rt0,rt0,rt96,rt92,rt2,rt791,rt126,rt127] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt4,rt0,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt1,rt7,rt7,rt891,rt304,rt126,rt127],
quote90 11937 133876990744 4728933287 151094935 1751633 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt0,rt634,rt1,(146284950,1809001),rt3,rt3,rt10,rt0,rt2,rt3,rt3,rt3,rt10,rt2,rt0,rt635,rt636,(301388420,813195),(208610810,1229181),rt1104,rt1105] [rt60,rt60,rt60,rt60,rt60,rt60,rt228,rt228,rt3,rt3,rt198,rt29,rt29,rt29,rt3,rt29,rt29,rt29,rt198,rt29,rt29,(118388468,2273879),(123656232,2172675),rt1104,rt1105],
quote90 11937 143688143823 1151753984 152851531 1731561 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,(247075148,1011834),rt795,rt1,rt186,rt4,rt4,rt0,rt0,rt1,rt1,rt2,rt1,rt0,rt10,rt0,rt796,rt229,rt3,(209869745,1222068),rt447,rt448] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt3,rt1,rt0,rt46,rt46,rt46,rt3,rt46,rt46,rt46,rt132,rt46,rt230,(122035817,2203806),rt1106,rt447,rt448],
quote90 0 143688143823 0 152851531 1731561 0 0 0 0 0 0 [rt1,rt1,rt3,(273280082,912023),rt1,rt795,rt3,rt186,rt1,rt2,rt10,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt796,rt229,(301715874,812044),(209869745,1222068),rt447,rt448] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt3,rt1,rt132,rt46,rt46,rt46,rt132,rt46,rt46,rt46,rt132,rt46,rt230,(122035817,2203806),rt1106,rt447,rt448],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt0,(186563143,1396908),rt1,(150238941,1761415),rt0,rt0,rt3,rt0,rt10,rt4,rt1,rt0,rt0,rt3,rt3,(158812661,1663445),(172336681,1514811),rt3,rt1,(144138940,1841337),(144356405,1838061)] [rt22,rt22,rt22,rt22,rt22,rt22,rt797,rt797,rt3,rt1,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,(138503032,1926261),rt219,(124802248,2150657),(144138940,1841337),(144356405,1838061)]]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206930682837032,48677926393774360,44033922353577872,56262593378713792,38866594395240272,52587280533814528,50794277063878712,58272638516651568⟩,⟨30206930358852976,45279746155676736,39609284694956744,51218248304722232,36005812309123000,48482840000794208,44543302724626576,53556478229239496⟩,⟨16518305434683946,33650624767034872,36290806206677344,43619418245953952,30415984339847960,40642603472390824,39713792097949048,46073795429451296⟩,⟨16518297829545946,31877271827495640,36290798601539344,42860835008680304,29081962744238892,39584051079849264,39713784492811048,45415471689999904⟩,⟨13584133449390886,29771669100666248,34493290439231440,40924968926855392,26330797057859296,37398713694262656,38313169935346544,43780112054618768⟩,⟨13098770149981646,29285047377740888,30311454508278512,38694304428632752,24882308023912164,36531999548369168,35279732154297716,42070927460820688⟩,⟨10931051053539122,26272794978072976,30311446525435800,37134259352988680,23975874050767104,33741599286057088,34897548967915068,40524561951064880⟩,⟨10931050797562354,26272794722096208,27888896835471948,35776576050147448,22888805211688004,33119198671081644,33062052471309592,39351681752644248⟩,⟨5269903885274059,24000087588535852,25466338328877624,34221582650195352,17997375200877902,31422409131756360,30380474139193452,37566894033915824⟩,⟨5269903706763923,21889644175855376,25466338150367488,33235076069283216,17997375022367766,29909729073710624,30380473960683316,36757156402479232⟩,⟨5269903485763351,21889643954854804,25466337929366916,33235075848282644,17997374801367194,29909728852710052,30380473739682744,36757156181478656⟩,⟨4187557240093069,19831953608915040,25466329736743236,32273223913317016,17882283172226352,28434857777539160,30380465547059064,35967653972251672⟩,⟨4187553129188033,19831949498010004,21919863543063172,30043454173075440,16867854918200332,27797601505995300,27825018633142248,34377923897248904⟩,⟨4187552823366645,10548034164665996,14826939071691728,21401220980613436,11795733896774024,19364371068996996,19996067333483148,25568157515212400⟩,⟨8148626676,5416800779364712,7234529120866234,12651321751604272,7917880531965793,13386683999086036,15152401504205350,20621204971325592⟩]
private theorem credit : claim92 p_17_0_0_0_0 mn introIndices startCap (flat92 59468682747650784) qs92 = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg 59468682747650784 ≤ 121943900606814333 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 vx1 121943900606814333 := approve _ lg mn tickets _ success 59468682747650784 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_17_0_0_0_0 121943900606814333 ≤ 125871983839085346 := by decide +kernel
end p_17_0_0_0_0_v
namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
![5689969825942,198204400507,29385944219,0],
![0,0,5639081792,0],
![0,0,8131657760,0],
![0,0,0,427195437],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4908528032,118409628525,0],
![6286499157706,563461806241,0,2659912435],
![0,24449205834,30962751827,0],
![30506618134902,612139675788,0,0],
vx33] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183260,128783635903,18469757324,464365241]
  | some i => match i.val with
    | 1 => ![339162336180,51041092931,8669967170,546762873]
    | 3 => ![803201612692,56922552225,12142667685,289987371]
    | 4 => ![1454303354801,53771267400,19235937767,329658229]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![2235692552401,131172660601,22896174963,526100280]
    | 10 => vx15
    | 12 => ![2293299129149,138160569823,17454598476,511432368]
    | 13 => ![2094334906201,131217827473,16578821824,562667710]
    | 15 => ![2454535936499,144649562359,20667996724,477028172]
    | 16 => ![3350924657260,152627695549,24618835859,344808031]
    | 17 => vx15
    | 18 => ![2342996314621,133877887987,17829210729,500798114]
    | 23 => ![2454321341260,139335661705,18036489679,477073918]
    | 24 => ![2454321341260,139335661705,18036489679,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1107,rt2,rt0,rt619,rt620,rt621,rt0,(94034330,2894718),rt2,rt4,rt2,rt0,rt3,rt0,rt0,rt0,rt0,rt1,rt3,rt622,rt623,rt1108,rt1109,rt449,rt450] [rt19,rt19,rt19,rt19,rt19,rt19,rt792,rt792,rt3,rt3,rt3,rt42,rt42,rt42,rt3,rt42,rt42,rt42,rt1,rt42,rt625,rt70,rt70,rt449,rt450],
quote90 11937 56921765569 8129109827 238091462 1062598 183979759 1418318 155675163 1699296 107457182 2519742 [rt4,rt1,rt2,(194504658,1331092),rt0,(129669746,2059364),(233828335,1086687),(115470754,2329935),rt1,rt1,rt3,rt2,rt2,rt0,rt3,rt3,rt2,rt0,rt4,(145559846,1819927),(157556984,1677793),(266419647,936144),(164555438,1597823),(134136900,1992051),(138317635,1929055)] [rt159,rt159,rt159,rt159,rt159,rt159,rt793,rt793,(270180844,922919),rt3,rt1,rt121,rt121,rt121,rt3,rt121,rt121,rt121,rt3,rt121,(126624929,2115640),(115190068,2335327),(116692395,2306464),(134136900,1992051),(138317635,1929055)],
quote90 11937 53770483330 8066898768 215122537 1192386 215122537 1192386 170456489 1530393 93382026 2917325 [rt3,rt1,rt2,rt1,rt0,rt0,rt0,(159256372,1658374),rt2,rt2,rt3,rt0,rt3,rt0,rt2,rt1,rt2,rt3,rt3,rt627,(169969322,1535960),(278340655,894230),(171918509,1518276),(136075222,1962844),(139643708,1909073)] [rt158,rt158,rt158,rt158,rt158,rt158,rt790,rt790,rt1,rt10,rt3,rt103,rt103,rt103,rt3,rt103,rt103,rt103,rt3,rt103,rt103,(119722509,2248250),(121913822,2206150),(136075222,1962844),(139643708,1909073)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt3,rt6,rt4,rt12,rt50,rt0,rt255,rt8,rt0,rt0,rt0,rt6,rt2,rt6,rt2,rt12,rt2,rt4,rt96,rt2,rt1,rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt1,rt4,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt4,rt7,rt7,rt892,rt306,rt128,rt129],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt50,rt0,rt255,rt2,rt4,rt3,rt3,rt1,rt1,rt0,rt0,rt3,rt0,rt2,rt96,rt92,(272931414,913249),rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt1,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt892,rt306,rt128,rt129],
quote90 11937 131171807461 4374960348 194035310 1334982 0 0 0 0 0 0 [rt1,rt3,rt1,rt2,rt2,rt0,rt2,(177562507,1471501),rt1,rt0,rt1,rt3,rt1,rt3,rt1,rt0,rt1,rt2,rt3,rt1095,rt1096,rt3,(170176025,1533598),(135616515,1969756),(139329890,1913802)] [rt104,rt104,rt104,rt104,rt104,rt104,rt446,rt446,rt3,rt3,rt305,rt69,rt69,rt69,rt3,rt69,rt69,rt69,rt305,rt69,rt69,(115929251,2321126),(120678163,2229889),(135616515,1969756),(139329890,1913802)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt1,rt1,rt2,rt50,rt2,rt255,rt1,rt8,rt2,rt8,rt0,rt0,rt0,rt2,rt2,rt0,rt1,rt96,rt92,rt2,rt2,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt1,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt892,rt306,rt128,rt129],
quote90 11937 138159720288 3900622890 147920254 1787910 0 0 0 0 0 0 [rt1,rt3,rt2,rt0,rt0,rt877,rt1,(143972527,1843845),rt0,rt1,rt4,rt2,rt10,rt0,rt0,rt0,rt2,rt3,rt0,rt878,rt879,rt3,rt0,rt1110,rt1111] [rt74,rt74,rt74,rt74,rt74,rt74,rt285,rt285,rt3,rt10,rt197,rt52,rt52,rt52,rt197,rt52,rt52,rt52,rt197,rt52,rt52,(118140411,2278645),(121140132,2221014),rt1110,rt1111],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt4,rt12,rt4,rt115,rt12,(138566499,1925305),rt0,rt1,rt1,rt21,rt1,rt4,rt0,rt2,rt0,rt0,rt0,rt629,rt92,rt0,rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt1,rt3,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt3,rt7,rt7,rt892,rt306,rt128,rt129],
quote90 11937 144648714266 3574493723 175152444 1491475 0 0 0 0 0 0 [rt4,rt8,rt4,rt6,rt0,rt0,rt4,(163808320,1606360),rt0,rt0,rt1,rt0,rt4,rt0,rt2,rt1,rt2,rt8,rt8,rt630,rt0,rt3,(172650846,1512207),rt1112,rt1113] [rt39,rt39,rt39,rt39,rt39,rt39,rt184,rt184,rt2,rt0,rt2,rt28,rt28,rt28,rt0,rt28,rt28,rt28,rt1,rt28,rt28,(120193701,2239197),(122433150,2196172),rt1112,rt1113],
quote90 4827 152626863080 45495871 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt3,rt572,rt1,(188196215,1383374),rt4,rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt0,rt3,rt0,rt631,rt632,(295938293,832358),(182787778,1428197),rt1114,rt1115] [rt40,rt40,rt40,rt40,rt40,rt40,rt185,rt185,rt3,rt1,rt3,rt43,rt43,rt43,rt3,rt43,rt43,rt43,rt348,rt43,rt633,(122718199,2190696),(129621627,2060089),rt1114,rt1115],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt2,rt12,rt2,rt50,rt2,rt255,rt6,rt4,rt1,rt0,rt2,rt0,rt2,rt2,rt1,rt1,rt0,rt96,rt92,rt4,rt451,rt128,rt129] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt1,rt140,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt3,rt7,rt7,rt892,rt306,rt128,rt129],
quote90 11937 133876990744 4728933287 151094935 1751633 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt634,(296227082,831342),(146284950,1809001),rt1,rt3,rt0,rt1,rt0,rt1,rt1,rt3,rt10,rt2,rt0,rt635,rt636,rt3,(171389484,1522661),rt1116,rt1117] [rt60,rt60,rt60,rt60,rt60,rt60,rt228,rt228,rt1,rt1,rt198,rt29,rt29,rt29,rt198,rt29,rt29,rt29,rt198,rt29,rt29,(116785242,2304681),(121538671,2213357),rt1116,rt1117],
quote90 11937 139334764428 1391698806 152851531 1731561 0 0 0 0 0 0 [rt10,(290911059,850033),rt1,rt1,(247075148,1011834),rt795,rt4,rt186,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt3,rt0,rt796,rt229,(279522400,890075),(172648419,1512227),rt452,rt453] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt3,rt10,rt3,rt46,rt46,rt46,rt1,rt46,rt46,rt46,rt132,rt46,rt230,rt1119,rt1118,rt452,rt453],
quote90 4923 139334764428 51689979 152851531 1731561 0 0 0 0 0 0 [rt10,rt3,rt3,rt3,rt1,rt795,rt3,rt186,rt2,rt1,rt1,rt1,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt796,rt229,(279522400,890075),(172648419,1512227),rt452,rt453] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt3,rt1,rt3,rt46,rt46,rt46,rt132,rt46,rt46,rt46,rt132,rt46,rt230,rt1119,rt1118,rt452,rt453],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,(186563143,1396908),rt1,(150238941,1761415),rt2,rt0,rt3,rt4,rt3,rt1,rt1,rt0,rt1,rt3,rt3,(158812661,1663445),(172336681,1514811),(280614305,886236),(173322840,1506638),(136444911,1957273),(139896625,1905262)] [rt22,rt22,rt22,rt22,rt22,rt22,rt797,rt797,rt3,rt1,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt1,rt7,(138503032,1926261),rt6,(122909686,2187017),(136444911,1957273),(139896625,1905262)]]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206945047071376,48677940758008704,44033936717812216,56262607742948136,38866608759474616,52587294898048872,50794291428113056,58272652880885912⟩,⟨30206944578302232,45279760375125992,39609298914406000,51218262524171488,36005826528572256,48482854220243464,44543316944075832,53556492448688752⟩,⟨22217732452486540,32992583549153868,36290818718454816,43619430757731416,30469849323532880,40636398184085048,39713804609726520,46073807941228760⟩,⟨16518308805602730,31877282803552424,36290809577596128,42860845984737080,29081973720295676,39584062055906048,39713795468867832,45415482666056688⟩,⟨13584142792519158,29771678443794520,34493299782359712,40924978269983656,26330806400987568,37398723037390928,38313179278474808,43780121397747040⟩,⟨13098777649738734,29285054877497824,30311462008035528,38694311928389760,24882315523669180,36532007048126184,35279739654054728,42070934960577704⟩,⟨10931056942010126,26272800866543980,30311452413906804,37134265241459680,23975879939238112,33741605174528092,34897554856386068,40524567839535888⟩,⟨10931056752318610,26272800676852464,27888902790228204,35776582004903704,22888811166444264,33119204625837900,33062058426065848,39351687707400504⟩,⟨5269908011163654,24000091714425444,25466342454767216,34221586776084944,17997379326767496,31422413257645960,30380478265083044,37566898159805424⟩,⟨5269907832653578,21889648301745028,25466342276257140,33235080195172868,17997379148257420,29909733199600284,30380478086572968,36757160528368880⟩,⟨5269907611757066,21889648080848516,25466342055360628,33235079974276356,17997378927360908,29909732978703772,30380477865676456,36757160307472368⟩,⟨4187559713186845,19831956082008816,25466332209837012,32273226386410792,17882285645320128,28434860250632944,30380468020152840,35967656445345448⟩,⟨4187549293072793,19831945661894764,21919859706947932,30043450336960196,16867851082085092,27797597669880068,27825014797027008,34377920061133664⟩,⟨4187548987371105,10548030328670450,14826935235696188,21401217144617896,11795730060778484,19364367233001460,19996063497487608,25568153679216860⟩,⟨4312659352,5416796943397388,7234525284898910,12651317915636948,7917876695998469,13386680163118712,15152397668238026,20621201135358268⟩]
private theorem credit : claim92 p_17_16_0_0_0 mn introIndices startCap (flat92 59468697110878088) qs92 = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg 59468697110878088 ≤ 119674371780749902 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 vx1 119674371780749902 := approve _ lg mn tickets _ success 59468697110878088 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_17_16_0_0_0 119674371780749902 ≤ 123602455013020915 := by decide +kernel
end p_17_16_0_0_0_v
namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx32,
vx0,
![5689969825942,54949259019,42077707947,0],
vx0,
![0,143255141488,0,0],
![0,0,1078975823,427195437],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4908528032,808057732,2742138881],
![2930579928460,486834459195,117601541087,0],
![0,558314154751,18952778104,0],
![32017891965978,0,3415826275,0],
![23136688578751,154902073918,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183260,128783842246,18469757325,464365460]
  | some i => match i.val with
    | 1 => ![339162344146,51041092931,8669967171,546762873]
    | 3 => ![803201579150,56922552225,12142667685,289987371]
    | 4 => ![1454303354801,53771267400,19235937767,329658229]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2235692552401,131172642143,22896174963,526100280]
    | 10 => vx16
    | 12 => ![2290057959193,147752295527,17728824765,512257576]
    | 13 => ![2094334906201,131217796967,16578821825,562667710]
    | 15 => ![2454535946857,154759323323,20667996725,477028172]
    | 16 => ![3350924657260,164178227219,24618835860,344808031]
    | 17 => vx16
    | 18 => ![2342996314621,133877842907,17829210729,500798114]
    | 23 => ![2454321341260,148485770339,18036489680,477073918]
    | 24 => ![2454321341260,148485770339,18036489680,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1107,rt954,rt4,rt619,rt620,rt621,rt2,(94034330,2894718),rt1,rt0,rt1,rt1,rt3,rt2,rt2,rt0,rt3,rt3,rt1,rt622,rt623,rt1120,rt1121,rt183,rt133] [rt19,rt19,rt19,rt19,rt19,rt19,rt792,rt792,(321973333,740820),rt3,(250764109,991187),rt42,rt42,rt42,rt3,rt42,rt42,rt42,(250764109,991187),rt42,rt625,rt70,rt70,rt183,rt133],
quote90 11937 56921765569 8129109827 238091462 1062598 183979759 1418318 155675163 1699296 107457182 2519742 [rt2,(207053350,1237982),rt0,(194504658,1331092),rt2,(129669746,2059364),(233828335,1086687),(115470754,2329935),rt0,rt0,rt1,rt2,rt0,rt0,rt1,rt3,rt2,rt1,rt2,(145559846,1819927),(157556984,1677793),(204976181,1249719),(126604571,2116031),(128645413,2076822),(135132320,1977052)] [rt159,rt159,rt159,rt159,rt159,rt159,rt793,rt793,rt0,rt1,rt1,rt121,rt121,rt121,(265681148,938740),rt121,rt121,rt121,rt1,rt121,(126624929,2115640),(115190068,2335327),(117856125,2284107),(128645413,2076822),(135132320,1977052)],
quote90 11937 53770483330 8066898768 215122537 1192386 215122537 1192386 170456489 1530393 93382026 2917325 [rt3,rt3,rt4,rt0,rt2,rt876,rt0,(159256372,1658374),rt0,rt0,rt10,rt4,rt10,rt0,rt1,rt0,rt0,rt1,rt3,rt627,(169969322,1535960),(216897189,1182358),(133967642,1994602),(130583735,2045591),(136458393,1957070)] [rt158,rt158,rt158,rt158,rt158,rt158,rt790,rt790,rt1,rt3,rt3,rt103,rt103,rt103,rt1,rt103,rt103,rt103,rt3,rt103,rt103,(119722509,2248250),(124710403,2152422),(130583735,2045591),(136458393,1957070)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt12,rt8,rt6,rt50,rt1,rt255,rt8,rt2,rt2,rt0,rt4,rt0,rt4,rt6,rt6,rt6,rt4,rt96,rt4,(211487948,1212924),rt893,rt307,rt308] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt2,rt4,rt1,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt2,rt7,rt7,rt894,rt895,rt307,rt308],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt4,rt0,rt1,rt50,rt0,rt255,rt1,rt1,rt3,rt3,rt0,rt1,rt2,rt2,rt3,rt2,rt1,rt96,rt92,(211487948,1212924),rt893,rt307,rt308] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt0,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt7,rt140,rt7,rt7,rt894,rt895,rt307,rt308],
quote90 11937 131171807461 4374960348 194035310 1334982 0 0 0 0 0 0 [rt1,rt3,rt1,rt0,rt1,rt0,rt2,(177562507,1471501),rt2,rt3,rt1,rt3,rt0,rt1,rt1,rt0,rt3,rt2,rt3,rt1095,rt1096,(214076062,1198299),(132225159,2020858),(130125028,2052503),(136144575,1961799)] [rt104,rt104,rt104,rt104,rt104,rt104,rt446,rt446,(322853740,737725),rt1,rt305,rt69,rt69,rt69,rt305,rt69,rt69,rt69,rt305,rt69,rt69,(113697302,2370864),(123088327,2183585),(130125028,2052503),(136144575,1961799)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt2,rt2,rt0,rt50,rt3,rt255,rt0,rt6,rt1,rt6,rt0,rt1,rt0,rt2,rt1,rt2,rt2,rt96,rt92,rt0,rt893,rt307,rt308] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt3,rt3,rt1,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt1,rt7,rt7,rt894,rt895,rt307,rt308],
quote90 11937 147751419607 3536101671 150244207 1761355 0 0 0 0 0 0 [rt2,rt1,rt4,rt0,rt0,(179078976,1458934),rt0,(145665283,1818338),rt1,rt0,rt1,rt3,rt1,rt0,rt4,rt0,rt2,rt3,rt0,(157069290,1683366),(168068323,1557682),rt1,(132839958,2011594),(130286873,2050065),(136255299,1960131)] [rt798,rt798,rt798,rt798,rt798,rt798,(100495761,2703544),(100495761,2703544),rt10,rt10,(283405939,876421),rt455,rt455,rt455,(283405939,876421),rt455,rt455,rt455,(283405939,876421),rt455,rt455,(118315636,2275279),(123660643,2172590),(130286873,2050065),(136255299,1960131)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt8,rt12,rt6,rt115,rt2,(138566499,1925305),rt8,rt2,rt0,rt6,rt0,rt6,rt2,rt4,rt1,rt4,rt2,rt629,rt92,rt0,rt893,rt307,rt308] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt0,rt1,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt2,rt7,rt7,rt894,rt895,rt307,rt308],
quote90 11937 154758491240 3184899207 175152444 1491475 0 0 0 0 0 0 [rt12,rt4,rt2,rt6,rt1,rt0,rt0,(163808320,1606360),rt0,rt0,rt2,rt0,rt12,rt0,rt6,rt0,rt4,rt2,rt4,rt630,rt0,(218082863,1175658),(134699980,1983567),(130776522,2042686),(136590285,1955083)] [rt39,rt39,rt39,rt39,rt39,rt39,rt184,rt184,rt4,rt0,rt0,rt28,rt28,rt28,rt1,rt28,rt28,rt28,rt0,rt28,rt28,(120193701,2239197),(125392136,2139324),(130776522,2042686),(136590285,1955083)],
quote90 0 164177406731 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt3,rt572,rt2,(188196215,1383374),rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt2,rt1,rt3,rt0,rt631,rt632,(234494826,1082921),(144836911,1830820),(133445060,2002476),(138415924,1927574)] [rt40,rt40,rt40,rt40,rt40,rt40,rt185,rt185,rt3,rt0,rt3,rt43,rt43,rt43,rt1,rt43,rt43,rt43,rt348,rt43,rt633,(122718199,2190696),(134828600,1981628),(133445060,2002476),(138415924,1927574)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt1,rt8,rt2,rt50,rt1,rt255,rt6,rt2,rt2,rt0,rt1,rt1,rt2,rt4,rt0,rt1,rt0,rt96,rt92,rt0,rt893,rt307,rt308] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt4,rt1,rt0,rt7,rt7,rt7,rt1,rt7,rt7,rt7,rt3,rt7,rt7,rt894,rt895,rt307,rt308],
quote90 11937 133876990744 4728933287 151094935 1751633 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt0,rt634,rt3,(146284950,1809001),rt1,rt3,rt10,rt0,rt0,rt3,rt3,rt1,rt3,rt0,rt1,rt635,rt636,(216040684,1187198),(133438617,2002573),(130444470,2047690),(136363116,1958506)] [rt60,rt60,rt60,rt60,rt60,rt60,rt228,rt228,rt3,rt10,rt198,rt29,rt29,rt29,rt198,rt29,rt29,rt29,rt198,rt29,rt29,(114519629,2351245),(124217935,2161883),(130444470,2047690),(136363116,1958506)],
quote90 11937 148484900007 887371603 152851531 1731561 0 0 0 0 0 0 [rt3,(290911059,850033),rt4,rt1,(247075148,1011834),rt795,rt0,rt186,rt1,rt0,rt2,rt4,rt2,rt1,rt2,rt0,rt2,rt3,rt0,rt796,rt229,(218078934,1175681),(134697552,1983603),rt1122,rt1123] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt1,rt3,rt1,rt46,rt46,rt46,rt3,rt46,rt46,rt46,rt132,rt46,rt230,rt1119,(125389877,2139368),rt1122,rt1123],
quote90 0 148484900007 0 152851531 1731561 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt795,rt3,rt186,rt0,rt1,rt1,rt0,rt4,rt2,rt3,rt1,rt1,rt2,rt0,rt796,rt229,(218078934,1175681),(134697552,1983603),rt1122,rt1123] [rt16,rt16,rt16,rt16,rt16,rt16,rt81,rt81,rt1,rt3,rt132,rt46,rt46,rt46,rt132,rt46,rt46,rt46,rt132,rt46,rt230,rt1119,(125389877,2139368),rt1122,rt1123],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt3,rt3,rt2,rt0,rt0,(186563143,1396908),rt2,(150238941,1761415),rt2,rt0,rt3,rt1,rt3,rt1,rt2,rt0,rt0,rt3,rt1,(158812661,1663445),(172336681,1514811),(219170839,1169511),(135371973,1973441),(130953424,2040021),(136711310,1953259)] [rt22,rt22,rt22,rt22,rt22,rt22,rt797,rt797,rt3,rt1,rt3,rt7,rt7,rt7,rt3,rt7,rt7,rt7,rt3,rt7,(138503032,1926261),rt70,(126017694,2127306),(130953424,2040021),(136711310,1953259)]]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206941217908968,48677936928846296,44033932888649808,56262603913785728,38866604930312208,52587291068886464,50794287598950648,58272649051723504⟩,⟨30206940940731728,45279756737555488,39609295276835496,51218258886600984,36005822891001752,48482850582672960,44543313306505328,53556488811118248⟩,⟨16518316096993102,33650635429344032,36290816868986504,43619428908263104,30469847474064568,40636396334616736,39713802760258208,46073806091760448⟩,⟨16518309255005566,31877283252955264,36290810026998968,42860846434139920,29081974169698516,39584062505308888,39713795918270672,45415483115459528⟩,⟨13584145686306766,29771681337582128,34493302676147320,40924981163771256,26330809294775176,37398725931178536,38313182172262416,43780124291534648⟩,⟨13098781904360854,29285059132120048,30311466262657736,38694316183011960,24882319778291388,36532011302748392,35279743908676936,42070939215199904⟩,⟨10931063608619716,26272807533153572,30311459080516404,37134271908069280,23975886605847704,33741611841137680,34897561522995660,40524574506145488⟩,⟨10931059708623016,26272803633156872,27888905746532620,35776584961208120,22888814122748672,33119207582142304,33062061382370224,39351690663704912⟩,⟨5269913705364617,24000097408626400,25466348148968184,34221592470285912,17997385020968456,31422418951846916,30380483959283980,37566903854006384⟩,⟨5269913493014905,21889653962106348,25466347936618472,33235085855534200,17997384808618744,29909738859961600,30380483746934268,36757166188730208⟩,⟨5269913272014301,21889653741105744,25466347715617868,33235085634533596,17997384587618140,29909738638960996,30380483525933664,36757165967729600⟩,⟨4187567847724726,19831964216546696,25466340344374904,32273234520948684,17882293779858010,28434868385170820,30380476154690700,35967664579883328⟩,⟨4187561033650034,19831957402472004,21919871447525184,30043462077537416,16867862822662334,27797609410457304,27825026537604232,34377931801710904⟩,⟨4187560727828646,10548042069128198,14826946976153734,21401228885075432,11795741801236024,19364378973458996,19996075237945144,25568165419674396⟩,⟨16053088676,5416808683826712,7234537025328234,12651329656066272,7917888436427793,13386691903548036,15152409408667350,20621212875787592⟩]
private theorem credit : claim92 p_17_16_16_0_0 mn introIndices startCap (flat92 59468693426708168) qs92 = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg 59468693426708168 ≤ 118384623057327077 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 vx1 118384623057327077 := approve _ lg mn tickets _ success 59468693426708168 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_17_16_16_0_0 118384623057327077 ≤ 122312706289598090 := by decide +kernel
end p_17_16_16_0_0_v
namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,42304505098,654402077],
vx0,
![3238954399548,24735507471,0,0],
![2339507835780,0,0,0],
vx0,
![0,123985349977,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1765401189,125130742583,0],
![3709803665998,498077177631,0,2614958943],
![0,36713891333,13460192247,0],
![32017891965978,520706272555,8908412132,0],
![23136688578751,140686364838,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482561402,114551617546,18721395668,458202226]
  | some i => match i.val with
    | 1 => ![339162344145,51041092155,8669967089,546762873]
    | 3 => ![767455456987,58268899848,12751569895,270204070]
    | 4 => vx17
    | 5 => vx6
    | 7 => vx34
    | 9 => ![1696928733436,114296031514,16795400631,534894014]
    | 10 => vx6
    | 12 => ![1732195421842,124255438222,16507715440,523246050]
    | 13 => ![1614577609278,113673939718,16578821765,562667710]
    | 15 => ![1832263346752,138664467106,20254755821,493614746]
    | 16 => vx35
    | 17 => ![1614577609278,113673939718,15954821628,562667710]
    | 18 => ![1751575911016,114708786790,17138222490,516845170]
    | 23 => ![1841650786671,132218219218,17550817681,491019862]
    | 24 => ![1683267580144,128619786226,16041437781,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt725,rt0,rt4,rt521,rt522,rt1,rt2,rt1,rt3,rt1,rt3,rt1,rt3,rt3,rt0,rt1,rt0,rt1,rt799,rt800,rt1120,rt1121,rt183,rt133] [rt19,rt19,rt19,rt19,rt19,rt19,rt86,rt86,rt3,rt3,rt220,rt47,rt47,rt47,rt220,rt47,rt47,rt47,rt220,rt47,rt801,rt70,rt70,rt183,rt133],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(216874259,1182488),rt0,(203730361,1256759),rt802,rt803,rt3,rt351,rt2,rt1,rt1,rt2,rt4,rt4,rt1,rt3,rt0,rt2,rt0,rt804,rt805,(204321706,1253417),(126200331,2123797),rt806,rt807] [rt61,rt61,rt61,rt61,rt61,rt61,rt87,rt87,rt3,rt3,rt256,rt48,rt48,rt48,rt1,rt48,rt48,rt48,rt256,rt48,rt808,rt896,(117479818,2291336),rt806,rt807],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt233,rt0,rt2,(180037718,1450988),rt294,rt199,rt2,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt3,rt0,rt809,rt810,(201317484,1274630),(124344758,2159447),rt811,rt812] [rt13,rt13,rt13,rt13,rt13,rt13,rt257,rt257,rt3,rt3,rt323,rt49,rt49,rt49,rt323,rt49,rt49,rt49,rt1,rt49,rt813,rt897,(115752466,2324522),rt811,rt812],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt12,rt4,rt2,rt8,rt322,rt1,rt6,rt0,rt1,rt6,rt2,rt4,rt0,rt8,rt4,rt4,rt6,rt8,rt258,rt78,rt814,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt1,rt2,rt2,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt2,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt2,rt4,rt2,rt2,rt2,rt0,rt1,rt1,rt3,rt1,rt0,rt1,rt0,rt4,rt2,rt0,rt2,rt815,rt78,rt814,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt3,rt1,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt0,rt3,rt4,rt1,rt2,rt1124,rt0,rt2,rt1,rt1,rt3,rt3,rt1,rt1,rt3,rt1,rt3,rt1,rt3,rt1125,rt1126,(209557807,1223830),(129434436,2062909),rt1127,rt1128] [rt106,rt106,rt106,rt106,rt106,rt106,rt456,rt456,rt3,rt3,rt259,rt71,rt71,rt71,rt259,rt71,rt71,rt71,rt259,rt71,rt71,(113160183,2383679),(120490444,2233496),rt1127,rt1128],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt4,rt1,rt4,rt1,rt0,rt8,rt2,rt1,rt0,rt4,rt1,rt8,rt0,rt0,rt2,rt2,rt0,rt0,rt1,rt258,rt78,rt0,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt1,rt0,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 124254627070 4429069556 139895822 1905274 0 0 0 0 0 0 [rt0,rt4,rt0,rt2,rt2,rt1129,rt2,rt3,rt0,rt0,rt1,rt1,rt3,rt1,rt1,rt1,rt0,rt3,rt1,rt816,rt817,(210203502,1220182),(129833252,2056900),rt818,rt819] [rt62,rt62,rt62,rt62,rt62,rt62,rt260,rt260,rt0,rt2,rt160,rt31,rt31,rt31,rt160,rt31,rt31,rt31,rt160,rt31,rt31,(116067692,2318466),(120861702,2226363),rt818,rt819],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt8,rt6,rt115,rt2,rt2,rt8,rt2,rt2,rt6,rt1,rt6,rt0,rt4,rt12,rt1,rt1,rt820,rt78,rt4,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt0,rt1,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt1,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 138663625175 3805137574 171650399 1520498 0 0 0 0 0 0 [rt8,rt4,rt6,rt4,rt0,rt1,rt4,rt6,rt1,rt1,rt4,rt1,rt6,rt2,rt8,rt2,rt12,rt4,rt12,rt821,rt898,(212035646,1209829),(130964885,2039848),rt822,rt133] [rt30,rt30,rt30,rt30,rt30,rt30,rt261,rt261,rt2,rt0,rt2,rt32,rt32,rt32,rt1,rt32,rt32,rt32,rt0,rt32,rt32,(119929653,2244270),(121915139,2206125),rt822,rt133],
quote90 11937 145298836651 383880970 195236773 1325025 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt0,rt10,rt2,rt0,rt0,rt0,rt1,rt0,rt823,rt824,(226633980,1127339),(139981620,1903981),rt825,rt826] [rt63,rt63,rt63,rt63,rt63,rt63,rt262,rt262,rt3,rt1,rt1,rt33,rt33,rt33,rt1,rt33,rt33,rt33,rt1,rt33,rt33,rt899,(130308812,2049734),rt825,rt826],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt4,rt6,rt6,rt50,rt2,rt1,rt8,rt1,rt2,rt1,rt2,rt0,rt4,rt4,rt0,rt1,rt2,rt827,rt78,rt2,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt4,rt1,rt0,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt0,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt1,rt0,rt3,rt0,rt3,rt10,rt4,rt2,rt4,rt3,rt3,rt3,rt2,rt2,rt0,rt828,rt829,(210558341,1218177),(130052421,2053597),rt830,rt831] [rt64,rt64,rt64,rt64,rt64,rt64,rt263,rt263,rt1,rt3,rt215,rt34,rt34,rt34,rt215,rt34,rt34,rt34,rt215,rt34,rt34,(113285662,2380685),(121065726,2222444),rt830,rt831],
quote90 11937 132217358060 1783988256 148735670 1778592 0 0 0 0 0 0 [rt1,rt1,rt3,rt2,rt2,(177280922,1473835),rt0,rt0,rt1,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt3,rt4,rt832,rt833,(212207519,1208858),(131071043,2038248),rt834,rt835] [rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt3,rt3,(253328617,982171),rt35,rt35,rt35,rt3,rt35,rt35,rt35,rt3,rt35,rt35,rt900,(122013961,2204226),rt834,rt835],
quote90 11937 128618952709 644921183 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt317,rt293,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt1,rt1,rt0,rt0,rt0,rt4,rt836,rt837,(209307685,1225244),(129279947,2065237),rt838,rt839] [rt17,rt17,rt17,rt17,rt17,rt17,rt265,rt265,rt1,(327786089,720383),rt221,rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt221,rt36,rt36,rt901,(120346630,2236259),rt838,rt839],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt1,rt0,rt4,rt0,rt0,(189104945,1375843),rt2,(295361293,834386),rt2,rt2,rt1,rt1,rt0,rt0,rt1,rt2,rt0,rt1,rt3,(143590308,1849604),(152573174,1734742),(214456444,1196150),(132460104,2017318),(130186877,2051571),(136186888,1961161)] [rt58,rt58,rt58,rt58,rt58,rt58,(77951530,3523898),(77951530,3523898),rt1,rt1,rt1,rt563,rt563,rt563,rt3,rt563,rt563,rt563,rt1,rt563,(122619556,2192591),(113237883,2381825),(123307037,2179383),(130186877,2051571),(136186888,1961161)]]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26556205834144832,45027201545082160,40383197504885672,52611868530021592,35215869546548072,48936555685122328,47143552215186512,54621913667959368⟩,⟨26556205446487768,41629021243311528,35958559782591544,47567523392357024,32355087396757792,44832115088429000,40892577812261376,49905753316874304⟩,⟨17431836534990146,32973429532861788,32640081410405604,39968693449682192,30324878602945116,37984921690769408,36063067301677312,42423070633179552⟩,⟨17431832635157834,31364734427986624,32640077510573292,39210113917714240,27733427399896844,37192036137986864,36063063401845000,41764750599033856⟩,⟨14817890524111152,29563498595465172,31257505657904184,37576032001161656,25747333005400176,35336184325931844,34860948544906524,40273775625169040⟩,⟨13359666028702114,29563497735420940,27969581771101316,35973524459978104,24505350045209432,34680196451061824,32462242439931484,38909809681947888⟩,⟨12530402482434224,26547982354320384,27969577671744396,34483997393857116,23395197185682728,32306768295295372,32116649058356856,37461773946643472⟩,⟨12530400810849528,26547980682735688,26039679101495932,33491993842330328,22489795955493988,31826867795296092,30610900335921896,36540279674781080⟩,⟨7255821762925942,25162930997607184,24109777498819556,32315079054308288,18467739973954536,30486559732166372,28353036015106688,35105445329446844⟩,⟨7255821523617294,23145228309320368,24109777259510908,31390537794662880,18467739734645888,29132326280664844,28353035775798040,34344610237818180⟩,⟨7255821279334350,23145228065037424,24109777015227964,31390537550379936,18467739490362944,29132326036381900,28353035531515096,34344609993535236⟩,⟨6672361397030889,21177963987953096,24109772825897348,30489105866220984,18398163637750176,27811944465163224,28353031342184480,33602791823192600⟩,⟨6672360510187709,21177963101109916,21203536700909760,28937247999666488,17529584807150012,27320537617045216,26287193309267004,32363545879615288⟩,⟨6672360120659541,14508689403077070,15391065835092770,21558175450841088,13186694698836924,20082783371793008,19826916045372336,24973406423378672⟩,⟨7552496140,5447730605112543,7358207635589341,12805930688205744,8094721134509706,13595163637214556,15452921217602906,20953363720307756⟩]
private theorem credit : claim92 p_18_16_16_0_0 mn introIndices startCap (flat92 55817957787324448) qs92 = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg 55817957787324448 ≤ 109324533044237774 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 vx1 109324533044237774 := approve _ lg mn tickets _ success 55817957787324448 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_18_16_16_0_0 109324533044237774 ≤ 113539613769351991 := by decide +kernel
end p_18_16_16_0_0_v
namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,12777867993,418313037],
![0,148720857448,29526637106,0],
![5578462235327,0,0,0],
vx0,
vx0,
![0,0,0,234655688],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,637205686275,130645215121,2491181966],
![10357130301306,0,0,0],
![0,560743421269,3604233009,0],
![29799712010230,0,33885231372,0],
![22461283544191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076815510,114304970663,18469751739,464366135]
  | some i => match i.val with
    | 1 => ![339162332628,51041092155,8669967088,546762873]
    | 3 => ![767455456988,58268899848,12751569894,270204070]
    | 4 => ![603370988662,54961492473,11187855120,342906949]
    | 5 => ![1614577609279,113673988163,15386827296,562667710]
    | 7 => ![1614577609279,113673988163,15573434266,562667710]
    | 9 => ![1696928709007,114296011979,16795400631,534894014]
    | 10 => ![1614577609279,113673988163,15386827296,562667710]
    | 12 => ![1732195421843,124255541323,16507715439,523246050]
    | 13 => ![1614577609279,113673988163,16578821764,562667710]
    | 15 => ![1832263357672,128993807979,20254755400,493614746]
    | 16 => ![2629595311672,137175929023,23037948241,367219794]
    | 17 => ![1614577609279,113673988163,15954821628,562667710]
    | 18 => ![1751575895359,114708830875,17138222724,516845170]
    | 23 => ![1841650786672,127744507755,17550817680,491019862]
    | 24 => ![1683267545934,125150124215,16041437780,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1018,rt725,rt0,rt1019,rt521,rt522,rt2,rt350,rt2,rt1,rt3,rt0,rt3,rt1,rt0,rt1,rt2,rt1,rt10,rt799,rt800,(288016224,860211),(196529113,1314314),rt789,rt445] [rt19,rt19,rt19,rt19,rt19,rt19,rt86,rt86,rt3,rt3,rt1,rt47,rt47,rt47,rt220,rt47,rt47,rt47,rt220,rt47,rt801,rt219,rt219,rt789,rt445],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,rt1,rt2,(203730361,1256759),rt802,rt803,rt10,rt351,rt0,rt2,rt0,rt0,rt1,rt4,rt1,rt0,rt2,rt1,rt4,rt804,rt805,(294464253,837540),(201372524,1274174),(141724513,1877719),(142704612,1862950)] [rt61,rt61,rt61,rt61,rt61,rt61,rt87,rt87,rt3,rt3,rt256,rt48,rt48,rt48,rt0,rt48,rt48,rt48,rt1,rt48,rt808,(119102733,2260157),(119365662,2255105),(141724513,1877719),(142704612,1862950)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt233,rt2,rt2,rt4,rt2,rt199,rt1,(207952799,1232899),rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt1,rt2,rt3,rt3,rt809,rt810,(291993930,846226),(199516951,1289552),(141236036,1885079),(142370428,1867986)] [rt13,rt13,rt13,rt13,rt13,rt13,rt257,rt257,(304421231,802532),rt3,rt1,rt49,rt49,rt49,rt1,rt49,rt49,rt49,rt1,rt49,rt813,(118103554,2279353),(118265752,2276237),(141236036,1885079),(142370428,1867986)],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt2,rt2,rt4,rt6,rt6,rt322,rt0,rt2,rt12,rt2,rt4,rt4,rt12,rt1,rt8,rt2,rt4,rt4,rt2,rt258,rt78,rt3,rt1130,rt309,rt310] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt0,rt4,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt219,rt902,rt309,rt310],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt4,rt0,rt2,rt4,rt1,rt0,rt0,rt2,rt1,rt10,rt2,rt1,rt2,rt1,rt1,rt2,rt0,rt815,rt78,(297824801,825725),rt1130,rt309,rt310] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt3,rt3,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt219,rt902,rt309,rt310],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt1124,rt1,rt4,rt0,rt3,(304638652,801768),rt1,rt0,rt10,rt1,rt4,rt3,rt4,rt3,rt1125,rt1126,rt3,(204606628,1251807),(142575888,1864890),(143287067,1854174)] [rt106,rt106,rt106,rt106,rt106,rt106,rt456,rt456,rt1,rt3,rt259,rt71,rt71,rt71,rt259,rt71,rt71,rt71,rt259,rt71,rt71,(116725931,2305820),(121282711,2218275),(142575888,1864890),(143287067,1854174)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt12,rt1,rt0,rt0,rt0,rt8,rt1,rt1,rt0,rt4,rt2,rt4,rt1,rt0,rt1,rt1,rt0,rt2,rt1,rt258,rt78,rt0,rt1130,rt309,rt310] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt1,rt2,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt1,rt9,rt9,rt219,rt902,rt309,rt310],
quote90 11937 124254627070 4429069556 139895822 1905274 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt2,rt1129,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt4,rt1,rt1,rt0,rt816,rt817,rt1,(205005445,1249554),(142680877,1863308),(143358893,1853091)] [rt62,rt62,rt62,rt62,rt62,rt62,rt260,rt260,rt2,rt2,rt160,rt31,rt31,rt31,rt160,rt31,rt31,rt31,rt160,rt31,rt31,(120428415,2234688),(121519114,2213733),(142680877,1863308),(143358893,1853091)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt12,rt6,rt6,rt6,rt2,rt12,rt6,rt2,rt0,rt0,rt2,rt4,rt4,rt0,rt6,rt8,rt2,rt4,rt820,rt78,rt1,rt1,rt309,rt310] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt4,rt1,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt219,rt902,rt309,rt310],
quote90 11937 128992922461 4177811744 171650399 1520498 0 0 0 0 0 0 [rt6,rt4,rt8,rt6,rt0,rt0,rt4,rt8,rt2,rt1,rt4,rt0,rt6,rt1,rt6,rt1,rt4,rt2,rt6,rt821,rt898,rt3,(206137078,1243159),(142978778,1858819),(143562698,1850020)] [rt30,rt30,rt30,rt30,rt30,rt30,rt261,rt261,rt0,rt0,rt0,rt32,rt32,rt32,rt1,rt32,rt32,rt32,rt0,rt32,rt32,(122189901,2200846),(122189901,2200846),(142978778,1858819),(143562698,1850020)],
quote90 11937 137175022011 868428622 195236773 1325025 0 0 0 0 0 0 [rt3,rt1,rt6,rt0,rt0,rt0,rt0,rt3,rt1,rt2,rt1,rt2,rt3,rt1,rt0,rt1,rt4,rt3,rt1,rt823,rt824,rt3,rt1,(145352425,1823052),(145186592,1825551)] [rt63,rt63,rt63,rt63,rt63,rt63,rt262,rt262,rt1,rt1,rt3,rt33,rt33,rt33,rt1,rt33,rt33,rt33,rt3,rt33,rt33,(125231640,2142408),(127534665,2098162),(145352425,1823052),(145186592,1825551)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt4,rt0,rt12,rt6,rt50,rt3,rt2,rt6,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt2,rt827,rt78,rt0,rt1130,rt309,rt310] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt1,rt0,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt219,rt902,rt309,rt310],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt0,rt1,rt1,rt3,rt1,rt0,rt3,rt2,rt10,rt3,rt0,rt4,rt2,rt1,rt3,rt3,rt2,rt1,rt0,rt828,rt829,(300296821,817033),(205224613,1248315),(142738572,1862439),(143398365,1852497)] [rt64,rt64,rt64,rt64,rt64,rt64,rt263,rt263,rt3,rt3,rt215,rt34,rt34,rt34,rt1,rt34,rt34,rt34,rt215,rt34,rt34,(116879387,2302872),(121649028,2211237),(142738572,1862439),(143398365,1852497)],
quote90 11937 127743675126 2030563837 148735670 1778592 0 0 0 0 0 0 [rt3,rt1,rt10,rt0,rt4,(177280922,1473835),rt0,(280400050,886989),rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt3,rt4,rt832,rt833,(300948629,814742),(206243236,1242560),(143006724,1858398),(143581817,1849732)] [rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt1,rt1,rt3,rt35,rt35,rt35,rt3,rt35,rt35,rt35,rt1,rt35,rt35,(121725487,2209768),(122252828,2199637),(143006724,1858398),(143581817,1849732)],
quote90 11937 125149334673 870970908 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt317,rt293,rt0,rt4,rt1,rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt836,rt837,(298564143,823125),(204452139,1252680),(142535219,1865503),(143259244,1854593)] [rt17,rt17,rt17,rt17,rt17,rt17,rt265,rt265,rt3,rt3,rt221,rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt221,rt36,rt36,(120761027,2228297),(121191136,2220034),(142535219,1865503),(143259244,1854593)],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt0,rt0,rt2,rt2,rt968,rt1,rt3,rt0,rt4,rt0,rt0,rt3,rt0,rt0,rt0,rt1,rt1,rt1,(142998205,1858526),(152069787,1740494),(302400342,809638),(207333684,1236398),(143293783,1854073),(143778204,1846773)] [rt22,rt22,rt22,rt22,rt22,rt22,rt840,rt840,rt3,rt1,rt3,rt122,rt122,rt122,rt3,rt122,rt122,rt122,rt3,rt122,(122214995,2200364),(116729235,2305757),(122899202,2187219),(143293783,1854073),(143778204,1846773)]]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748790275307208,42219785986244528,37575781946048048,49804452971183968,32408453987710444,46129140126284704,44336136656348896,51814498109121744⟩,⟨23748789887979756,38821605684803512,33151144224083532,44760107833849016,29547671838249780,42024699529920992,38085162253753360,47098337758366288⟩,⟨21753140454307852,29342932860473752,29832665851895872,37161277891172480,27517463044435388,35177506132259676,33255651743167580,39615655074669832⟩,⟨14624413425923446,28557315218752236,29832658301338896,36402694708479848,24926008190662448,34384616928752468,33255644192610604,38957331389799464⟩,⟨12010467433068832,26756075504422852,28450082566861860,34768608910119340,22939909914357856,32528761234889512,32053525453864200,37466352534126720⟩,⟨10552243199193062,26756074905912044,25162158941592448,33166101630469236,21697927215700568,31872773621552952,29654819610422616,36102386852439000⟩,⟨9722975822566368,23740555694452552,25162151011876568,31676570733989292,20587770525814900,29499341635427536,29309222398489036,34654347286775624⟩,⟨9722970048399052,23740549920285236,23232248339045476,30684563079879880,19682365193043540,29019437032845644,27803469573471448,33732848912330640⟩,⟨4448386652313776,22355495886995008,21302342388207372,29507643943696108,15660304863342368,27679124621554204,25545600904494516,32298010218834672⟩,⟨4448386377352228,20337793163055296,21302342113245824,28583102648397796,15660304588380820,26324891134399772,25545600629532968,31537175091553108⟩,⟨4448386066783652,20337792852486720,21302341802677248,28583102337829220,15660304277812244,26324890823831196,25545600318964392,31537174780984532⟩,⟨3864922255195885,18370524846118092,21302333684062332,27681666724385968,15590724495915172,25004505323328220,25545592200349476,30795352681357596⟩,⟨3864920925616489,18370523516538696,18396097116338528,26129808415095256,14722145222578792,24513098032474000,23479753724695780,29556106295044064⟩,⟨3864920536206065,11701249818623584,12583626250639288,18750735866387620,10379255114383446,17275343787339530,17019476460918852,22165966838925204⟩,⟨10815766924,5116571320066411,6085703421251287,11202263925550774,6891660219713442,12060231544766336,12977352825197802,18145924150250696⟩]
private theorem credit : claim92 p_19_0_0_0_0 mn introIndices startCap (flat92 53010542019310016) qs92 = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg 53010542019310016 ≤ 110055722517523547 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 vx1 110055722517523547 := approve _ lg mn tickets _ success 53010542019310016 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_0_0_0_0 110055722517523547 ≤ 113983805749794560 := by decide +kernel
end p_19_0_0_0_0_v
namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,23479877298,418313037],
![0,0,0,234655688],
![2974745889529,148720857448,17317883638,0],
![2603716345799,0,0,0],
![0,0,1506744163,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1812664355,125130772289,2537963841],
![7065722895244,574026323417,0,0],
![0,17254258912,30962751828,0],
![30506618134902,604855860861,0,0],
vx33] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076829872,114304913504,18469751739,464365240]
  | some i => match i.val with
    | 1 => ![339162332627,51041092155,8669967088,546762873]
    | 3 => vx18
    | 4 => ![603370988661,54961492473,11187855111,342906949]
    | 5 => ![1614577631854,113674012170,15386827296,562667710]
    | 7 => ![1614577631854,113674012170,15573434266,562667710]
    | 9 => ![1696928713438,114295970496,16795400631,534894014]
    | 10 => ![1614577631854,113674012170,15386827296,562667710]
    | 12 => ![1732195421842,121769734176,16507715445,523246050]
    | 13 => ![1614577631854,113674012170,16578821764,562667710]
    | 15 => ![1832263357671,128877410964,20254755400,493614746]
    | 16 => ![2629595311671,134956559940,23037947604,367219794]
    | 17 => ![1614577631854,113674012170,15954821628,562667710]
    | 18 => ![1751575895358,114708825042,17138222489,516845170]
    | 23 => ![1841650786671,123876155850,17550817680,491019862]
    | 24 => ![1683267548746,120828145332,16041437780,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt725,(183619641,1421302),rt4,rt521,rt522,rt2,rt350,rt4,rt3,rt2,rt3,rt0,rt3,rt1,rt1,rt0,rt2,rt2,rt799,rt800,rt1108,rt1109,rt449,rt450] [rt19,rt19,rt19,rt19,rt19,rt19,rt86,rt86,rt1,rt1,rt1,rt47,rt47,rt47,rt220,rt47,rt47,rt47,rt220,rt47,rt801,rt70,rt70,rt449,rt450],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,(216874259,1182488),rt2,(203730361,1256759),rt802,rt803,rt1,rt351,rt0,rt4,rt4,rt0,rt0,rt1,rt0,rt10,rt2,rt2,rt1,rt804,rt805,rt3,(164151198,1602442),rt1131,rt1132] [rt61,rt61,rt61,rt61,rt61,rt61,rt87,rt87,rt1,rt3,rt256,rt48,rt48,rt48,rt256,rt48,rt48,rt48,rt256,rt48,rt808,rt896,(116405733,2311972),rt1131,rt1132],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt4,rt2,rt0,rt294,rt199,rt2,rt1,rt0,rt1,rt1,rt0,rt3,rt1,rt0,rt4,rt0,rt1,rt1,rt809,rt810,(262760950,949007),(162295625,1623645),rt1133,rt1134] [rt13,rt13,rt13,rt13,rt13,rt13,rt257,rt257,rt3,rt3,rt323,rt49,rt49,rt49,rt1,rt49,rt49,rt49,rt1,rt49,rt813,rt897,(115089877,2337640),rt1133,rt1134],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt4,rt4,rt2,rt4,rt322,rt2,rt6,rt12,rt0,rt4,rt1,rt4,rt1,rt8,rt2,rt8,rt8,rt12,rt258,rt78,rt3,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt1,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt4,rt9,rt9,rt903,rt312,rt130,rt131],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,rt107,rt2,rt0,rt1,rt2,rt3,rt3,rt4,rt1,rt1,rt0,rt0,rt0,rt2,rt815,rt78,(269493508,925336),rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt3,rt3,rt105,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt1,rt9,rt9,rt903,rt312,rt130,rt131],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,rt1124,rt4,rt2,rt0,rt3,rt3,rt3,rt0,rt3,rt3,rt1,rt3,rt2,rt10,rt1125,rt1126,rt3,(167385302,1565487),(134881859,1980826),(138827287,1921375)] [rt106,rt106,rt106,rt106,rt106,rt106,rt456,rt456,(274767551,906793),rt3,rt259,rt71,rt71,rt71,rt259,rt71,rt71,rt71,rt259,rt71,rt71,(115169866,2335731),(118699157,2267910),(134881859,1980826),(138827287,1921375)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt12,rt1,rt2,rt0,rt0,rt8,rt0,rt2,rt0,rt6,rt1,rt6,rt4,rt0,rt4,rt0,rt0,rt2,rt2,rt258,rt78,rt1,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt2,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt1,rt9,rt9,rt903,rt312,rt130,rt131],
quote90 11937 121768876289 4523537582 139895822 1905274 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt4,rt1129,rt2,rt1,rt2,rt1,rt1,rt0,rt3,rt0,rt0,rt2,rt0,rt3,rt0,rt816,rt817,rt1,(167784119,1560930),rt1135,rt1136] [rt62,rt62,rt62,rt62,rt62,rt62,rt260,rt260,rt1,rt1,rt160,rt31,rt31,rt31,rt160,rt31,rt31,rt31,rt160,rt31,rt31,(117535378,2290269),(118981973,2262477),rt1135,rt1136],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt21,rt2,rt6,rt2,rt8,rt4,rt8,rt2,rt0,rt12,rt1,rt6,rt1,rt21,rt6,rt0,rt0,rt820,rt78,rt1,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt0,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt903,rt312,rt130,rt131],
quote90 11937 128876617983 4182293701 171650399 1520498 0 0 0 0 0 0 [rt2,rt6,rt6,rt12,rt2,rt1,rt0,rt6,rt0,rt2,rt2,rt0,rt2,rt1,rt4,rt0,rt12,rt6,rt2,rt821,rt2,rt3,(168915752,1547999),rt1137,rt1138] [rt30,rt30,rt30,rt30,rt30,rt30,rt261,rt261,rt0,rt4,rt2,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt2,rt32,rt32,rt1139,rt1139,rt1137,rt1138],
quote90 11937 134955737223 1000798609 195236773 1325025 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt2,rt0,rt1,rt0,rt3,rt0,rt1,rt1,rt0,rt3,rt0,rt823,rt824,(288077446,859996),(177932486,1468435),rt1140,rt1141] [rt63,rt63,rt63,rt63,rt63,rt63,rt262,rt262,rt3,rt3,rt3,rt33,rt33,rt33,rt1,rt33,rt33,rt33,rt3,rt33,rt33,rt899,(126178558,2124215),rt1140,rt1141],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt0,rt12,rt2,rt50,rt2,rt0,rt4,rt6,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt4,rt0,rt827,rt78,rt0,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt0,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt903,rt312,rt130,rt131],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt1,rt2,rt4,rt3,rt0,rt0,rt3,rt2,rt3,rt3,rt2,rt1,rt0,rt3,rt3,rt3,rt2,rt0,rt0,rt828,rt829,rt3,(168003287,1558425),rt1142,rt1143] [rt64,rt64,rt64,rt64,rt64,rt64,rt263,rt263,rt1,rt1,rt215,rt34,rt34,rt34,rt215,rt34,rt34,rt34,rt215,rt34,rt34,(115301114,2333194),(119137393,2259491),rt1142,rt1143],
quote90 11937 123875270156 2243778368 148735670 1778592 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt1,rt0,rt0,rt3,rt2,rt1,rt0,rt2,rt2,rt0,rt0,rt0,rt2,rt1,rt0,rt832,rt833,(273650985,910719),(169021910,1546786),rt1144,rt1145] [rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt3,rt10,rt3,rt35,rt35,rt35,rt1,rt35,rt35,rt35,rt1,rt35,rt35,rt900,(119859737,2245613),rt1144,rt1145],
quote90 11937 120827295746 1152556863 135944316 1964816 0 0 0 0 0 0 [rt1,rt3,rt1,rt235,rt317,rt293,rt2,rt1,rt2,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt2,rt1,rt836,rt837,(270751151,920914),(167230813,1567252),rt1146,rt1147] [rt17,rt17,rt17,rt17,rt17,rt17,rt265,rt265,rt3,rt3,rt221,rt36,rt36,rt36,rt221,rt36,rt36,rt36,rt221,rt36,rt36,rt901,(118589603,2270015),rt1146,rt1147],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt3,rt4,rt1,rt0,rt0,rt3,rt1,(142998205,1858526),(152069787,1740494),(275416450,904511),(170112358,1534325),(135599754,1970008),(139318424,1913974)] [rt22,rt22,rt22,rt22,rt22,rt22,rt840,rt840,rt3,rt1,rt1,rt122,rt122,rt122,rt1,rt122,rt122,rt122,rt3,rt122,(122214995,2200364),rt6,(120633014,2230757),(135599754,1970008),(139318424,1913974)]]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748790139020852,42219785849958176,37575781809761696,49804452834897616,32408453851424092,46129139989998352,44336136520062544,51814497972835392⟩,⟨23748789751699116,38821605548522880,33151144087802896,44760107697568384,29547671701969144,42024699393640352,38085162117472720,47098337622085648⟩,⟨21753140318829208,29342932724995104,29832665716417232,37161277755693840,27517462908956748,35177505996781032,33255651607688940,39615654939191184⟩,⟨14624411337748294,28557313130577084,29832656213163752,36402692620304704,24926006102487304,34384614840577316,33255642104435460,38957329301624320⟩,⟨12010463263980768,26756071335334788,28450078397773796,34768604741031276,22939905745269792,32528757065801448,32053521284776136,37466348365038656⟩,⟨10552239269935496,26756070976654188,25162155012334592,33166097701211380,21697923286442712,31872769692295096,29654815681164760,36102382923181184⟩,⟨9722969846243818,23740549718129964,25162145035553980,31676564757666704,20587764549492312,29499335659104948,29309216422166448,34654341310453064⟩,⟨9722969288099286,23740549159985432,23232247578745676,30684562319580076,19682364432743736,29019436272545836,27803468813171644,33732848152030832⟩,⟨4448383585437350,22355492820118584,21302339321330960,29507640876819688,15660301796465942,27679121554677772,25545597837618096,32298007151958248⟩,⟨4448383310479070,20337790096182136,21302339046372680,28583099581524652,15660301521507662,26324888067526612,25545597562659816,31537172024679948⟩,⟨4448383066196130,20337789851899196,21302338802089740,28583099337241712,15660301277224722,26324887823243672,25545597318376876,31537171780397008⟩,⟨3864917143960451,18370519734882656,21302328572826912,27681661613150544,15590719384679740,25004500212092784,25545587089114048,30795347570122168⟩,⟨3864915895832571,18370518486754776,18396092086554624,26129803385311352,14722140192794874,24513093002690080,23479748694911868,29556101265260152⟩,⟨3864915506424095,11701244788841666,12583621220857326,18750730836605652,10379250084601476,17275338757557562,17019471431136888,22165961809143240⟩,⟨5784803916,5116566289103403,6085698390288279,11202258894587766,6891655188750434,12060226513803328,12977347794234794,18145919119287688⟩]
private theorem credit : claim92 p_19_16_0_0_0 mn introIndices startCap (flat92 53010541883005584) qs92 = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg 53010541883005584 ≤ 107795994095382438 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 vx1 107795994095382438 := approve _ lg mn tickets _ success 53010541883005584 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_16_0_0_0 107795994095382438 ≤ 111724077327653451 := by decide +kernel
end p_19_16_0_0_0_v
namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,6607499550,418313037],
![0,148720857448,26129516066,0],
![2810661293183,0,0,0],
![2767800942145,0,0,234655688],
![0,0,9567489483,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1812664355,1258804924,2613029087],
![3709803665998,498029914465,123871937659,0],
![0,35923477703,13460192247,0],
![32017891965978,662183051021,8908412132,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076841404,114304895507,18469751755,464365219]
  | some i => match i.val with
    | 1 => ![339162344145,51041092155,8669967088,546762873]
    | 3 => vx18
    | 4 => vx17
    | 5 => vx6
    | 7 => vx34
    | 9 => ![1692039158671,116196679138,17339548092,536508830]
    | 10 => vx6
    | 12 => ![1732195421842,124255438222,16507715439,523246050]
    | 13 => ![1614577609278,113673939718,16578821764,562667710]
    | 15 => ![1832263357671,138664467106,20254755820,493614746]
    | 16 => vx35
    | 17 => ![1614577609278,113673939718,15954821594,562667710]
    | 18 => ![1751575911016,114708786790,17138222489,516845170]
    | 23 => ![1841650786671,132218219218,17550817680,491019862]
    | 24 => ![1683267580144,128619786226,16041437780,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1018,rt725,rt2,rt1019,rt521,rt522,rt0,rt350,rt2,rt3,rt0,rt0,rt4,rt3,rt3,rt1,rt0,rt1,rt2,rt799,rt800,rt1120,rt1121,rt183,rt133] [rt19,rt19,rt19,rt19,rt19,rt19,rt86,rt86,rt1,rt1,rt1,rt47,rt47,rt47,rt220,rt47,rt47,rt47,rt220,rt47,rt801,rt70,rt70,rt183,rt133],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt0,rt2,rt0,rt802,rt803,rt3,rt351,rt2,rt2,rt0,rt1,rt2,rt0,rt0,rt10,rt0,rt4,rt0,rt804,rt805,(204321706,1253417),(126200331,2123797),rt806,rt807] [rt61,rt61,rt61,rt61,rt61,rt61,rt87,rt87,rt3,rt3,rt256,rt48,rt48,rt48,rt256,rt48,rt48,rt48,rt256,rt48,rt808,rt896,(117479818,2291336),rt806,rt807],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt233,rt2,rt2,rt2,rt294,rt199,rt2,(207952799,1232899),rt3,rt0,(279314385,890806),rt0,rt1,rt0,rt2,rt0,rt3,rt1,rt1,rt809,rt810,(201317484,1274630),(124344758,2159447),rt811,rt812] [rt13,rt13,rt13,rt13,rt13,rt13,rt257,rt257,rt1,rt3,rt323,rt49,rt49,rt49,rt1,rt49,rt49,rt49,rt1,rt49,rt813,rt897,(115752466,2324522),rt811,rt812],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt8,rt6,rt2,rt6,rt12,rt322,rt4,rt4,rt4,rt1,rt4,rt0,rt4,rt0,rt8,rt8,rt6,rt6,rt6,rt258,rt78,rt814,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt1,rt2,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt2,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt0,rt107,rt2,rt1,rt2,rt1,rt3,rt3,rt2,rt10,rt1,rt0,rt0,rt0,rt0,rt815,rt78,rt814,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt3,rt3,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 116195848559 4921087047 146945252 1799051 0 0 0 0 0 0 [rt1,rt4,rt1,rt1,rt4,(175146889,1491521),rt2,rt0,rt0,rt3,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt1,rt10,(140338902,1898598),(147379422,1794090),(209468282,1224336),(129379140,2063743),(129375816,2063793),(135632014,1969522)] [rt841,rt841,rt841,rt841,rt841,rt841,(69193544,3984549),(69193544,3984549),rt3,rt3,(248519191,1003674),rt457,rt457,rt457,(248519191,1003674),rt457,rt457,rt457,(248519191,1003674),rt457,rt457,(113737957,2369894),(120438970,2234485),(129375816,2063793),(135632014,1969522)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt2,rt4,rt0,rt0,rt2,rt8,rt2,rt4,rt2,rt2,rt1,rt2,rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt258,rt78,rt0,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt1,rt1,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 124254627070 4429069556 139895822 1905274 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,rt1129,rt1,rt3,rt1,rt0,rt3,rt0,rt1,rt2,rt4,rt0,rt2,rt10,rt1,rt816,rt817,(210203502,1220182),(129833252,2056900),rt818,rt819] [rt62,rt62,rt62,rt62,rt62,rt62,rt260,rt260,rt2,rt2,rt160,rt31,rt31,rt31,rt160,rt31,rt31,rt31,rt160,rt31,rt31,(116067692,2318466),(120861702,2226363),rt818,rt819],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt4,rt6,rt4,rt4,rt4,rt2,rt6,rt0,rt4,rt8,rt0,rt12,rt1,rt8,rt12,rt0,rt0,rt820,rt78,rt1,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt2,rt1,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 138663625175 3805137574 171650399 1520498 0 0 0 0 0 0 [rt6,rt4,rt4,rt6,rt1,rt1,rt0,rt8,rt0,rt1,rt4,rt0,rt4,rt0,rt0,rt2,rt2,rt12,rt8,rt821,rt898,(212035646,1209829),(130964885,2039848),rt822,rt1148] [rt30,rt30,rt30,rt30,rt30,rt30,rt261,rt261,rt2,rt0,rt1,rt32,rt32,rt32,rt1,rt32,rt32,rt32,rt0,rt32,rt32,(119929653,2244270),(121915139,2206125),rt822,rt1148],
quote90 11937 145298836651 383880970 195236773 1325025 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt1,rt2,rt1,rt3,rt1,rt0,rt2,rt0,rt3,rt0,rt0,rt0,rt1,rt1,rt2,rt823,rt824,(226633980,1127339),(139981620,1903981),rt825,rt826] [rt63,rt63,rt63,rt63,rt63,rt63,rt262,rt262,rt3,rt0,rt3,rt33,rt33,rt33,rt3,rt33,rt33,rt33,rt3,rt33,rt33,rt899,(130308812,2049734),rt825,rt826],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt1,rt2,rt2,rt2,rt0,rt4,rt6,rt4,rt2,rt0,rt1,rt2,rt0,rt4,rt0,rt0,rt0,rt827,rt78,rt1,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt1,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt0,rt0,rt3,rt0,rt3,rt3,rt1,rt0,rt2,rt3,rt3,rt1,rt0,rt0,rt1,rt828,rt829,(210558341,1218177),(130052421,2053597),rt830,rt831] [rt64,rt64,rt64,rt64,rt64,rt64,rt263,rt263,rt1,rt3,rt215,rt34,rt34,rt34,rt215,rt34,rt34,rt34,rt215,rt34,rt34,(113285662,2380685),(121065726,2222444),rt830,rt831],
quote90 11937 132217358060 1783988256 148735670 1778592 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt0,(177280922,1473835),rt2,rt1,rt2,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt1,rt0,rt832,rt833,(212207519,1208858),(131071043,2038248),rt834,rt835] [rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt1,rt1,rt1,rt35,rt35,rt35,rt3,rt35,rt35,rt35,(253328617,982171),rt35,rt35,rt900,(122013961,2204226),rt834,rt835],
quote90 11937 128618952709 644921183 135944316 1964816 0 0 0 0 0 0 [rt1,rt3,rt1,rt235,rt317,rt293,rt1,rt2,rt0,rt1,rt4,rt2,rt0,rt4,rt0,rt2,rt0,rt2,rt0,rt836,rt837,(209307685,1225244),(129279947,2065237),rt838,rt839] [rt17,rt17,rt17,rt17,rt17,rt17,rt265,rt265,rt3,rt3,rt1,rt36,rt36,rt36,rt221,rt36,rt36,rt36,rt1,rt36,rt36,rt901,(120346630,2236259),rt838,rt839],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt1,rt968,rt1,(292145014,845695),rt1,rt2,(313269328,771423),rt4,rt1,rt0,rt2,rt0,rt0,rt3,rt1,(142998205,1858526),(152069787,1740494),(213972984,1198882),(132161492,2021817),(130108267,2052756),(136133109,1961972)] [rt22,rt22,rt22,rt22,rt22,rt22,rt840,rt840,rt3,rt3,rt3,rt122,rt122,rt122,rt3,rt122,rt122,rt122,rt3,rt122,(122214995,2200364),(113162884,2383614),(123029059,2184724),(130108267,2052756),(136133109,1961972)]]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748760528062772,42219756239000096,37575752198803616,49804423223939536,32408424240466004,46129110379040256,44336106909104448,51814468361877296⟩,⟨23748760140741028,38821575937564784,33151114476844800,44760078086610288,29547642091011048,42024669782682256,38085132506514624,47098308011127552⟩,⟨21753110707070832,29342903113236728,29832636104658856,37161248143935464,27517433297198372,35177476385022660,33255621995930568,39615625327432808⟩,⟨14624387329411094,28557289122239884,29832632204826552,36402668611967504,24925982094150108,34384590832240124,33255618096098264,38957305293287120⟩,⟨12010445218364416,26756053289718436,28450060352157444,34768586695414924,22939887699653440,32528739020185108,32053503239159788,37466330319422304⟩,⟨10552220460571974,26756052167290956,25162136202971360,33166078891848148,21697904477079480,31872750882931868,29654796871801528,36102364113817936⟩,⟨9722956914304272,23740536786190432,25162132103614444,31676551825727168,20587751617552776,29499322727165416,29309203490226912,34654328378513516⟩,⟨9722955242734508,23740535114620668,23232233533380908,30684548274215308,19682350387378968,29019422227181076,27803454767806876,33732834106666064⟩,⟨4448376195224450,22355485429905700,21302331931118060,29507633486606788,15660294406253042,27679114164464888,25545590447405196,32297999761745348⟩,⟨4448375920243486,20337782705946568,21302331656137096,28583092191289068,15660294131272078,26324880677291040,25545590172424232,31537164634444364⟩,⟨4448375675960550,20337782461663632,21302331411854160,28583091947006132,15660293886989142,26324880433008104,25545589928141296,31537164390161428⟩,⟨3864915805970211,18370518396892428,21302327234836672,27681660275160304,15590718046689500,25004498874102556,25545585751123808,30795346232131928⟩,⟨3864914919180215,18370517510102432,18396091109902264,26129802408658996,14722139216142518,24513092026037736,23479747718259512,29556100288607796⟩,⟨1193791179072480,12431629103396092,12583620244204970,18750729859953300,10379249107949120,17275337780905210,17019470454484532,22165960832490884⟩,⟨4794964404,5116565299263891,6085697400448767,11202257904748254,6891654198910922,12060225523963816,12977346804395282,18145918129448176⟩]
private theorem credit : claim92 p_19_16_16_0_0 mn introIndices startCap (flat92 53010512480235360) qs92 = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg 53010512480235360 ≤ 106515257421990434 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 vx1 106515257421990434 := approve _ lg mn tickets _ success 53010512480235360 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_16_16_0_0 106515257421990434 ≤ 110443340654261447 := by decide +kernel
end p_19_16_16_0_0_v
namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,241009807537,4271918061,642504627],
![0,0,38032587038,0],
![2607027023113,0,0,0],
![2971435212215,0,0,0],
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
![0,1657630175,1258804924,0],
![7065722895244,574456306475,123871967365,2532692506],
![0,15811606555,30962751827,0],
![30506618134902,606023564341,0,0],
vx33] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209671,114029943336,17927271964,480100673]
  | some i => match i.val with
    | 1 => ![339162332627,51041091099,8669967088,546762873]
    | 3 => vx18
    | 4 => vx17
    | 5 => ![1614577631854,113673967213,15386827296,562667710]
    | 7 => ![1614577631854,113673967213,15573434266,562667710]
    | 9 => ![1696211734912,114574707571,16875198492,535130754]
    | 10 => ![1614577631854,113673967213,15386827296,562667710]
    | 12 => ![1732195421842,121494785299,16507715445,523246050]
    | 13 => ![1614577631854,113673967213,16578821764,562667710]
    | 15 => ![1832263357671,128602462087,20254755400,493614746]
    | 16 => ![2629595311671,134681611063,23037947604,367219794]
    | 17 => ![1614577631854,113673967213,15954821628,562667710]
    | 18 => ![1751575895358,114708774803,17138222489,516845170]
    | 23 => ![1841650786671,123601206973,17550817680,491019862]
    | 24 => ![1683267548746,120553196455,16041437780,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1018,rt725,(183619641,1421302),rt4,rt521,rt522,rt0,rt2,rt2,rt1,rt1,rt3,rt2,rt3,rt3,rt1,rt0,rt0,rt1,rt799,rt800,rt1108,rt1109,rt449,rt450] [rt19,rt19,rt19,rt19,rt19,rt19,rt86,rt86,rt1,rt3,rt220,rt47,rt47,rt47,rt220,rt47,rt47,rt47,rt1,rt47,rt801,rt70,rt70,rt449,rt450],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt1,rt0,rt1,rt802,rt803,rt1,rt1,rt1,rt1,rt2,rt1,rt4,rt1,rt1,rt3,rt0,rt0,rt0,rt804,rt805,rt3,(164151198,1602442),rt1131,rt1132] [rt61,rt61,rt61,rt61,rt61,rt61,rt87,rt87,rt1,rt3,rt256,rt48,rt48,rt48,rt1,rt48,rt48,rt48,rt256,rt48,rt808,rt896,(116405733,2311972),rt1131,rt1132],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt233,rt2,rt1,rt0,rt294,rt199,rt0,(207952799,1232899),rt0,rt3,rt3,rt0,rt3,rt2,rt0,rt1,rt0,rt1,rt1,rt809,rt810,(262760950,949007),(162295625,1623645),rt1133,rt1134] [rt13,rt13,rt13,rt13,rt13,rt13,rt257,rt257,rt1,rt3,rt323,rt49,rt49,rt49,rt323,rt49,rt49,rt49,rt323,rt49,rt813,rt897,(115089877,2337640),rt1133,rt1134],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt12,rt8,rt4,rt2,rt8,rt322,(245734271,1019411),rt4,rt2,rt0,rt8,rt0,rt8,rt0,rt0,rt6,rt12,rt21,rt4,rt258,rt78,rt3,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt1,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt4,rt9,rt9,rt904,rt312,rt130,rt131],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt2,rt4,rt0,rt4,rt107,rt0,rt1,rt0,rt0,rt3,rt3,rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt815,rt78,rt3,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt3,rt3,rt0,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt105,rt9,rt9,rt904,rt312,rt130,rt131],
quote90 11937 114573895088 4980234651 143010086 1858347 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt3,rt1,rt10,rt1,rt3,rt3,rt0,rt3,rt2,rt1,(139246315,1915061),(147458967,1793181),rt1,(167377193,1565579),(134879725,1980858),(138825827,1921397)] [rt842,rt842,rt842,rt842,rt842,rt842,(69327677,3976195),(69327677,3976195),rt3,rt3,(248653324,1002917),rt458,rt458,rt458,(248653324,1002917),rt458,rt458,rt458,(248653324,1002917),rt458,rt458,(115345696,2332337),(118693407,2268021),(134879725,1980858),(138825827,1921397)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt2,rt1,rt4,rt1,rt2,rt4,rt0,rt0,rt2,rt4,rt0,rt4,rt0,rt1,rt2,rt1,rt1,rt2,rt0,rt258,rt78,rt1,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt1,rt0,rt1,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt1,rt9,rt9,rt904,rt312,rt130,rt131],
quote90 11937 121493927412 4533986690 139895822 1905274 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt2,rt4,rt2,rt3,rt1,rt1,rt1,rt0,rt3,rt0,rt2,rt2,rt0,rt3,rt0,rt816,rt817,rt3,(167784119,1560930),rt1135,rt1136] [rt62,rt62,rt62,rt62,rt62,rt62,rt260,rt260,rt2,rt0,rt160,rt31,rt31,rt31,rt160,rt31,rt31,rt31,rt160,rt31,rt31,(117535378,2290269),(118981973,2262477),rt1135,rt1136],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt2,rt4,rt2,rt115,rt4,rt4,rt6,rt0,rt2,rt8,rt4,rt6,rt2,rt2,rt2,rt2,rt1,rt820,rt78,rt2,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt4,rt1,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt904,rt312,rt130,rt131],
quote90 11937 128601669105 4192889244 171650399 1520498 0 0 0 0 0 0 [rt4,rt6,rt4,rt12,rt1,rt1,rt2,rt6,rt4,rt2,rt6,rt4,rt4,rt2,rt12,rt0,rt4,rt6,rt8,rt821,rt898,rt3,(168915752,1547999),rt1137,rt1138] [rt30,rt30,rt30,rt30,rt30,rt30,rt261,rt261,rt1,rt0,rt1,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt2,rt32,rt32,rt1139,rt1139,rt1137,rt1138],
quote90 11937 134680788345 1017198027 195236773 1325025 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt0,rt2,rt0,rt3,rt0,rt0,rt0,rt0,rt10,rt2,rt1,rt4,rt2,rt3,rt0,rt823,rt824,(288077446,859996),(177932486,1468435),rt1140,rt1141] [rt63,rt63,rt63,rt63,rt63,rt63,rt262,rt262,rt3,rt3,rt3,rt33,rt33,rt33,rt3,rt33,rt33,rt33,rt1,rt33,rt33,rt899,(126178558,2124215),rt1140,rt1141],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt1,rt6,rt4,rt50,rt1,rt0,rt6,rt0,rt1,rt0,rt0,rt0,rt1,rt12,rt2,rt0,rt0,rt827,rt78,rt2,rt311,rt130,rt131] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt2,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt904,rt312,rt130,rt131],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,rt4,rt3,rt4,rt1,rt3,rt1,rt2,rt0,rt3,rt3,rt1,rt0,rt0,rt0,rt828,rt829,rt3,(168003287,1558425),rt1142,rt1143] [rt64,rt64,rt64,rt64,rt64,rt64,rt263,rt263,rt1,rt10,rt215,rt34,rt34,rt34,rt1,rt34,rt34,rt34,rt1,rt34,rt34,(115388115,2331522),(119137393,2259491),rt1142,rt1143],
quote90 11937 123600321278 2258932700 148735670 1778592 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt0,rt0,rt1,rt3,rt1,rt0,rt2,rt0,rt1,rt2,rt0,rt0,rt1,rt1,rt0,rt832,rt833,rt3,(169021910,1546786),rt1144,rt1145] [rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt3,rt1,rt1,rt35,rt35,rt35,rt1,rt35,rt35,rt35,rt3,rt35,rt35,rt900,(119859737,2245613),rt1144,rt1145],
quote90 11937 120552346868 1170470108 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt235,rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt836,rt837,(270751151,920914),(167230813,1567252),rt1146,rt1147] [rt17,rt17,rt17,rt17,rt17,rt17,rt265,rt265,rt1,(327786089,720383),rt221,rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt221,rt36,rt36,rt901,(118589603,2270015),rt1146,rt1147],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,rt970,rt0,rt3,rt4,rt2,rt3,rt4,rt3,rt2,rt0,rt2,rt0,rt3,rt3,(141721782,1877760),(150984615,1752894),(274374233,908176),(169468628,1541681),(135430293,1972562),(139202490,1915721)] [rt45,rt45,rt45,rt45,rt45,rt45,rt1149,rt1149,rt1,rt3,rt3,rt216,rt216,rt216,rt3,rt216,rt216,rt216,rt3,rt216,(121342867,2217119),rt6,(120176521,2239527),(135430293,1972562),(139202490,1915721)]]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087294019276412,40558289730213728,35914285690017248,48142956715153168,30746957731679644,44467643870253904,42674640400318096,50153001853090944⟩,⟨22087293631954668,37160109428778416,31489647968058440,43098611577823920,27886175582224688,40363203273895904,36423665997728272,45436841502341184⟩,⟨12962924720457036,28504517718328680,28171169595872496,35499781635149096,25855966788412012,33516009876236300,31594155487144208,37954158818646448⟩,⟨12962918605073164,26895820397901956,28171163480488624,34741199887629580,23264513369812180,32723122107902200,31594149371760336,37295836568949184⟩,⟨10348974133620126,25094582204974148,26788589267413160,33107115610670640,21278416614909152,30867267935440824,30392032154415504,35804859234678020⟩,⟨8890749659142147,25094581365860768,23500665401541180,31504608090417964,20036433675649296,30211280081501688,27993326070371352,34440893312387756⟩,⟨8061483790020547,22079063661906708,23500658979330720,30015078701443444,18926278493269056,27837849602881692,27647730365943184,32992855254229796⟩,⟨8061483231876015,22079063103762176,21570761522522416,29023076263356816,18020878376520484,27357950216322580,26141982756948388,32071362095807592⟩,⟨2786901564689305,20694010799370516,19640857300582888,27846158856071612,13998819775717892,26017639533929712,23884115816870028,30636525131210192⟩,⟨2786901289731029,18676308075434076,19640857025624612,26921617560776584,13998819500759616,24663406046778552,23884115541911752,29875690003931896⟩,⟨2786901045448093,18676307831151140,19640856781341676,26921617316493648,13998819256476680,24663405802495616,23884115297628816,29875689759648960⟩,⟨2203438769584760,16709041360506958,19640850198451204,26020183238774836,13929241010304048,23343021837717084,23884108714738344,29133869195746472⟩,⟨2203438115281860,16709040706204058,16734614306003898,24468325604760624,13060662412244162,22851615222139360,21818270914361144,27894623484709432⟩,⟨4821163440,10642268193172442,10922143440306588,17089253056054936,8717772304050745,15613860977006824,15357993650586146,20504484028592508⟩,⟨4713314674,4922485172160170,5373615993508941,10296096452354436,6137866402398504,11110830058542688,11511477682592772,16484441338736954⟩]
private theorem credit : claim92 p_19_17_0_0_0 mn introIndices startCap (flat92 51349045527804816) qs92 = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg 51349045527804816 ≤ 106126907329049454 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 vx1 106126907329049454 := approve _ lg mn tickets _ success 51349045527804816 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_17_0_0_0 106126907329049454 ≤ 109906003374170523 := by decide +kernel
end p_19_17_0_0_0_v
namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,6607499550,418313037],
![0,0,35697005549,0],
![3910655499421,24048216437,0,0],
![1667806735907,0,0,0],
![0,0,0,224191590],
![0,124672641011,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,499842578820,125130742583,0],
![3709803665998,0,0,2610878445],
![0,33962626777,13460192247,0],
![32017891965978,523493904955,8908412132,0],
![23136688578751,140649996993,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209671,114029967441,17927271964,480100569]
  | some i => match i.val with
    | 1 => ![339162344145,51041092155,8669967088,546762873]
    | 3 => vx18
    | 4 => vx17
    | 5 => vx6
    | 7 => vx34
    | 9 => ![1696928733436,114296031514,16795400631,534894014]
    | 10 => vx6
    | 12 => ![1732195421842,124255438222,16507715439,523246050]
    | 13 => ![1614577609278,113673939718,16578821764,562667710]
    | 15 => ![1832263357671,138664467106,20254755820,493614746]
    | 16 => vx35
    | 17 => ![1614577609278,113673939718,15954821628,562667710]
    | 18 => ![1751575911016,114708786790,17138222496,516845170]
    | 23 => ![1841650786671,132218219218,17550817680,491019862]
    | 24 => ![1683267580144,128619786226,16041437780,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt0,rt1019,rt521,rt522,rt2,rt2,rt2,rt1,rt1,rt10,rt2,rt3,rt1,rt1,rt1,rt0,rt0,rt799,rt800,rt1120,rt1121,rt183,rt133] [rt19,rt19,rt19,rt19,rt19,rt19,rt86,rt86,rt3,rt0,rt1,rt47,rt47,rt47,rt220,rt47,rt47,rt47,rt220,rt47,rt801,rt70,rt70,rt183,rt133],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt4,rt1,rt1,rt1,rt802,rt803,rt3,rt351,rt0,rt1,rt0,rt3,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt804,rt805,(204321706,1253417),(126200331,2123797),rt806,rt807] [rt61,rt61,rt61,rt61,rt61,rt61,rt87,rt87,rt3,(313206144,771645),rt1,rt48,rt48,rt48,rt256,rt48,rt48,rt48,rt1,rt48,rt808,rt896,(117479818,2291336),rt806,rt807],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt233,rt0,rt1,rt0,rt294,rt199,rt0,rt1,rt0,rt1,rt3,rt0,rt10,rt2,rt1,rt2,rt2,rt1,rt3,rt809,rt810,(201317484,1274630),(124344758,2159447),rt811,rt812] [rt13,rt13,rt13,rt13,rt13,rt13,rt257,rt257,(300778882,815339),rt3,rt1,rt49,rt49,rt49,rt323,rt49,rt49,rt49,rt323,rt49,rt813,rt897,(115752466,2324522),rt811,rt812],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt2,rt8,rt6,rt6,rt2,rt0,rt2,rt8,rt0,rt6,rt4,rt12,rt1,rt4,rt6,rt6,rt8,rt2,rt258,rt78,rt814,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt0,rt0,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt0,rt4,rt2,rt0,rt0,rt0,rt3,rt3,rt0,rt3,rt1,rt0,rt2,rt1,rt0,rt815,rt78,rt814,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt3,rt3,rt1,rt9,rt9,rt9,rt105,rt9,rt9,rt9,rt1,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt2,rt1124,rt2,rt0,rt0,rt10,rt3,rt1,rt0,rt1,rt3,rt0,rt1,rt2,rt1,rt1125,rt1126,(209557807,1223830),(129434436,2062909),rt1127,rt1128] [rt106,rt106,rt106,rt106,rt106,rt106,rt456,rt456,rt1,rt3,rt259,rt71,rt71,rt71,rt259,rt71,rt71,rt71,rt259,rt71,rt71,(113160183,2383679),(120490444,2233496),rt1127,rt1128],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt6,rt1,rt0,rt4,rt0,rt8,rt2,rt2,rt1,rt6,rt0,rt6,rt0,rt0,rt2,rt0,rt0,rt0,rt4,rt258,rt78,rt1,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt1,rt1,rt1,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt105,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 124254627070 4429069556 139895822 1905274 0 0 0 0 0 0 [rt0,rt4,rt1,rt0,rt2,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt3,rt1,rt4,rt0,rt0,rt3,rt0,rt816,rt817,rt1,(129833252,2056900),rt818,rt819] [rt62,rt62,rt62,rt62,rt62,rt62,rt260,rt260,rt0,rt0,rt160,rt31,rt31,rt31,rt160,rt31,rt31,rt31,rt160,rt31,rt31,(116067692,2318466),(120861702,2226363),rt818,rt819],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt12,rt8,rt2,rt115,rt6,rt4,rt8,rt1,rt0,rt2,rt1,rt4,rt0,rt12,rt6,rt1,rt3,rt820,rt78,rt0,rt181,rt79,rt133] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt4,rt2,rt0,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt2,rt9,rt9,rt70,rt182,rt79,rt133],
quote90 11937 138663625175 3805137574 171650399 1520498 0 0 0 0 0 0 [rt4,rt4,rt4,rt6,rt0,rt0,rt0,rt8,rt0,rt1,rt6,rt0,rt6,rt1,rt4,rt0,rt4,rt6,rt2,rt821,rt898,(212035646,1209829),(130964885,2039848),rt822,rt1148] [rt30,rt30,rt30,rt30,rt30,rt30,rt261,rt261,rt0,rt0,rt0,rt32,rt32,rt32,rt1,rt32,rt32,rt32,rt0,rt32,rt32,(119929653,2244270),(121915139,2206125),rt822,rt1148],
quote90 11937 145298836651 383880970 195236773 1325025 0 0 0 0 0 0 [rt10,rt0,rt2,rt1,rt0,rt2,rt0,rt3,rt6,rt0,rt2,rt0,rt3,rt1,rt1,rt0,rt4,rt3,rt0,rt823,rt824,(226633980,1127339),(139981620,1903981),rt825,rt826] [rt63,rt63,rt63,rt63,rt63,rt63,rt262,rt262,rt1,rt3,rt3,rt33,rt33,rt33,rt3,rt33,rt33,rt33,rt3,rt33,rt33,rt899,(130308812,2049734),rt825,rt826],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt12,rt0,rt6,rt4,rt50,rt2,rt0,rt4,rt2,rt1,rt0,rt1,rt0,rt0,rt8,rt0,rt0,rt0,rt827,rt78,rt1,rt181,rt79,rt88] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt0,rt1,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt70,rt182,rt79,rt88],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt2,rt0,rt2,(259669985,959875),rt0,rt0,rt3,rt2,rt3,rt3,rt2,rt2,rt0,rt3,rt3,rt1,rt2,rt0,rt1,rt828,rt829,rt1,(130052421,2053597),rt830,rt831] [rt64,rt64,rt64,rt64,rt64,rt64,rt263,rt263,rt10,rt3,rt1,rt34,rt34,rt34,rt215,rt34,rt34,rt34,rt215,rt34,rt34,(113285662,2380685),(121065726,2222444),rt830,rt831],
quote90 11937 132217358060 1783988256 148735670 1778592 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt1,rt2,rt1,rt1,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt2,rt10,rt1,rt832,rt833,(212207519,1208858),(131071043,2038248),rt834,rt835] [rt65,rt65,rt65,rt65,rt65,rt65,rt264,rt264,rt3,rt3,rt3,rt35,rt35,rt35,rt3,rt35,rt35,rt35,rt3,rt35,rt35,rt900,(122013961,2204226),rt834,rt835],
quote90 11937 128618952709 644921183 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt235,rt0,rt293,rt2,rt0,rt0,rt2,rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt2,rt0,rt836,rt837,(209307685,1225244),(129279947,2065237),rt838,rt839] [rt17,rt17,rt17,rt17,rt17,rt17,rt265,rt265,rt1,rt1,rt221,rt36,rt36,rt36,rt221,rt36,rt36,rt36,rt221,rt36,rt36,rt901,(120346630,2236259),rt838,rt839],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt970,rt2,rt3,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt3,rt0,rt3,rt3,(141721782,1877760),(150984615,1752894),(212930766,1204771),(131517761,2031517),(129938806,2055309),(136017175,1963719)] [rt45,rt45,rt45,rt45,rt45,rt45,rt1149,rt1149,rt10,rt0,rt1,rt216,rt216,rt216,rt3,rt216,rt216,rt216,rt3,rt216,(121342867,2217119),(113079304,2385608),(122429811,2196237),(129938806,2055309),(136017175,1963719)]]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087284478760276,40558280189697616,35914276149501124,48142947174637040,30746948191163520,44467634329737776,42674630859801968,50152992312574816⟩,⟨22087284091438544,37160099888262304,31489638427542320,43098602037307808,27886166041708568,40363193733379784,36423656457212152,45436831961825080⟩,⟨12962915179940906,28504508177812544,28171160055356372,35499772094632968,25855957247895892,33516000335720172,31594145946628084,37954149278130312⟩,⟨12962911280108594,26895813072937384,28171156155524060,34741192562665012,23264506044847620,32723114782937632,31594142046795772,37295829243984616⟩,⟨10348969169061910,25094577240415932,26788584302854948,33107110646112424,21278411650350936,30867262970882608,30392027189857296,35804854270119812⟩,⟨8890744673653068,25094576380371716,23500660416052124,31504603104928908,20036428690160240,30211275096012632,27993321084882296,34440888326898720⟩,⟨8061481127385056,22079060999271200,23500656316695212,30015076038807936,18926275830633548,27837846940246184,27647727703307676,32992852591594300⟩,⟨8061479455815280,22079059327701424,21570757746461668,29023072487296064,18020874600459732,27357946440261828,26141978980887636,32071358319746828⟩,⟨2786900408305217,20694009642986452,19640856144198820,27846157699687540,13998818619333810,26017638377545632,23884114660485956,30636523974826108⟩,⟨2786900133324245,18676306919027312,19640855869217848,26921616404369816,13998818344352838,24663404890371784,23884114385504984,29875688847525124⟩,⟨2786899889041305,18676306674744372,19640855624934908,26921616160086876,13998818100069898,24663404646088844,23884114141222044,29875688603242184⟩,⟨2203440006737834,16709042597660038,19640851435604288,26020184475927916,13929242247457122,23343023074870160,23884109951891424,29133870432899544⟩,⟨2203439119575514,16709041710497718,16734615310297562,24468326609054284,13060663416537818,22851616226433016,21818271918654804,27894624489003084⟩,⟨2203438730167012,10039768012584520,10922144444600240,17089254060348590,8717773308344393,15613861981300474,15357994654879800,20504485032886160⟩,⟨5704421166,4922486163266662,5373616984615433,10296097443460928,6137867393504996,11110831049649180,11511478673699264,16484442329843446⟩]
private theorem credit : claim92 p_19_17_16_0_0 mn introIndices startCap (flat92 51349036430932864) qs92 = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg 51349036430932864 ≤ 104845854208822078 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 vx1 104845854208822078 := approve _ lg mn tickets _ success 51349036430932864 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_17_16_0_0 104845854208822078 ≤ 108624950253943147 := by decide +kernel
end p_19_17_16_0_0_v

end
end Band78A1.Early80

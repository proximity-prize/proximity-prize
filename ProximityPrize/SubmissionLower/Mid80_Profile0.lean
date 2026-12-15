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

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS3, ML7, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = (15881559753736657856077 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_10_0_0_0_0
def p_10_0_0_0_0 : Profile := ⟨HS4, ML10, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = (289680321441203791951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
theorem p_10_0_0_0_0_valid : p_10_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_10_0_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_0_0_0_0

section Prof_p_11_0_0_0_0
def p_11_0_0_0_0 : Profile := ⟨HS5, ML13, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = (287081756092009454701 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
theorem p_11_0_0_0_0_valid : p_11_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_0_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_0_0_0_0

section Prof_p_11_11_10_0_0
def p_11_11_10_0_0 : Profile := ⟨HS6, ML14, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = (334518642962383667 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
theorem p_11_11_10_0_0_valid : p_11_11_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_11_10_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_10_0_0

section Prof_p_11_1_0_0_0
def p_11_1_0_0_0 : Profile := ⟨HS7, ML17, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = (284990092022079178951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
theorem p_11_1_0_0_0_valid : p_11_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_0_0_0

section Prof_p_11_1_1_0_0
def p_11_1_1_0_0 : Profile := ⟨HS8, ML18, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = (283558513683937818451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
theorem p_11_1_1_0_0_valid : p_11_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_1_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_1_0_0

section Prof_p_11_3_1_0_0
def p_11_3_1_0_0 : Profile := ⟨HS9, ML19, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = (11916100978663415641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
theorem p_11_3_1_0_0_valid : p_11_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_3_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_3_1_0_0

section Prof_p_11_8_8_0_0
def p_11_8_8_0_0 : Profile := ⟨HS10, ML22, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = (528472192441849613 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
theorem p_11_8_8_0_0_valid : p_11_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_8_8_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_8_8_0_0

section Prof_p_11_9_1_0_0
def p_11_9_1_0_0 : Profile := ⟨HS11, ML25, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = (1346556985554063902051 / 1275020908875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
theorem p_11_9_1_0_0_valid : p_11_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_1_0_0

section Prof_p_11_9_8_0_0
def p_11_9_8_0_0 : Profile := ⟨HS12, ML28, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = (524460904006014863 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
theorem p_11_9_8_0_0_valid : p_11_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_8_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_8_0_0

section Prof_p_11_9_9_0_0
def p_11_9_9_0_0 : Profile := ⟨HS13, ML29, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = (521715494876828363 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
theorem p_11_9_9_0_0_valid : p_11_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_9_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_9_0_0

section Prof_p_15_0_0_0_0
def p_15_0_0_0_0 : Profile := ⟨HS14, ML30, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = (283332237218095223101 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
theorem p_15_0_0_0_0_valid : p_15_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_0_0_0_0

section Prof_p_15_11_11_0_0
def p_15_11_11_0_0 : Profile := ⟨HS15, ML33, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = (118048069825356604343 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
theorem p_15_11_11_0_0_valid : p_15_11_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_11_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_11_0_0

section Prof_p_15_11_1_0_0
def p_15_11_1_0_0 : Profile := ⟨HS16, ML36, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = (55721508966913283741 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
theorem p_15_11_1_0_0_valid : p_15_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_1_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_1_0_0

section Prof_p_15_11_8_0_0
def p_15_11_8_0_0 : Profile := ⟨HS17, ML39, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = (7816830552642728213 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
theorem p_15_11_8_0_0_valid : p_15_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_8_0_0

section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS18, ML42, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = (115343541954934116359 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0

section Prof_p_15_15_6_0_0
def p_15_15_6_0_0 : Profile := ⟨HS19, ML45, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = (833558899480065474083 / 912147701535 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
theorem p_15_15_6_0_0_valid : p_15_15_6_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_6_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_6_0_0

section Prof_p_15_3_0_0_0
def p_15_3_0_0_0 : Profile := ⟨HS20, ML48, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = (11813537238142492141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
theorem p_15_3_0_0_0_valid : p_15_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_0_0_0

section Prof_p_15_3_1_0_0
def p_15_3_1_0_0 : Profile := ⟨HS21, ML51, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = (11750193063888449641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
theorem p_15_3_1_0_0_valid : p_15_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_1_0_0

section Prof_p_15_3_2_0_0
def p_15_3_2_0_0 : Profile := ⟨HS22, ML52, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = (179986773659291246491 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
theorem p_15_3_2_0_0_valid : p_15_3_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_2_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_2_0_0

section Prof_p_15_8_8_0_0
def p_15_8_8_0_0 : Profile := ⟨HS23, ML55, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = (187977036699315973493 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
theorem p_15_8_8_0_0_valid : p_15_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_8_8_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_8_8_0_0

section Prof_p_15_9_8_0_0
def p_15_9_8_0_0 : Profile := ⟨HS24, ML58, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = (186528961573979628743 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
theorem p_15_9_8_0_0_valid : p_15_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_9_8_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_9_8_0_0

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

section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile := ⟨HS25, ML59, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML60.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (15881559753736657856077 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS26, ML62, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (15881559753736657856077 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS27, ML65, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML60.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (15751378528588081367827 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS28, ML66, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (15751378528588081367827 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS29, ML67, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (15751378528588081367827 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS30, ML70, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = (7641772556402638839841 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS31, ML73, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (7575209305534814662591 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS32, ML76, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (7575209305534814662591 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS33, ML79, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (7575209305534814662591 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS34, ML80, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (7521630525897369906841 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS35, ML81, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (7521630525897369906841 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS36, ML82, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (316658967069910308631 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS37, ML85, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (4837601617776320898709 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS38, ML88, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (315036381683249066131 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS39, ML91, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (7521630525897369906841 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS40, ML92, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (7484960096158825826341 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS41, ML93, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = (15751378528588081367827 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_22_16_0_0_0
def p_22_16_0_0_0 : Profile := ⟨HS42, ML94, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = (7545727188324681984241 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
theorem p_22_16_0_0_0_valid : p_22_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_22_16_0_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_16_0_0_0

section Prof_p_23_17_1_0_0
def p_23_17_1_0_0 : Profile := ⟨HS43, ML97, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = (7388914728080868970741 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
theorem p_23_17_1_0_0_valid : p_23_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_17_1_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_17_1_0_0

section Prof_p_23_1_1_0_0
def p_23_1_1_0_0 : Profile := ⟨HS44, ML98, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = (7388914728080868970741 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
theorem p_23_1_1_0_0_valid : p_23_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_1_1_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_1_1_0_0

section Prof_p_23_23_7_0_0
def p_23_23_7_0_0 : Profile := ⟨HS45, ML101, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = (10383740025015878183927 / 10815465603915 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
theorem p_23_23_7_0_0_valid : p_23_23_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_23_7_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_7_0_0

section Prof_p_23_3_1_0_0
def p_23_3_1_0_0 : Profile := ⟨HS46, ML104, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = (310786586635551860131 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
theorem p_23_3_1_0_0_valid : p_23_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_3_1_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_3_1_0_0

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

namespace p_0_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13543314721,0,200542547],
![0,0,0,0],
![1304716539011,118593671531,6664957334,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,771201055],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9060225313,0,207299811],
![0,0,0,0],
![0,461749916687,76927686748,1454406958],
![8491626670454,0,0,0],
![38565976895637,0,0,0],
![0,910620422377,57861218011,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106825852,24487653026,389813152]
  | some i => match i.val with
    | 1 => ![448961405522,132166863121,16814016224,402054219]
    | 3 => ![414257554518,132166872008,16814016224,437450629]
    | 4 => ![414257554518,132166872008,16814016224,437450629]
    | 5 => ![1842096383947,119948733187,18230113430,531675644]
    | 7 => ![2031974061519,116470077459,20109216581,430059760]
    | 9 => ![1829268135677,118269142338,24420758276,481008107]
    | 10 => ![2029361336120,116433581030,20083358707,430783500]
    | 12 => ![1706374003294,117964216747,23212061867,516939214]
    | 13 => ![2017217062132,116264150074,19963174521,434963003]
    | 15 => ![2507107321683,116208306122,19289591215,458384606]
    | 16 => ![4319672576585,140134326578,45334296182,332400310]
    | 17 => ![2048253018957,116208306122,19289591215,458384606]
    | 18 => ![2536440391574,120067703304,23052439577,381598693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132144737167,16810222184,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111504922, 111541394, 147760845, 175818840],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 3532277, 3531008, 2608908, 2166086]⟩,
⟨67524,132144746053,16810222184,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111541394, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3544425, 3531008, 2610628, 2166086]⟩,
⟨67524,132144746053,16810222184,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111541394, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3544425, 3531008, 2610628, 2166086]⟩,
⟨52162,119928580552,18226147147,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 167048785, 167048785, 128300340, 81607379, 81607379, 81607379, 153643617, 81607379, 81607379, 81607379, 153643617, 76350462, 78291719, 113114533, 113114533, 149508516, 177085148],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2287630, 2287630, 3037066, 4895542, 4895542, 4895542, 2510919, 4895542, 4895542, 4895542, 2510919, 5247595, 5113279, 3476297, 3476297, 2579797, 2150788]⟩,
⟨53724,116450486652,20104942630,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 179657789, 170456466, 137984575, 87767188, 87767188, 87767188, 165240787, 87767188, 87767188, 87767188, 165240787, 82113473, 82976148, 115202024, 115202024, 150073671, 177471790],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2119708, 2230868, 2819316, 4536272, 4536272, 4536272, 2317745, 4536272, 4536272, 4536272, 2317745, 4865435, 4814115, 3403893, 3403893, 2570383, 2146117]⟩,
⟨51492,118249260969,24415795128,0,0,0,0,[121474246, 121474246, 121474246, 121474246, 121474246, 121474246, 103017910, 103017910, 170456466, 202924353, 160204745, 95336519, 95336519, 95336519, 175439944, 95336519, 95336519, 95336519, 175439944, 95336519, 77975232, 117285998, 119348452, 149470334, 177059026],[3228235, 3228235, 3228235, 3228235, 3228235, 3228235, 3834337, 3834337, 2230868, 1838628, 2401630, 4159129, 4159129, 4159129, 2170663, 4159129, 4159129, 4159129, 2170663, 4159129, 5135177, 3345529, 3287769, 2580433, 2151103]⟩,
⟨54930,116413996117,20079091647,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179484281, 170456466, 137851314, 87682425, 87682425, 87682425, 165081203, 87682425, 87682425, 87682425, 165081203, 82034170, 82911687, 115173298, 115173298, 150065894, 177466470],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2121804, 2230868, 2822243, 4540554, 4540554, 4540554, 2320403, 4540554, 4540554, 4540554, 2320403, 4870152, 4817950, 3404697, 3404697, 2570513, 2146181]⟩,
⟨51440,117944384626,23207286584,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 146945235, 153975548, 91629574, 91629574, 91629574, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 116049006, 118648967, 149104550, 176808781],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2230868, 2622493, 2505390, 4341144, 4341144, 4341144, 2622493, 4341144, 4341144, 4341144, 2261485, 4341144, 5344955, 3380172, 3307359, 2586526, 2154127]⟩,
⟨59598,116244592526,19958888300,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178677831, 178677831, 137231927, 87288454, 87288454, 87288454, 164339468, 87288454, 87288454, 87288454, 129133695, 81665578, 82612079, 115039786, 115039786, 150029748, 177441741],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2131547, 2131547, 2835848, 4560458, 4560458, 4560458, 2332758, 4560458, 4560458, 4560458, 3013727, 4892080, 4835773, 3409340, 3409340, 2571115, 2146480]⟩,
⟨49350,116188757593,19285465748,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 174158007, 170456466, 133760515, 85080409, 85080409, 85080409, 160182346, 85080409, 85080409, 85080409, 160182346, 79599769, 94698049, 114291504, 114291504, 151487865, 178439289],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2186150, 2230868, 2912098, 4688934, 4688934, 4688934, 2402003, 4688934, 4688934, 4688934, 2402003, 5022775, 4186125, 3435364, 3435364, 2546827, 2134429]⟩,
⟨29424,140110913820,45326050099,0,0,0,0,[209274882, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 142353206, 143224501, 156882812, 182130158],[1786319, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2413767, 2787887, 2723358, 2704220, 2456964, 2089840]⟩,
⟨50208,116188757593,19285458426,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 174158007, 174158007, 133760515, 85080409, 85080409, 85080409, 160182346, 85080409, 85080409, 85080409, 160182346, 79599769, 83377760, 114291504, 114291504, 150122124, 177504938],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2186150, 2186150, 2912098, 4688934, 4688934, 4688934, 2402003, 4688934, 4688934, 4688934, 2402003, 5022775, 4790223, 3435364, 3435364, 2569576, 2145716]⟩,
⟨47855,120047531454,23047708601,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170456466, 170456466, 153152911, 97415244, 97415244, 97415244, 183405338, 97415244, 97415244, 97415244, 183405338, 91140029, 95421719, 118471643, 118471643, 151575172, 178499019],[2561059, 2561059, 2561059, 2561059, 2561059, 2561059, 2725152, 2725152, 2230868, 2230868, 2519092, 4071234, 4071234, 4071234, 2074434, 4071234, 4071234, 4071234, 2074434, 4365876, 4155526, 3312325, 3312325, 2545373, 2133707]⟩,
⟨67749,119086809191,24482570483,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 209037619, 160549496, 102119957, 102119957, 102119957, 170456466, 102119957, 102119957, 102119957, 192262977, 95541678, 87578684, 120066018, 120066018, 150628946, 177851673],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 1838628, 1788273, 2395888, 3872305, 3872305, 3872305, 2230868, 3872305, 3872305, 3872305, 1967426, 4150454, 4545795, 3267673, 3267673, 2561134, 2141527]⟩]  -- adjusted tangent
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 120620010992064364 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 120620010992064364 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 120620010992064364 ≤ 123095838102568093 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![719839869364,88610212293,4575025124,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964937312],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,490052246353,74659328181,1408598064],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,911902049320,60801844036,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,109796252403,26302502558,424329828]
  | some i => match i.val with
    | 1 => ![448961398827,125901647389,18231680847,402054122]
    | 3 => ![414257559751,120934229008,19355689492,437450629]
    | 4 => ![414257559751,125901647389,18231680840,437450629]
    | 5 => ![1379896525519,105722567159,18231680887,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003918]
    | 9 => ![1353830296691,103710560706,20651633177,535532923]
    | 10 => ![1509435478983,105722567159,18231680887,477409896]
    | 12 => ![1289366741649,104956896781,20342252692,562606809]
    | 13 => ![1519722013252,105885553567,19203984870,474141368]
    | 15 => ![3228680324592,105722567159,18231680887,477409896]
    | 16 => ![3684134998799,153468933795,49082872882,273956488]
    | 17 => ![2854195390279,105722567159,18231680887,477409896]
    | 18 => ![2447600493423,117478239021,24392082984,349234438]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657843,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 108274660, 147760845, 175818840],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2521046, 2521046, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5740991, 8564820, 3855119, 3644619, 2608908, 2166086]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109523318, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 3869889, 3601193, 2610628, 2166086]⟩,
⟨67524,125880533314,18227657836,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 108274660, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5740991, 8727021, 3869889, 3644619, 2610628, 2166086]⟩,
⟨52162,105704712155,18227714350,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 108274660, 149075332, 175818840],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 3689935, 3644619, 2587012, 2166086]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 108287638, 108290777, 149464469, 175834957],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2519424, 2519424, 3336388, 5354238, 5354238, 5354238, 2808274, 5354238, 5354238, 5354238, 2808274, 5737448, 6552463, 3644168, 3644059, 2580530, 2165891]⟩,
⟨51492,103693030656,20647278770,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 106709303, 110962979, 148997748, 176735714],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2250568, 2250568, 2999459, 4830878, 4830878, 4830878, 2999459, 4830878, 4830878, 4830878, 2999459, 5177231, 7007826, 3699060, 3551124, 2588305, 2155009]⟩,
⟨54930,105704712155,18227712886,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 108274660, 108274660, 149460894, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2809739, 5357528, 5357528, 5357528, 2809739, 5740991, 6555880, 3644619, 3644619, 2580590, 2166086]⟩,
⟨51440,104939165439,20337940904,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 106060444, 110619289, 148805878, 176604449],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2285147, 2285147, 3095746, 4891210, 4891210, 4891210, 3095746, 4891210, 4891210, 4891210, 3095746, 5242882, 7212473, 3721626, 3563077, 2591501, 2156595]⟩,
⟨59598,105867672239,19199821264,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 108379088, 109354790, 149491511, 176898970],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2412371, 2412371, 3198148, 5137000, 5137000, 5137000, 2797197, 5137000, 5137000, 5137000, 2797197, 5503557, 6526816, 3640988, 3607054, 2580080, 2153037]⟩,
⟨49350,105704712155,18227726280,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 103936881, 108274660, 108274660, 154578081, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 3795480, 3644619, 3644619, 2495353, 2166086]⟩,
⟨29424,153443367400,49074021376,0,0,0,0,[250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 219176752, 170456466, 250671240, 170456466, 202924353, 175893620, 175893620, 175893620, 170456466, 175893620, 175893620, 175893620, 250671240, 164563050, 115173298, 130165022, 142547171, 155933703, 181480840],[1445339, 1838628, 1445339, 1838628, 1445339, 1838628, 1704758, 2230868, 1445339, 2230868, 1838628, 2165182, 2165182, 2165182, 2230868, 2165182, 2165182, 2165182, 1445339, 2329034, 3404697, 2991074, 2719098, 2472773, 2097684]⟩,
⟨50208,105704712155,18227718958,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 129133695, 69945687, 94698049, 108274660, 108274660, 153463458, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 3013727, 5740991, 4186125, 3644619, 3644619, 2513920, 2166086]⟩,
⟨47855,117458485389,24387135646,0,0,0,0,[163673694, 163673694, 163673694, 163673694, 163673694, 163673694, 150539350, 150539350, 194372657, 170456466, 149286187, 94955776, 94955776, 94955776, 178774816, 94955776, 94955776, 94955776, 178774816, 88838993, 84667034, 115118235, 115118235, 152253262, 178962924],[2343848, 2343848, 2343848, 2343848, 2343848, 2343848, 2562626, 2562626, 1941940, 2230868, 2583500, 4175228, 4175228, 4175228, 2130375, 4175228, 4175228, 4175228, 2130375, 4482125, 4713526, 3406612, 3406612, 2534078, 2128103]⟩,
⟨67749,109777739468,26297126903,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 202924353, 202924353, 148247970, 100627164, 100627164, 100627164, 146945235, 100627164, 100627164, 100627164, 148247970, 94698049, 65889612, 110057596, 117240515, 149987853, 177413079],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3644044, 3644044, 1838628, 1838628, 2600794, 3935424, 3935424, 3935424, 2622493, 3935424, 3935424, 3935424, 2600794, 4186125, 6108275, 3582612, 3346803, 2571813, 2146826]⟩]  -- adjusted tangent
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 114527423189811009 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 114527423189811009 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 114527423189811009 ≤ 117003250300314738 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![719839869364,88610212293,4575025124,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964937312],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,490052246353,74623396358,1409847470],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,911902049320,60837775858,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617291085,106597373121,21596955225,458747542]
  | some i => match i.val with
    | 1 => ![448961398827,125901647389,18231680847,402054122]
    | 3 => ![414257559751,120934229008,19355689619,437450629]
    | 4 => ![414257559751,125901647389,18231680840,437450629]
    | 5 => ![1379896525519,105722567159,18231680887,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003111]
    | 9 => ![1353830296691,103710560706,20651633165,535532923]
    | 10 => ![1509435478983,105722567159,18231680887,477409930]
    | 12 => ![1289366741649,104956896781,20342252666,562606809]
    | 13 => ![1519722013252,105885553567,19203984870,473930438]
    | 15 => ![2544210099027,105722567159,18231680887,477409930]
    | 16 => ![3366040912761,132484521144,45426757346,332400310]
    | 17 => ![2176295176547,105722567159,18231680887,477409930]
    | 18 => ![2116867811811,108253108441,19907169852,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657843,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 108234743, 147760845, 175818840],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2521046, 2521046, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5740991, 8564820, 3855119, 3646008, 2608908, 2166086]⟩,
⟨67524,120913917208,19351485079,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109483402, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 3869889, 3602582, 2610628, 2166086]⟩,
⟨67524,125880533314,18227657836,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 108234743, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5740991, 8727021, 3869889, 3646008, 2610628, 2166086]⟩,
⟨52162,105704712155,18227714350,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 108234743, 149075332, 175818840],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 3689935, 3646008, 2587012, 2166086]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 108250860, 108250860, 149464469, 175834957],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2519424, 2519424, 3336388, 5354238, 5354238, 5354238, 2808274, 5354238, 5354238, 5354238, 2808274, 5737448, 6552463, 3645447, 3645447, 2580530, 2165891]⟩,
⟨51492,103693030656,20647278758,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 106709303, 110923062, 148997748, 176735714],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2250568, 2250568, 2999459, 4830878, 4830878, 4830878, 2999459, 4830878, 4830878, 4830878, 2999459, 5177231, 7007826, 3699060, 3552513, 2588305, 2155009]⟩,
⟨54930,105704712155,18227712886,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 129133695, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 108234743, 108234743, 149460894, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 3013727, 2521046, 3338482, 5357528, 5357528, 5357528, 2809739, 5357528, 5357528, 5357528, 2809739, 5740991, 6555880, 3646008, 3646008, 2580590, 2166086]⟩,
⟨51440,104939165439,20337940878,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 106060444, 110579372, 148805878, 176604449],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2285147, 2285147, 3095746, 4891210, 4891210, 4891210, 3095746, 4891210, 4891210, 4891210, 3095746, 5242882, 7212473, 3721626, 3564466, 2591501, 2156595]⟩,
⟨59598,105867672239,19199821264,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 108379088, 109314873, 149491511, 176898970],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2412371, 2412371, 3198148, 5137000, 5137000, 5137000, 2797197, 5137000, 5137000, 5137000, 2797197, 5503557, 6526816, 3640988, 3608443, 2580080, 2153037]⟩,
⟨49350,105704712155,18227726280,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 87050472, 108234743, 108234743, 152540813, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4572481, 3646008, 3646008, 2529288, 2166086]⟩,
⟨29424,132462343887,45418496330,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 163908661, 163908661, 163908661, 202924353, 163908661, 163908661, 163908661, 170456466, 153350128, 107325673, 126963242, 138445685, 154986923, 180833115],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 2339934, 2339934, 2339934, 1838628, 2339934, 2339934, 2339934, 2230868, 2515807, 3677624, 3074512, 2809188, 2488543, 2105509]⟩,
⟨50208,105704712155,18227718958,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77973727, 108234743, 108234743, 151445745, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5135281, 3646008, 3646008, 2547528, 2166086]⟩,
⟨47855,108234844736,19902946861,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 164278356, 164278356, 126172523, 80253970, 80253970, 80253970, 129133695, 80253970, 80253970, 80253970, 146945235, 75084235, 76507608, 110096040, 110096040, 151268865, 177680136],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2333776, 2333776, 3096657, 4977510, 4977510, 4977510, 3013727, 4977510, 4977510, 4977510, 2622493, 5335206, 5236723, 3581275, 3581275, 2550475, 2143600]⟩,
⟨60285,106579376829,21592378738,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 170456466, 134881082, 85793184, 85793184, 85793184, 141483622, 85793184, 85793184, 85793184, 141483622, 80266630, 62883161, 108830983, 111973218, 149625138, 177164933],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2230868, 2230868, 2887485, 4646532, 4646532, 4646532, 2742459, 4646532, 4646532, 4646532, 2742459, 4976634, 6413079, 3625271, 3515990, 2577854, 2149824]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 110447371082956601 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 110447371082956601 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 110447371082956601 ≤ 112839658866018391 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,56524507000,0,1306620973],
![0,0,0,0],
![35122160766,32482564953,1665399769,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11553270397,0,272018438],
![0,0,0,0],
![398358644755,1451670979137,136944606909,1623352829],
![7605328751994,0,0,0],
![39710615084570,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817496378207,86778801298,21180607294,577960635]
  | some i => match i.val with
    | 1 => ![448961411439,129347493300,17451970433,402054099]
    | 3 => ![414257554608,119463728746,19688424106,437450629]
    | 4 => ![414257554518,128131582550,17727101173,437450629]
    | 5 => ![763108754098,88541890353,17451970433,667258407]
    | 7 => ![836964934671,87070063059,18334321107,565527952]
    | 9 => ![749842128382,88541890353,17451970433,667258407]
    | 10 => ![822623187003,86750804470,18442987845,573931944]
    | 12 => ![725617605748,88541890353,17451970433,667258407]
    | 13 => ![850192953801,87217366541,23149551779,560460878]
    | 15 => ![1535590862203,86665267992,18334321107,565527825]
    | 16 => ![2047748847322,124541641641,33469228882,332400310]
    | 17 => ![1253513804029,86665267992,18334321107,565527825]
    | 18 => ![1196884499434,90662281906,19362843457,493469138]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129325822695,17448073359,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 91606920, 173368745, 145283841, 173368310],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 3037642, 3037642, 6626070, 6435195, 6435195, 6435195, 6626070, 6435195, 6435195, 6435195, 6626070, 6889247, 11065507, 4342289, 2195685, 2658986, 2195690]⟩,
⟨67524,119443654443,19684165828,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 91257608, 175853216, 145180548, 173368310],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2938827, 2938827, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6739239, 11332644, 4359936, 2165671, 2661255, 2195690]⟩,
⟨67524,128110108324,17723159663,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 130125934, 130125934, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59474706, 36044806, 91257608, 173674387, 145180548, 173368310],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2991933, 2991933, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6791943, 11332644, 4359936, 2191993, 2661255, 2195690]⟩,
⟨52162,88526810156,17448129826,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 93954649, 173368745, 145978074, 173368310],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 3037642, 3037642, 5429316, 6435195, 6435195, 6435195, 5429316, 6435195, 6435195, 6435195, 5429316, 6889247, 9546049, 4223682, 2195685, 2643737, 2195690]⟩,
⟨53724,87055220572,18330333814,0,0,0,0,[104391705, 104391705, 104391705, 104391705, 104391705, 104391705, 76010067, 76010067, 134200451, 134200451, 77959623, 65560191, 65560191, 65560191, 77959623, 65560191, 65560191, 65560191, 77959623, 61336986, 44477391, 94698049, 174348946, 146197901, 174064316],[3779662, 3779662, 3779662, 3779662, 3779662, 3779662, 5271148, 5271148, 2902435, 2902435, 5136257, 6138183, 6138183, 6138183, 5136257, 6138183, 6138183, 6138183, 5136257, 6577190, 9147168, 4186125, 2183843, 2638909, 2187282]⟩,
⟨51492,88526810156,17448132796,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 93821113, 173368745, 145938587, 173368310],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 3037642, 3037642, 5487951, 6435195, 6435195, 6435195, 5487951, 6435195, 6435195, 6435195, 5487951, 6889247, 9619439, 4230428, 2195685, 2644604, 2195690]⟩,
⟨54930,86736013546,18438985716,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 134929616, 134929616, 77163541, 65916406, 65916406, 65916406, 77163541, 65916406, 65916406, 65916406, 77163541, 61670254, 44123568, 94553691, 174469664, 146155214, 174035112],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2886419, 2886419, 5191338, 6105842, 6105842, 6105842, 5191338, 6105842, 6105842, 6105842, 5191338, 6538758, 9220223, 4193418, 2182385, 2639846, 2187635]⟩,
⟨51440,88526810156,17448125447,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 93577281, 170456466, 145866485, 173368310],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 3037642, 3037642, 5595018, 6435195, 6435195, 6435195, 5595018, 6435195, 6435195, 6435195, 5595018, 6889247, 9761984, 4242746, 2230868, 2646188, 2195690]⟩,
⟨59598,87202500264,23144750935,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 166511220, 166511220, 78693875, 81344796, 81344796, 81344796, 78693875, 81344796, 81344796, 81344796, 78693875, 76104791, 44803734, 94831194, 179698174, 146237272, 174091252],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2296584, 2296584, 5085454, 4911163, 4911163, 4911163, 5085454, 4911163, 4911163, 4911163, 5085454, 5264594, 9079787, 4180496, 2119220, 2638044, 2186957]⟩,
⟨49350,86650490882,18330349923,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 113152949, 113152949, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 116738864, 65560191, 65560191, 65560191, 116738864, 61336986, 61713035, 101730080, 174348946, 148277302, 174348511],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 3474961, 3474961, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3360852, 6138183, 6138183, 6138183, 3360852, 6577190, 6533825, 3888790, 2183843, 2600305, 2183849]⟩,
⟨29424,124520747217,33462899095,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 143218104, 143218104, 202924353, 202924353, 145167660, 115173298, 115173298, 115173298, 145167660, 115173298, 115173298, 115173298, 145167660, 107754157, 74348367, 106885214, 191162277, 149801697, 176529797],[2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 2704360, 2704360, 1838628, 1838628, 2661538, 3404697, 3404697, 3404697, 2661538, 3404697, 3404697, 3404697, 2661538, 3662722, 5390433, 3692942, 1980724, 2574913, 2157497]⟩,
⟨50208,86650490882,18330342601,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 99131810, 99131810, 134200451, 134200451, 101081366, 65560191, 65560191, 65560191, 101081366, 65560191, 65560191, 65560191, 101081366, 61336986, 54753975, 98890829, 174348946, 147437723, 174348511],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 3998653, 3998653, 2902435, 2902435, 3916219, 6138183, 6138183, 6138183, 3916219, 6138183, 6138183, 6138183, 3916219, 6577190, 7393018, 4008842, 2183843, 2614290, 2183849]⟩,
⟨47855,90646859250,19358708379,0,0,0,0,[118488011, 118488011, 118488011, 118488011, 118488011, 118488011, 95988432, 95988432, 141101959, 141101959, 97937988, 68931747, 68931747, 68931747, 97937988, 68931747, 68931747, 68931747, 97937988, 64491356, 53356884, 98320824, 170456466, 147269171, 174797209],[3311866, 3311866, 3311866, 3311866, 3311866, 3311866, 4131564, 4131564, 2750842, 2750842, 4049131, 5832081, 5832081, 5832081, 4049131, 5832081, 5832081, 5832081, 4049131, 6247938, 7592486, 4032943, 2230868, 2617097, 2178428]⟩,
⟨54277,86764005852,21176129594,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 74929402, 74929402, 153299371, 153299371, 76878958, 74890482, 74890482, 74890482, 76878958, 74890482, 74890482, 74890482, 76878958, 70066246, 43997084, 94502086, 177510878, 146139954, 174024673],[3878923, 3878923, 3878923, 3878923, 3878923, 3878923, 5345919, 5345919, 2516653, 2516653, 5211029, 5348612, 5348612, 5348612, 5211029, 5348612, 5348612, 5348612, 5211029, 5731392, 9246339, 4196025, 2145645, 2640181, 2187761]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 98664694656954568 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 98664694656954568 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 98664694656954568 ≤ 100989739101421613 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![719839869364,89586190691,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,489076267955,74060612533,1429416349],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,912878027718,61400559684,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526165350,105042132848,17713403915,491921327]
  | some i => match i.val with
    | 1 => ![448961398827,129187478584,17488177787,402054122]
    | 3 => ![414257559751,120934229008,19355689492,437450629]
    | 4 => ![414257559751,129187478584,17488177780,437450629]
    | 5 => ![1379896525519,104746588761,17488177827,524585427]
    | 7 => ![1510636588171,105741497675,18246188907,477003918]
    | 9 => ![1353830296691,103710560706,20651633204,535532923]
    | 10 => ![1509435478983,105722456682,18231681134,477409363]
    | 12 => ![1289366741649,104956896781,20342252719,562606809]
    | 13 => ![1519722013252,105885553567,19203984802,474141368]
    | 15 => ![1955690167768,104746588761,17488177853,498228199]
    | 16 => ![2676387264959,132484521144,36756499705,332400310]
    | 17 => ![1551490091373,104746588761,17488177827,498228199]
    | 18 => ![1612537011818,105652081741,18178072226,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129165833823,17484274865,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 107609548, 147760845, 175818840],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2521046, 2521046, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5740991, 8564820, 3855119, 3667751, 2608908, 2166086]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109684162, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2622493, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 3869889, 3595599, 2610628, 2166086]⟩,
⟨67524,129165833823,17484274858,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 107609548, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5740991, 8727021, 3869889, 3667751, 2610628, 2166086]⟩,
⟨52162,104728891385,17484331371,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 107609548, 149075332, 175818840],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 3689935, 3667751, 2587012, 2166086]⟩,
⟨53724,105723639613,18242215849,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 108287638, 108451621, 149464469, 176660912],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2436323, 2436323, 3229077, 5185604, 5185604, 5185604, 2808274, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 3644168, 3638465, 2580530, 2155913]⟩,
⟨51492,103693030656,20647278797,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 106709303, 111123823, 148997748, 176735714],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2184884, 2184884, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 3699060, 3545531, 2588305, 2155009]⟩,
⟨54930,105704601696,18227713133,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 108275548, 108435504, 149460894, 176644796],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 3644589, 3639026, 2580590, 2156108]⟩,
⟨51440,104939165439,20337940931,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 106060444, 110780133, 148805878, 176604449],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2230868, 2230868, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 3721626, 3557483, 2591501, 2156595]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 108379088, 109515634, 149491511, 177073514],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 3640988, 3601461, 2580080, 2150928]⟩,
⟨49350,104728891385,17484343328,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 107609548, 107609548, 150789133, 175818840],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5535120, 3667751, 3667751, 2558466, 2166086]⟩,
⟨29424,132462343887,36749639000,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 163238826, 163238826, 250671240, 146945235, 202924353, 137924299, 137924299, 137924299, 202924353, 137924299, 137924299, 137924299, 203195603, 129039605, 90311385, 120021522, 129014678, 152934227, 179428795],[1838628, 2230868, 2230868, 1838628, 1838628, 2230868, 2351092, 2351092, 1445339, 2622493, 1838628, 2820640, 2820640, 2820640, 1838628, 2820640, 2820640, 2820640, 1836394, 3016362, 4407739, 3268919, 3017060, 2522735, 2122474]⟩,
⟨50208,104728891385,17484335980,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 107609548, 107609548, 149586066, 175818840],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3928193, 3928193, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 6446336, 3667751, 3667751, 2578505, 2166086]⟩,
⟨47855,105634238121,18174128497,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 108375950, 108375950, 149767767, 176585242],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2443936, 2443936, 3238909, 5201053, 5201053, 5201053, 2684033, 5201053, 5201053, 5201053, 2684033, 5572520, 6291681, 3641097, 3641097, 2575478, 2156827]⟩,
⟨54277,105024387739,17709486194,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 107843645, 107859751, 149333178, 176069043],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2495872, 2495872, 3305975, 5306445, 5306445, 5306445, 2862055, 5306445, 5306445, 5306445, 2862055, 5685991, 6677955, 3659609, 3659049, 2582717, 2163063]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 107851265758950564 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 107851265758950564 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 107851265758950564 ≤ 110176310203417609 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![719839869364,89586190691,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,489076267955,74060612533,1429416349],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,912736401063,61448022262,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1408520132857,104905303132,17440715269,512563882]
  | some i => match i.val with
    | 1 => ![448961398827,129397234303,17440715202,402054122]
    | 3 => ![414257559751,120934229008,19355689492,437450629]
    | 4 => ![414257559751,129397234303,17440715202,437450629]
    | 5 => ![1379896525519,104905303132,17440715269,524585427]
    | 7 => ![1510636588171,105741497675,18246188907,477003918]
    | 9 => ![1353830296691,103710560706,20651633204,535532923]
    | 10 => ![1509435478983,105722456682,18231681082,477409363]
    | 12 => ![1289366741649,104956896781,20342252719,562606809]
    | 13 => ![1519722013252,105885553567,19203984802,474141368]
    | 15 => ![1740650896201,104746517041,17488177853,498228199]
    | 16 => ![2422746204671,129910269061,33841193270,332400310]
    | 17 => ![1447879259496,104746517041,17488177827,498228199]
    | 18 => ![1409989013799,104220625048,18210702548,511946903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129375555664,17436819946,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 152717147, 152717147, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69800124, 47430497, 102526396, 107556822, 147760845, 175818840],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2526351, 2526351, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5753241, 8564820, 3855119, 3669585, 2608908, 2166086]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109684162, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 3869889, 3595599, 2610628, 2166086]⟩,
⟨67524,129375555664,17436819946,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 152717147, 152717147, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69800124, 46574327, 102177084, 107556822, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2526351, 2526351, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5753241, 8727021, 3869889, 3669585, 2610628, 2166086]⟩,
⟨52162,104887580122,17436876479,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 152717147, 152717147, 117293037, 74606035, 74606035, 74606035, 131230166, 74606035, 74606035, 74606035, 131230166, 69800124, 58325957, 106971673, 107556822, 149075332, 175818840],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2526351, 2526351, 3345332, 5369916, 5369916, 5369916, 2967678, 5369916, 5369916, 5369916, 2967678, 5753241, 6925075, 3689935, 3669585, 2587012, 2166086]⟩,
⟨53724,105723639613,18242215849,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 108287638, 108451621, 149464469, 176713638],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2436323, 2436323, 3229077, 5185604, 5185604, 5185604, 2808274, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 3644168, 3638465, 2580530, 2155276]⟩,
⟨51492,103693030656,20647278797,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 106709303, 111123823, 148997748, 176735714],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2184884, 2184884, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 3699060, 3545531, 2588305, 2155009]⟩,
⟨54930,105704601696,18227713081,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 108275548, 108435504, 149460894, 176697522],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 3644589, 3639026, 2580590, 2155471]⟩,
⟨51440,104939165439,20337940931,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 106060444, 110780133, 148805878, 176604449],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2209964, 2209964, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 3721626, 3557483, 2591501, 2156595]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 108379088, 109515634, 149491511, 177073514],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 3640988, 3601461, 2580080, 2150928]⟩,
⟨49350,104728819677,17484343328,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 107609548, 107609548, 150149087, 175871566],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5986940, 3667751, 3667751, 2569127, 2165449]⟩,
⟨29424,129888507564,33834803408,0,0,0,0,[196358639, 170456466, 196358639, 170456466, 196358639, 196358639, 149159741, 149159741, 250671240, 250671240, 189116518, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 117468492, 125776072, 152179286, 178912314],[1917947, 2230868, 1917947, 2230868, 1917947, 1917947, 2585606, 2585606, 1445339, 1445339, 2005438, 3035178, 3035178, 3035178, 2005438, 3035178, 3035178, 3035178, 2005438, 3266759, 4750003, 3340419, 3107760, 2535310, 2128714]⟩,
⟨50208,104728819677,17484335980,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 107609548, 107609548, 149277677, 175871566],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2884791, 5357528, 5357528, 5357528, 2884791, 5740991, 6731005, 3667751, 3667751, 2583642, 2165449]⟩,
⟨47855,104203012618,18206753549,0,0,0,0,[114276732, 114276732, 114276732, 114276732, 114276732, 114276732, 92943752, 92943752, 157883852, 157883852, 121261279, 77130097, 77130097, 77130097, 132900529, 77130097, 77130097, 77130097, 132900529, 72161594, 59068359, 107274568, 108412199, 149164900, 176674217],[3435878, 3435878, 3435878, 3435878, 3435878, 3435878, 4274752, 4274752, 2440289, 2440289, 3234199, 5193652, 5193652, 5193652, 2930988, 5193652, 5193652, 5193652, 2930988, 5564552, 6838801, 3679401, 3639836, 2585520, 2155752]⟩,
⟨47901,104887580122,17436875064,0,0,0,0,[114157687, 114157687, 114157687, 114157687, 114157687, 114157687, 92862220, 92862220, 152717147, 152717147, 117293037, 74606035, 74606035, 74606035, 132818997, 74606035, 74606035, 74606035, 132818997, 69800124, 59032121, 107259784, 107556822, 149160528, 175818840],[3440018, 3440018, 3440018, 3440018, 3440018, 3440018, 4278871, 4278871, 2526351, 2526351, 3345332, 5369916, 5369916, 5369916, 2932779, 5369916, 5369916, 5369916, 2932779, 5753241, 6842980, 3679915, 3669585, 2585593, 2166086]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 106555977003858009 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 106555977003858009 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 106555977003858009 ≤ 108834998710591767 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43971809384,0,221432255],
![0,0,0,0],
![787258311005,83888586018,6692105901,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,868821693],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530845,0,237517304],
![0,0,0,0],
![0,489677084705,72701706587,1476667649],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,912193081010,62787659650,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1108104441000,96056811590,16086406101,546039472]
  | some i => match i.val with
    | 1 => ![448961398827,135382456854,16086406096,402054099]
    | 3 => ![414257559751,125050412742,18424294602,437450698]
    | 4 => ![414257559751,135382456854,16086406096,437450698]
    | 5 => ![1065815812505,96056811590,16086406101,568661411]
    | 7 => ![1158822205361,96841355076,16825629974,519071820]
    | 9 => ![1046388546821,94976680800,17793027696,579053928]
    | 10 => ![1158419078149,96834123262,16819776600,519275259]
    | 12 => ![1003619624609,94530076596,17359052287,604980533]
    | 13 => ![1179812611669,115696569472,17130402024,512458248]
    | 15 => ![1338547399153,95962737623,16114600364,543795073]
    | 16 => ![1951579818746,123337975135,28336142793,332400310]
    | 17 => ![1128724207187,95962737623,16114600364,543795073]
    | 18 => ![1070924542024,95263841445,16693449911,565928432]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135359811558,16082729570,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 152846456, 152846456, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69859219, 47430497, 102526396, 106068622, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2524197, 2524197, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5747876, 8564820, 3855119, 3721342, 2608908, 2166086]⟩,
⟨67524,125029436148,18420240490,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 168533965, 168533965, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 108665777, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2262891, 2262891, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 3869889, 3631017, 2610628, 2166086]⟩,
⟨67524,135359811558,16082729570,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 152846456, 152846456, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69859219, 46574327, 102177084, 106068622, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2524197, 2524197, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5747876, 8727021, 3869889, 3721342, 2610628, 2166086]⟩,
⟨52162,96040517676,16082786042,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 152846456, 152846456, 117392341, 74669198, 74669198, 74669198, 125616208, 74669198, 74669198, 74669198, 125616208, 69859219, 55830803, 105953667, 106068622, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 3112237, 5364887, 5364887, 5364887, 3112237, 5747876, 7246150, 3725339, 3721342, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886347,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 157806735, 157806735, 121202040, 77092417, 77092417, 77092417, 130778797, 77092417, 77092417, 77092417, 130778797, 72126341, 58125343, 106889824, 106889824, 149051129, 176640042],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2441574, 2441574, 3235858, 5196259, 5196259, 5196259, 2977592, 5196259, 5196259, 5196259, 2977592, 5567359, 6950890, 3692782, 3692782, 2587415, 2156165]⟩,
⟨51492,94960561336,17789134975,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 164298090, 164298090, 124537837, 80263603, 80263603, 80263603, 124537837, 80263603, 80263603, 80263603, 124537837, 75093248, 55351515, 105758120, 107964504, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2333448, 2333448, 3142437, 4976844, 4976844, 4976844, 3142437, 4976844, 4976844, 4976844, 3142437, 5334583, 7307825, 3732140, 3655406, 2592990, 2157334]⟩,
⟨54930,96817703807,16816036632,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 157767459, 157767459, 121171874, 77073229, 77073229, 77073229, 130756420, 77073229, 77073229, 77073229, 130756420, 72108389, 58115398, 106883322, 106883322, 149049929, 176633539],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2442228, 2442228, 3236703, 5197587, 5197587, 5197587, 2978084, 5197587, 5197587, 5197587, 2978084, 5568788, 6952170, 3693008, 3693008, 2587435, 2156244]⟩,
⟨51440,94514029262,17355222308,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 161386062, 161386062, 122163824, 78841006, 78841006, 78841006, 122163824, 78841006, 78841006, 78841006, 122163824, 73762291, 54296372, 105327629, 107482402, 148589181, 176456200],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2381953, 2381953, 3208923, 5075274, 5075274, 5075274, 3208923, 5075274, 5075274, 5075274, 3208923, 5437098, 7458352, 3747112, 3672173, 2595110, 2158386]⟩,
⟨59598,115677103592,17126573317,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 159851791, 159851791, 122772727, 78091477, 78091477, 78091477, 131943929, 78091477, 78091477, 78091477, 131943929, 73061044, 58643193, 107101103, 107228395, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2407509, 2407509, 3191870, 5127134, 5127134, 5127134, 2952000, 5127134, 5127134, 5127134, 2952000, 5492934, 6887830, 3685434, 3681007, 2586375, 2154052]⟩,
⟨49350,95946458903,16110987682,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 97055924, 97055924, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 106099943, 106099943, 149586066, 175850161],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4086427, 4086427, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 6446336, 3720252, 3720252, 2578505, 2165707]⟩,
⟨29424,123317275112,28330642038,0,0,0,0,[190138819, 190138819, 190138819, 190138819, 170456466, 190138819, 131084051, 131084051, 202924353, 202924353, 174783082, 114824547, 114824547, 114824547, 174783082, 114824547, 114824547, 114824547, 174783082, 107427874, 77683286, 114869339, 119676824, 151410705, 178386501],[1993088, 1993088, 1993088, 1993088, 2230868, 1993088, 2970887, 2970887, 1838628, 1838628, 2178599, 3416826, 3416826, 3416826, 2178599, 3416826, 3416826, 3416826, 2178599, 3674069, 5155377, 3415268, 3278573, 2548112, 2135066]⟩,
⟨50208,95946458903,16110980360,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 129108119, 74761620, 74761620, 74761620, 129108119, 69945687, 57382801, 106099943, 106099943, 148961545, 175850161],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4669382, 4669382, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3014444, 5357528, 5357528, 5357528, 3014444, 5740991, 7046440, 3720252, 3720252, 2588908, 2165707]⟩,
⟨47855,95247675602,16689745959,0,0,0,0,[104338198, 104338198, 104338198, 104338198, 104338198, 104338198, 82200752, 82200752, 156919791, 156919791, 120520830, 76659123, 76659123, 76659123, 125899783, 76659123, 76659123, 76659123, 125899783, 71720958, 55956839, 106005089, 106742986, 148789509, 176493203],[3781523, 3781523, 3781523, 3781523, 3781523, 3781523, 4860243, 4860243, 2456348, 2456348, 3254936, 5226239, 5226239, 5226239, 3104295, 5226239, 5226239, 5226239, 3104295, 5599637, 7229932, 3723551, 3697888, 2591773, 2157939]⟩,
⟨47901,96040517676,16082784627,0,0,0,0,[107941629, 107941629, 107941629, 107941629, 107941629, 107941629, 84264531, 84264531, 152846456, 152846456, 117392341, 74669198, 74669198, 74669198, 127963562, 74669198, 74669198, 74669198, 127963562, 69859219, 56874097, 106068622, 106068622, 148900172, 175818840],[3656202, 3656202, 3656202, 3656202, 3656202, 3656202, 4737470, 4737470, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 3046498, 5364887, 5364887, 5364887, 3046498, 5747876, 7111900, 3721342, 3721342, 2589930, 2166086]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 103485920951193677 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 103485920951193677 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 103485920951193677 ≤ 105764942657927435 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,40460446477,1767676126,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1009870861],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988726558,0,272023032],
![0,0,0,0],
![293038446695,1454111196777,136062620084,1603424481],
![7393173695797,0,0,0],
![39922770140767,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955214,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,125901647389,18231680840,402054099]
    | 3 => ![414257559523,120934229008,19355689884,437450775]
    | 4 => ![414257558634,125901647389,18231680840,437450775]
    | 5 => ![1379896531196,105722640912,18231680840,532874369]
    | 7 => ![1510636588171,105741497675,18246188759,477003326]
    | 9 => ![1353830289897,103710500866,20651633119,544803462]
    | 10 => ![1509435478983,105722640912,18231680840,477463315]
    | 12 => ![1289366741649,104956896781,20342252693,574305735]
    | 13 => ![1519722013252,105885553567,19203984805,473930438]
    | 15 => ![2544199275930,105721692352,18232044750,477426057]
    | 16 => ![3552982493183,135006196689,43059257086,332400310]
    | 17 => ![2176282265462,105721692352,18232044750,477426057]
    | 18 => ![2116867826596,108253108441,19907170117,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657836,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 65558998, 65558998, 65558998, 66759210, 65558998, 65558998, 65558998, 66759210, 61335870, 36900977, 89471470, 173368745, 145283841, 173368310],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6138305, 6138305, 6138305, 6029324, 6138305, 6138305, 6138305, 6029324, 6577318, 11065507, 4450172, 2195685, 2658986, 2195690]⟩,
⟨67524,120913917208,19351485344,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64783086, 36044806, 89122158, 174617404, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6217981, 11332644, 4467819, 2180600, 2661255, 2195690]⟩,
⟨67524,125880533314,18227657836,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 65558998, 65558998, 65558998, 64832874, 65558998, 65558998, 65558998, 64832874, 61335870, 36044806, 89122158, 173368745, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6138305, 6138305, 6138305, 6212869, 6138305, 6138305, 6138305, 6212869, 6577318, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨52162,105704785896,18227714303,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65558998, 65558998, 65558998, 91273389, 65558998, 65558998, 65558998, 91273389, 61335870, 47796436, 93916747, 173368745, 146598328, 173368310],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138305, 6138305, 6138305, 4359139, 6138305, 6138305, 6138305, 4359139, 6577318, 8495493, 4225597, 2195685, 2630113, 2195690]⟩,
⟨53724,105723639613,18242215701,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134295329, 134295329, 98530483, 65606555, 65606555, 65606555, 98530483, 65606555, 65606555, 65606555, 98530483, 61380363, 51021891, 95232712, 173384862, 146987465, 173368310],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2900351, 2900351, 4024078, 6133973, 6133973, 6133973, 4024078, 6133973, 6133973, 6133973, 4024078, 6572187, 7949408, 4163518, 2195490, 2621790, 2195690]⟩,
⟨51492,103692970825,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73491742, 73491742, 73491742, 89826508, 73491742, 73491742, 73491742, 89826508, 68757609, 47153362, 93654377, 176057064, 146520744, 174285184],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5458641, 5458641, 5458641, 4432235, 5458641, 5458641, 5458641, 4432235, 5847891, 8617323, 4238852, 2163208, 2631817, 2184614]⟩,
⟨54930,105704785896,18227712839,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134197981, 134197981, 98463812, 65558998, 65558998, 65558998, 98463812, 65558998, 65558998, 65558998, 98463812, 61335870, 50992258, 95220622, 173368745, 146983890, 173368310],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2902489, 2902489, 4026898, 6138305, 6138305, 6138305, 4026898, 6138305, 6138305, 6138305, 4026898, 6577318, 7954079, 4164029, 2195685, 2621849, 2195690]⟩,
⟨51440,104939165439,20337940905,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72477575, 72477575, 72477575, 86248273, 72477575, 72477575, 72477575, 86248273, 67808772, 45562996, 93005518, 146945235, 146328874, 174153919],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5539392, 5539392, 5539392, 4619459, 5539392, 5539392, 5539392, 4619459, 5934035, 8923020, 4271632, 2622493, 2636032, 2186200]⟩,
⟨59598,105867672239,19199821199,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140722256, 140722256, 99034800, 68746267, 68746267, 68746267, 99034800, 68746267, 68746267, 68746267, 99034800, 64317824, 51246037, 95324162, 174448875, 147014507, 174448440],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2759182, 2759182, 4002754, 5848920, 5848920, 5848920, 4002754, 5848920, 5848920, 5848920, 4002754, 6265758, 7914083, 4159651, 2182636, 2621339, 2182641]⟩,
⟨49350,105703837489,18228090085,0,0,0,0,[122332709, 122332709, 122332709, 122332709, 122332709, 122332709, 112521735, 112521735, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520683, 105636055, 173369149, 150063777, 173368714],[3204193, 3204193, 3204193, 3204193, 3204193, 3204193, 3496914, 3496914, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5235818, 3736385, 2195680, 2570548, 2195685]⟩,
⟨29424,134983612162,43051378439,0,0,0,0,[202924353, 208662045, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 146945235, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 129133695, 202924353, 137479435, 101408143, 115789978, 200949637, 153066335, 178763248],[1838628, 1791367, 2230868, 1838628, 2230868, 2230868, 1838628, 2230868, 1838628, 2230868, 2622493, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 3013727, 1838628, 2830411, 3902402, 3387426, 1862484, 2520534, 2130515]⟩,
⟨50208,105703837489,18228082762,0,0,0,0,[122332709, 122332709, 122332709, 122332709, 122332709, 122332709, 112521735, 112521735, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67443886, 101932781, 173369149, 148968703, 173368714],[3204193, 3204193, 3204193, 3204193, 3204193, 3204193, 3496914, 3496914, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5967163, 3880219, 2195680, 2588788, 2195685]⟩,
⟨47855,108234844736,19902947126,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145440711, 145440711, 111704434, 71051348, 71051348, 71051348, 132181094, 71051348, 71051348, 71051348, 132181094, 66474418, 65978087, 101334744, 175230042, 148791861, 175229606],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2655540, 2655540, 3525338, 5652954, 5652954, 5652954, 2946791, 5652954, 5652954, 5652954, 2946791, 6055180, 6100242, 3905506, 2173199, 2591734, 2173204]⟩,
⟨60285,106579376829,21592378727,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76590563, 76590563, 76590563, 101526845, 76590563, 76590563, 76590563, 101526845, 71656812, 52353640, 95776057, 177107220, 147148134, 174714403],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2600909, 2600909, 3897383, 5230983, 5230983, 5230983, 3897383, 5230983, 5230983, 5230983, 3897383, 5604745, 7739524, 4140544, 2150521, 2619114, 2179428]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 106998964260192292 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 106998964260192292 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 106998964260192292 ≤ 109391252043254082 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![307966088557,68036888252,4013745411,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047990587],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7298746600,0,251768454],
![0,0,0,0],
![78123558429,515215074815,69823354004,1520776643],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,908380717199,67285296179,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426841146,105769179104,17145482621,531922680]
  | some i => match i.val with
    | 1 => ![448961411439,130701982850,17145482587,402054122]
    | 3 => ![414257554518,120934229008,19355689761,437450629]
    | 4 => ![414257554518,130701982850,17145482587,437450629]
    | 5 => ![1379896532204,105769179104,17145482621,531922680]
    | 7 => ![1510636588171,105741497675,18246188636,477003111]
    | 9 => ![1353830289897,103710579776,20651633264,535532923]
    | 10 => ![1509435478983,105722456682,18231680931,477409363]
    | 12 => ![1289366741649,104956896781,20342252591,562606809]
    | 13 => ![1519721951470,105885553567,19203984782,473930438]
    | 15 => ![1740650899177,104746732773,17488178093,498228071]
    | 16 => ![2283635360729,125489774631,35602946997,332400310]
    | 17 => ![1447879288740,104746732773,17488178093,498228071]
    | 18 => ![1414968392508,104265867447,18082894024,510834095]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130680093486,17141635012,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64893059, 39196622, 96323350, 101072209, 147760845, 175818840],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6206688, 10403645, 4117403, 3916607, 2608908, 2166086]⟩,
⟨67524,120913917208,19351485221,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 103527523, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4132173, 3812789, 2610628, 2166086]⟩,
⟨67524,130680093486,17141635012,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64893059, 38340451, 95974038, 101072209, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6206688, 10642971, 4132173, 3916607, 2610628, 2166086]⟩,
⟨52162,105751316572,17141691513,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 141980854, 141980854, 108367931, 69361106, 69361106, 69361106, 108367931, 69361106, 69361106, 69361106, 108367931, 64893059, 50092081, 100768627, 101072209, 149075332, 175818840],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2731537, 2731537, 3641376, 5793099, 5793099, 5793099, 3641376, 5793099, 5793099, 5793099, 3641376, 6206688, 8096603, 3929443, 3916607, 2587012, 2166086]⟩,
⟨53724,105723639613,18242215578,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 102084592, 102294981, 149464469, 177041611],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2582159, 2582159, 3420470, 5500241, 5500241, 5500241, 3392046, 5500241, 5500241, 5500241, 3392046, 5892269, 7598104, 3873800, 3864904, 2580530, 2151314]⟩,
⟨51492,103693049723,20647278857,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 100506257, 104967183, 148997748, 176735714],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4940332, 4940332, 4940332, 3691696, 4940332, 4940332, 4940332, 3691696, 5296334, 8207957, 3940537, 3759648, 2588305, 2155009]⟩,
⟨54930,105704601696,18227712930,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 102072502, 102278864, 149460894, 177025495],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2583780, 2583780, 3423070, 5504027, 5504027, 5504027, 3393913, 5504027, 5504027, 5504027, 3393913, 5896308, 7602335, 3874311, 3865586, 2580590, 2151508]⟩,
⟨51440,104939165439,20337940803,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 99857398, 104623493, 148805878, 176604449],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5006132, 5006132, 5006132, 3820599, 5006132, 5006132, 5006132, 3820599, 5362656, 8483708, 3967973, 3771601, 2591501, 2156595]⟩,
⟨59598,105867672239,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 129133695, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 102176042, 103358994, 147657552, 177073514],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 3013727, 2475106, 3377922, 5264303, 5264303, 5264303, 3377922, 5264303, 5264303, 5264303, 3377922, 5640619, 7566102, 3869933, 3819914, 2610628, 2150928]⟩,
⟨49350,104729035373,17484343568,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 101452909, 101452909, 150149087, 176199539],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3034481, 5698090, 5698090, 5698090, 3034481, 6103330, 6847587, 3900510, 3900510, 2569127, 2161487]⟩,
⟨29424,125468727077,35596272599,0,0,0,0,[185083989, 185083989, 185083989, 185083989, 170456466, 185083989, 141437996, 141437996, 202924353, 231476010, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 109865224, 121576560, 151765234, 178629047],[2054155, 2054155, 2054155, 2054155, 2230868, 2054155, 2743461, 2743461, 1838628, 1603449, 2429484, 2997648, 2997648, 2997648, 2429484, 2997648, 2997648, 2997648, 2429484, 3227509, 5546524, 3589302, 3225370, 2542207, 2132136]⟩,
⟨50208,104729035373,17484336246,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 101452909, 101452909, 149277677, 176199539],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3510137, 5698090, 5698090, 5698090, 3510137, 6103330, 7831622, 3900510, 3900510, 2583642, 2161487]⟩,
⟨47855,104248247710,18078965666,0,0,0,0,[114680304, 114680304, 114680304, 114680304, 114680304, 114680304, 93220149, 93220149, 148270995, 148270995, 110314690, 72433995, 72433995, 72433995, 110314690, 72433995, 72433995, 72433995, 110314690, 67768001, 50957329, 101121643, 102113577, 149179720, 176860208],[3421842, 3421842, 3421842, 3421842, 3421842, 3421842, 4260789, 4260789, 2600410, 2600410, 3573671, 5542862, 5542862, 5542862, 3573671, 5542862, 5542862, 5542862, 3573671, 5937737, 7959583, 3914516, 3872574, 2585274, 2153505]⟩,
⟨47901,105751316572,17141690098,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 141980854, 141980854, 107398223, 69361106, 69361106, 69361106, 107398223, 69361106, 69361106, 69361106, 107398223, 64893059, 49661089, 100592786, 101072209, 149023335, 175818840],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2731537, 2731537, 3675100, 5793099, 5793099, 5793099, 3675100, 5793099, 5793099, 5793099, 3675100, 6206688, 8171233, 3936878, 3916607, 2587878, 2166086]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 105278420483891289 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 105278420483891289 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 105278420483891289 ≤ 107557442190625047 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,41435651132,2511543018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989069081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![293038446695,1454112203402,136062256252,1624284715],
![7393173695797,0,0,0],
![39922770140767,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713404008,493845717]
  | some i => match i.val with
    | 1 => ![448961411439,129187478584,17488177858,402054099]
    | 3 => ![414257559523,120934229008,19355689492,437450775]
    | 4 => ![414257558634,129187478584,17488177858,437450775]
    | 5 => ![1379896531196,104746662514,17488177858,532820510]
    | 7 => ![1510636588171,105741497675,18246188516,477003111]
    | 9 => ![1353830289897,103710500866,20651633350,544749604]
    | 10 => ![1509435478983,105722456682,18231681134,477409456]
    | 12 => ![1289366741649,104956896781,20342252865,574251876]
    | 13 => ![1519722013252,105885553567,19203984933,473930438]
    | 15 => ![1955690201978,104746662514,17488177858,498227839]
    | 16 => ![2666491341833,132484521144,36881825619,332400310]
    | 17 => ![1592443715006,104746662514,17488177858,498227839]
    | 18 => ![1612537011818,105652081741,18178072226,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129165833823,17484274936,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 65560191, 65560191, 65560191, 66759210, 65560191, 65560191, 65560191, 66759210, 61336986, 36900977, 89471470, 173368745, 145283841, 173368310],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6138183, 6138183, 6138183, 6029324, 6138183, 6138183, 6138183, 6029324, 6577190, 11065507, 4450172, 2195685, 2658986, 2195690]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 89122158, 170456466, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6109920, 11332644, 4467819, 2230868, 2661255, 2195690]⟩,
⟨67524,129165833823,17484274936,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 65560191, 65560191, 65560191, 64832874, 65560191, 65560191, 65560191, 64832874, 61336986, 36044806, 89122158, 173368745, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6138183, 6138183, 6138183, 6212869, 6138183, 6138183, 6138183, 6212869, 6577190, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨52162,104728965126,17484331402,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93916747, 173368745, 146598328, 173368310],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4225597, 2195685, 2630113, 2195690]⟩,
⟨53724,105723639613,18242215458,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95232712, 146945235, 146987465, 173368310],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2790713, 2790713, 4024078, 5912589, 5912589, 5912589, 4024078, 5912589, 5912589, 5912589, 4024078, 6333131, 7949408, 4163518, 2622493, 2621790, 2195690]⟩,
⟨51492,103692970825,20647278943,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93654377, 176883020, 146520744, 174285184],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5276675, 5276675, 5276675, 4432235, 5276675, 5276675, 5276675, 4432235, 5653940, 8617323, 4238852, 2153230, 2631817, 2184614]⟩,
⟨54930,105704601696,18227713133,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95220622, 174194701, 146983890, 174194266],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2792851, 2792851, 4026898, 5916906, 5916906, 5916906, 4026898, 5916906, 5916906, 5916906, 4026898, 6337700, 7954079, 4164029, 2185707, 2621849, 2185712]⟩,
⟨51440,104939165439,20337941077,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 93005518, 176539330, 146328874, 174153919],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5346845, 5346845, 5346845, 4619459, 5346845, 5346845, 5346845, 4619459, 5729490, 8923020, 4271632, 2157382, 2636032, 2186200]⟩,
⟨59598,105867672239,19199821327,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95324162, 175274831, 147014507, 174622984],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2673955, 2673955, 4002754, 5642336, 5642336, 5642336, 4002754, 5642336, 5642336, 5642336, 4002754, 6043853, 7914083, 4159651, 2172658, 2621339, 2180533]⟩,
⟨49350,104728965126,17484343333,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 129133695, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 99712408, 173368745, 148312129, 173368310],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 3013727, 2902436, 3832074, 6138183, 6138183, 6138183, 3178939, 6138183, 6138183, 6138183, 3178939, 6577190, 6503593, 3974103, 2195685, 2599725, 2195690]⟩,
⟨29424,132462343887,36874944672,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 162689524, 162689524, 237545697, 202924353, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 106866988, 194913099, 150427769, 173368310],[1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 2360241, 2360241, 1553453, 1838628, 2360241, 3013727, 3013727, 3013727, 2360241, 3013727, 3013727, 3013727, 2360241, 3246690, 5027068, 3693576, 1935411, 2564485, 2195690]⟩,
⟨50208,104728965126,17484336011,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 96056144, 173368745, 147230957, 173368310],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3832074, 3832074, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3832074, 6138183, 6138183, 6138183, 3832074, 6577190, 7637709, 4128701, 2195685, 2617734, 2195690]⟩,
⟨47855,105634238121,18174128497,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 138829695, 138829695, 104186761, 67821704, 67821704, 67821704, 104186761, 67821704, 67821704, 67821704, 104186761, 63452819, 53535854, 96258393, 174135147, 147290763, 174134712],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2800753, 2800753, 3786789, 5932861, 5932861, 5932861, 3786789, 5932861, 5932861, 5932861, 3786789, 6354583, 7566934, 4120149, 2186426, 2616738, 2186432]⟩,
⟨54277,105024387739,17709486287,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 94788719, 173618948, 146856174, 173618513],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2869240, 2869240, 4127607, 6071152, 6071152, 6071152, 4127607, 6071152, 6071152, 6071152, 4127607, 6500921, 8124036, 4182291, 2192662, 2624449, 2192668]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 104406502387990039 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 104406502387990039 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 104406502387990039 ≤ 106731546832457084 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,41435651132,2511543018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989069081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![293038446695,1453100044070,136401455756,1623352830],
![7402812546348,0,0,0],
![39913131290216,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426840464,105758821846,17148978402,537335984]
  | some i => match i.val with
    | 1 => ![448961411439,130686534032,17148978402,402054099]
    | 3 => ![414257559523,120934229008,19355689492,437450775]
    | 4 => ![414257558634,130686534032,17148978402,437450775]
    | 5 => ![1379896525519,105758821846,17148978402,537335798]
    | 7 => ![1510636588171,105741497675,18246188516,477003111]
    | 9 => ![1353830289897,103710500866,20651633464,541270641]
    | 10 => ![1509435478983,105722456682,18231681248,477409363]
    | 12 => ![1289366741649,104956896781,20342252979,570772913]
    | 13 => ![1519722013252,105885553567,19203985023,473930438]
    | 15 => ![1679988349761,104746854194,17488177894,498227839]
    | 16 => ![2503756333686,132484521144,32815247430,332400310]
    | 17 => ![1447879288058,104746854194,17488177894,498227965]
    | 18 => ![1421051056574,104321111774,17846572803,510506326]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130664647162,17145130263,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64448275, 64448275, 64448275, 66759210, 64448275, 64448275, 64448275, 66759210, 60296697, 36900977, 89568490, 173368745, 145283841, 173368310],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6252362, 6252362, 6252362, 6029324, 6252362, 6252362, 6252362, 6029324, 6697153, 11065507, 4445270, 2195685, 2658986, 2195690]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 89219178, 175820175, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6109920, 11332644, 4462918, 2166070, 2661255, 2195690]⟩,
⟨67524,130664647162,17145130263,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64448275, 64448275, 64448275, 64832874, 64448275, 64448275, 64448275, 64832874, 60296697, 36044806, 89219178, 173368745, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6252362, 6252362, 6252362, 6212869, 6252362, 6252362, 6252362, 6212869, 6697153, 11332644, 4462918, 2195685, 2661255, 2195690]⟩,
⟨52162,105740960986,17145186729,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 131924353, 131924353, 91273389, 64448275, 64448275, 64448275, 91273389, 64448275, 64448275, 64448275, 91273389, 60296697, 47796436, 94013767, 173368745, 146598328, 173368310],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2952430, 2952430, 4359139, 6252362, 6252362, 6252362, 4359139, 6252362, 6252362, 6252362, 4359139, 6697153, 8495493, 4220695, 2195685, 2630113, 2195690]⟩,
⟨53724,105723639613,18242215458,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95329732, 174587633, 146987465, 174587198],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2790713, 2790713, 4024078, 5912589, 5912589, 5912589, 4024078, 5912589, 5912589, 5912589, 4024078, 6333131, 7949408, 4159416, 2180960, 2621790, 2180965]⟩,
⟨51492,103692970825,20647279057,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93751397, 177259836, 146520744, 174285184],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5276675, 5276675, 5276675, 4432235, 5276675, 5276675, 5276675, 4432235, 5653940, 8617323, 4233950, 2148677, 2631817, 2184614]⟩,
⟨54930,105704601696,18227713247,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95317642, 174571517, 146983890, 174571082],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2792851, 2792851, 4026898, 5916906, 5916906, 5916906, 4026898, 5916906, 5916906, 5916906, 4026898, 6337700, 7954079, 4159927, 2181155, 2621849, 2181160]⟩,
⟨51440,104939165439,20337941191,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 93102538, 176916146, 146328874, 174153919],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5346845, 5346845, 5346845, 4619459, 5346845, 5346845, 5346845, 4619459, 5729490, 8923020, 4266730, 2152829, 2636032, 2186200]⟩,
⟨59598,105867672239,19199821417,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95421182, 175651647, 147014507, 174622984],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2673955, 2673955, 4002754, 5642336, 5642336, 5642336, 4002754, 5642336, 5642336, 5642336, 4002754, 6043853, 7914083, 4155549, 2168106, 2621339, 2180533]⟩,
⟨49350,104729156775,17484343369,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 97034346, 173745561, 147491526, 173745126],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3656577, 6138183, 6138183, 6138183, 3656577, 6577190, 7329347, 4087340, 2191133, 2613394, 2191138]⟩,
⟨29424,132462343887,32809023266,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 153656446, 153656446, 224356349, 202924353, 153656446, 115803216, 115803216, 115803216, 153656446, 115803216, 115803216, 115803216, 153656446, 108343497, 75522923, 105325996, 146945235, 149943402, 176626742],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2510705, 2510705, 1662094, 1838628, 2510705, 3387056, 3387056, 3387056, 2510705, 3387056, 3387056, 3387056, 2510705, 3642225, 5304853, 3747169, 2622493, 2572553, 2156326]⟩,
⟨50208,104729156775,17484336047,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 94698049, 146945235, 146800673, 173745126],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2902436, 2902436, 4171372, 6138183, 6138183, 6138183, 4171372, 6138183, 6138183, 6138183, 4171372, 6577190, 8203695, 4186125, 2622493, 2625669, 2191138]⟩,
⟨47855,104303483116,17842682613,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 93557789, 93557789, 136605294, 136605294, 93557789, 66735030, 66735030, 66735030, 93557789, 66735030, 66735030, 66735030, 93557789, 62436145, 48811750, 94428009, 174143701, 146720821, 174143266],[3404697, 3404697, 3404697, 3404697, 3404697, 3404697, 4243731, 4243731, 2849612, 2849612, 4243731, 6031520, 6031520, 6031520, 4243731, 6031520, 6031520, 6031520, 4243731, 6458982, 8318304, 4199768, 2186323, 2627423, 2186328]⟩,
⟨47901,105740960986,17145185314,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 131853918, 131853918, 90303682, 64448275, 64448275, 64448275, 90303682, 64448275, 64448275, 64448275, 90303682, 60296697, 47365444, 93837926, 173368745, 146546331, 173368310],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2953977, 2953977, 4408128, 6252362, 6252362, 6252362, 4408128, 6252362, 6252362, 6252362, 4408128, 6697153, 8577144, 4229579, 2195685, 2631255, 2195690]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 103111381987623975 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 103111381987623975 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 103111381987623975 ≤ 105390403694357733 := by decide +kernel
end p_11_9_9_0_0_v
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

namespace p_15_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11416602100,0,228564036],
![0,0,0,0],
![831435788796,106778145140,4546831104,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930319875],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517304],
![0,0,0,0],
![0,487917548656,74651590378,1407602983],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,913952814141,60837775858,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955256,458747542]
  | some i => match i.val with
    | 1 => ![448961398827,125901647389,18231680884,402054099]
    | 3 => ![414257560091,119514527147,19676930784,437450639]
    | 4 => ![414257560091,125901647389,18231680884,437450639]
    | 5 => ![1379896541360,105722567159,18231680884,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003111]
    | 9 => ![1353830285784,105761325527,20651633119,535532923]
    | 10 => ![1509435478983,105722567159,18231680884,477409930]
    | 12 => ![1289366745691,106377644566,20342252647,562606809]
    | 13 => ![1519722013252,105885553567,19203984801,473930438]
    | 15 => ![2427643640314,105722567159,18231680884,477409930]
    | 16 => ![3437591009549,135814804121,44520619398,332400310]
    | 17 => ![2176295156769,105722567159,18231680884,477409930]
    | 18 => ![2116867809042,108253108441,19907169852,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657880,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 108234743, 147760845, 175818840],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3342551, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 3855119, 3646008, 2608908, 2166086]⟩,
⟨67524,119494444640,19672674362,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 109840268, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3590170, 2610628, 2166086]⟩,
⟨67524,125880533314,18227657880,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 108234743, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3342551, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3646008, 2610628, 2166086]⟩,
⟨52162,105704712155,18227714347,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 106971673, 108234743, 149075332, 175818840],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7421387, 3689935, 3646008, 2587012, 2166086]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 108250860, 108250860, 149464469, 175834957],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2522576, 2522576, 3340457, 5361100, 5361100, 5361100, 2760319, 5361100, 5361100, 5361100, 2760319, 5744333, 6995235, 3645447, 3645447, 2580530, 2165891]⟩,
⟨51492,105743464263,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 106709303, 110923062, 148997748, 176735714],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2253719, 2253719, 2997687, 4852247, 4852247, 4852247, 2561338, 4852247, 4852247, 4852247, 2561338, 5183214, 7513201, 3699060, 3552513, 2588305, 2155009]⟩,
⟨54930,105704712155,18227712883,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 108234743, 108234743, 149460894, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6999048, 3646008, 3646008, 2580590, 2166086]⟩,
⟨51440,106359683761,20337940859,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 106060444, 110579372, 148805878, 176604449],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2288298, 2288298, 3037930, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5248865, 7744537, 3721626, 3564466, 2591501, 2156595]⟩,
⟨59598,105867672239,19199821195,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 108379088, 109314873, 149491511, 176898970],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2415523, 2415523, 3202217, 5143394, 5143394, 5143394, 2630478, 5143394, 5143394, 5143394, 2630478, 5510441, 6966392, 3640988, 3608443, 2580080, 2153037]⟩,
⟨49350,105704712155,18227726277,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 107634735, 107634735, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 108234743, 108234743, 152193863, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3666875, 3666875, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4967129, 3646008, 3646008, 2535067, 2166086]⟩,
⟨29424,135792088998,44512504730,0,0,0,0,[202924353, 210501909, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 160845866, 160845866, 160845866, 202924353, 160845866, 160845866, 160845866, 250671240, 150484629, 105320187, 127683430, 137439059, 155199886, 180978810],[1838628, 1776212, 1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2390951, 2390951, 2390951, 1838628, 2390951, 2390951, 2390951, 1445339, 2563538, 3747371, 3054343, 2831298, 2484996, 2103749]⟩,
⟨50208,105704712155,18227718955,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 107634735, 107634735, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 108234743, 108234743, 151445745, 175818840],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3666875, 3666875, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 5402004, 3646008, 3646008, 2547528, 2166086]⟩,
⟨47855,108234844736,19902946861,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 110096040, 110096040, 151268865, 177680136],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2336928, 2336928, 3100726, 4983905, 4983905, 4983905, 2556261, 4983905, 4983905, 4983905, 2556261, 5341189, 5518742, 3581275, 3581275, 2550475, 2143600]⟩,
⟨60285,106579376829,21592378769,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 170456466, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 108830983, 111973218, 149625138, 177164933],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 2230868, 2170810, 2890676, 4652030, 4652030, 4652030, 2382549, 4652030, 4652030, 4652030, 2382549, 4982617, 6833714, 3625271, 3515990, 2577854, 2149824]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 109671740189699787 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 109671740189699787 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 109671740189699787 ≤ 112064027972761577 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78379130482,0,0,540698688],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250870694601,34353467217,0,303952614],
![0,0,0,0],
![221516388539,55161705967,2666524690,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1132335925],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573315,0,288546050],
![0,0,0,0],
![496008995722,1450942917578,137194660799,1507686701],
![7559217227463,0,0,0],
![39756726609101,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![854060484226,88872738582,16200791617,552121468]
  | some i => match i.val with
    | 1 => ![448961411439,134876942461,16200791560,402054099]
    | 3 => ![414257566223,124582448164,18530183664,437450678]
    | 4 => ![414257566223,133902385845,16421309835,437450678]
    | 5 => ![763108715895,93269417517,16200791617,626843236]
    | 7 => ![854060484226,96844490524,16200791617,552121468]
    | 9 => ![749842126896,91170377733,16200791617,640241268]
    | 10 => ![822623206254,88213105104,18112956611,573931963]
    | 12 => ![725617603842,93809194052,16351974728,664798224]
    | 13 => ![850192733781,115416212348,17189656022,554621258]
    | 15 => ![1046863469799,90648457788,17651606849,493651549]
    | 16 => ![1458958759878,115232744950,27118874909,313446505]
    | 17 => ![880552954379,88210808192,16367570380,534998903]
    | 18 => ![841622622216,87559870165,16840480654,560160355]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134854378809,16197096560,140361184,2767113,103142248,3829079,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 91142784, 173368745, 145283841, 173368310],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7552461, 7552461, 3138105, 3138105, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4365737, 2195685, 2658986, 2195690]⟩,
⟨67524,124561547150,18526112450,129511539,3005428,95169554,4166189,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 90793472, 175956461, 145180548, 173368310],[6564750, 6564750, 6564750, 6564750, 6564750, 6564750, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4383384, 2164423, 2661255, 2195690]⟩,
⟨67524,133879979592,16417579219,129511539,3005428,95169554,4166189,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 90793472, 173613718, 145180548, 173368310],[6564750, 6564750, 6564750, 6564750, 6564750, 6564750, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4383384, 2192726, 2661255, 2195690]⟩,
⟨52162,93253573789,16197153084,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69887249, 69887249, 126601882, 126601882, 85154986, 61848103, 61848103, 61848103, 85154986, 61848103, 61848103, 61848103, 85154986, 57864020, 42717560, 93515912, 173368745, 145985585, 173368310],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5745644, 5745644, 3084632, 3084632, 4684498, 6519367, 6519367, 6519367, 4684498, 6519367, 6519367, 6519367, 4684498, 6984517, 9532090, 4245847, 2195685, 2643572, 2195690]⟩,
⟨53724,96828069395,16197148906,0,0,0,0,[106523985, 106523985, 106523985, 106523985, 106523985, 106523985, 76155985, 76155985, 126601882, 126601882, 91423722, 61848103, 61848103, 61848103, 91423722, 61848103, 61848103, 61848103, 91423722, 57864020, 44961410, 94431389, 173368745, 146256295, 173368310],[3705505, 3705505, 3705505, 3705505, 3705505, 3705505, 5261051, 5261051, 3084632, 3084632, 4351544, 6519367, 6519367, 6519367, 4351544, 6519367, 6519367, 6519367, 4351544, 6984517, 9047232, 4199597, 2195685, 2637626, 2195690]⟩,
⟨51492,91154873016,16197156054,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68972866, 68972866, 126601882, 126601882, 84240603, 61848103, 61848103, 61848103, 84240603, 61848103, 61848103, 61848103, 84240603, 57864020, 42390263, 93382377, 173368745, 145946098, 173368310],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5828348, 5828348, 3084632, 3084632, 4738894, 6519367, 6519367, 6519367, 4738894, 6519367, 6519367, 6519367, 4738894, 6984517, 9605479, 4252593, 2195685, 2644439, 2195690]⟩,
⟨54930,88198078008,18109007785,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73989200, 73989200, 139432737, 139432737, 89256937, 68116291, 68116291, 68116291, 89256937, 68116291, 68116291, 68116291, 89256937, 63728429, 44185825, 94114955, 175492964, 146162725, 174040251],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5419031, 5419031, 2787507, 2787507, 4461010, 5906116, 5906116, 5906116, 4461010, 5906116, 5906116, 5906116, 4461010, 6326281, 9207369, 4215583, 2170023, 2639681, 2187573]⟩,
⟨51440,93793263145,16348307400,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67303221, 67303221, 127616338, 127616338, 82570959, 62343689, 62343689, 62343689, 82570959, 62343689, 62343689, 62343689, 82570959, 58327682, 41792625, 93138545, 173536694, 145873996, 173536259],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5979934, 5979934, 3056222, 3056222, 4838219, 6468476, 6468476, 6468476, 4838219, 6468476, 6468476, 6468476, 4838219, 6924853, 9746873, 4264911, 2193656, 2646023, 2193661]⟩,
⟨59598,115396791749,17185817745,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75889405, 75889405, 133237279, 133237279, 91157142, 65089658, 65089658, 65089658, 91157142, 65089658, 65089658, 65089658, 91157142, 60896763, 44865990, 94392458, 174467272, 146244783, 174096390],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5279496, 5279496, 2923591, 2923591, 4365012, 6186500, 6186500, 6186500, 4365012, 6186500, 6186500, 6186500, 4365012, 6627955, 9066933, 4201564, 2182414, 2637879, 2186895]⟩,
⟨49350,90633037365,17647745928,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89444686, 89444686, 136337025, 136337025, 104712424, 66603959, 66603959, 66603959, 104712424, 66603959, 66603959, 66603959, 104712424, 62313518, 49718009, 96372050, 174980452, 146830157, 174496864],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4451525, 4451525, 2855505, 2855505, 3768508, 6043419, 6043419, 6043419, 3768508, 6043419, 6043419, 6043419, 3768508, 6471575, 8161377, 4115343, 2176214, 2625021, 2182056]⟩,
⟨29424,115213353982,27113570752,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 117847826, 117847826, 199863520, 199863520, 133115563, 97638214, 97638214, 97638214, 133115563, 97638214, 97638214, 97638214, 133115563, 91348634, 59884715, 100520001, 185497616, 148056724, 175336001],[2091765, 2091765, 2091765, 2091765, 2091765, 2091765, 3329795, 3329795, 1875605, 1875605, 2926265, 4061806, 4061806, 4061806, 2926265, 4061806, 4061806, 4061806, 2926265, 4355338, 6744662, 3939956, 2049158, 2603979, 2171919]⟩,
⟨50208,88195781466,16363909519,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77981940, 77981940, 127720987, 127720987, 93249677, 62394813, 62394813, 62394813, 93249677, 62394813, 62394813, 62394813, 93249677, 58375513, 45614998, 94698049, 173554019, 146335148, 173553584],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5134713, 5134713, 3053291, 3053291, 4259297, 6463227, 6463227, 6463227, 4259297, 6463227, 6463227, 6463227, 4259297, 6918699, 8912283, 4186125, 2193447, 2635894, 2193452]⟩,
⟨47855,87544948570,16836752955,0,0,0,0,[104972636, 104972636, 104972636, 104972636, 104972636, 104972636, 75298711, 75298711, 130894270, 130894270, 90566448, 63945040, 63945040, 63945040, 90566448, 63945040, 63945040, 63945040, 90566448, 59825879, 44654555, 94306194, 174079374, 146219275, 174078939],[3759458, 3759458, 3759458, 3759458, 3759458, 3759458, 5320367, 5320367, 2975056, 2975056, 4394854, 6304038, 6304038, 6304038, 4394854, 6304038, 6304038, 6304038, 4394854, 6751446, 9110589, 4205922, 2187100, 2638439, 2187105]⟩,
⟨47901,88857604950,16197151669,0,0,0,0,[106523985, 106523985, 106523985, 106523985, 106523985, 106523985, 76155985, 76155985, 126601882, 126601882, 91423722, 61848103, 61848103, 61848103, 91423722, 61848103, 61848103, 61848103, 91423722, 57864020, 44961410, 94431389, 173368745, 146256295, 173368310],[3705505, 3705505, 3705505, 3705505, 3705505, 3705505, 5261051, 5261051, 3084632, 3084632, 4351544, 6519367, 6519367, 6519367, 4351544, 6519367, 6519367, 6519367, 4351544, 6984517, 9047232, 4199597, 2195685, 2637626, 2195690]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 96909235990749949 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 96909235990749949 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 96909235990749949 ≤ 99188257697483707 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![546998270584,81637913608,5196581585,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,915491283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7482281379,0,254677825],
![0,0,0,0],
![204768357123,515419305674,68739615957,1556561121],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907972120300,68428761669,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1066805432660,96594234065,15902919078,565527768]
  | some i => match i.val with
    | 1 => ![448961411439,136193358089,15902918970,402054099]
    | 3 => ![414257554518,125801079901,18254437049,437450760]
    | 4 => ![414257554518,136193358089,15902918970,437450760]
    | 5 => ![1065815812505,96594234065,15902919078,566135063]
    | 7 => ![1158822202935,96841355076,16825630131,519071553]
    | 9 => ![1046388546821,94976748844,17793027635,578059888]
    | 10 => ![1158419110408,96834123262,16819776655,519274791]
    | 12 => ![1003619624609,96183991249,17359052132,604312031]
    | 13 => ![1179812605040,115696569472,17130401757,511031207]
    | 15 => ![1379186266339,95962753870,16114600122,543795706]
    | 16 => ![1850771255061,119241085047,29612822734,314650402]
    | 17 => ![1128724207187,95962753870,16114600102,543795706]
    | 18 => ![1094240830184,95682297828,16642761771,551676303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136170581827,15899272079,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 96323350, 99801936, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2888333, 2888333, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4117403, 3970318, 2608908, 2166086]⟩,
⟨67524,125779982069,18250410370,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 102414232, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4132173, 3859862, 2610628, 2166086]⟩,
⟨67524,136170581827,15899272079,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 58649697, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 99801936, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6887080, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4132173, 3970318, 2610628, 2166086]⟩,
⟨52162,96577853354,15899328654,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 141580089, 141580089, 108739325, 69165316, 69165316, 69165316, 118860066, 69165316, 69165316, 69165316, 118860066, 64709882, 47596927, 99750621, 99801936, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2740340, 2740340, 3628459, 5810875, 5810875, 5810875, 3301447, 5810875, 5810875, 5810875, 3301447, 6225498, 8533290, 3972487, 3970318, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886504,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 147771589, 147771589, 113494652, 72190016, 72190016, 72190016, 125270416, 72190016, 72190016, 72190016, 125270416, 67539739, 49891467, 100686778, 100826974, 149051129, 176772234],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2608729, 2608729, 3463077, 5562289, 5562289, 5562289, 3121921, 5562289, 5562289, 5562289, 3121921, 5958460, 8131341, 3932904, 3926976, 2587415, 2154568]⟩,
⟨51492,94960629369,17789134914,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 154262943, 154262943, 117521059, 75361202, 75361202, 75361202, 117521059, 75361202, 75361202, 75361202, 117521059, 70506646, 47117639, 99555074, 101901653, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2500603, 2500603, 3338946, 5316043, 5316043, 5316043, 3338946, 5316043, 5316043, 5316043, 3338946, 5696325, 8624091, 3980756, 3881535, 2592990, 2157334]⟩,
⟨54930,96817703807,16816036687,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 147732313, 147732313, 113464486, 72170829, 72170829, 72170829, 125242631, 72170829, 72170829, 72170829, 125242631, 67521787, 49881522, 100682721, 100820471, 149049929, 176771413],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2609383, 2609383, 3464126, 5563817, 5563817, 5563817, 3122699, 5563817, 5563817, 5563817, 3122699, 5960090, 8133063, 3933075, 3927251, 2587435, 2154578]⟩,
⟨51440,96167676796,17355222153,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 151350916, 151350916, 114573263, 73938605, 73938605, 73938605, 114573263, 73938605, 73938605, 73938605, 114573263, 69175689, 46062496, 99124583, 101419551, 148589181, 176456200],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2549108, 2549108, 3425565, 5423060, 5423060, 5423060, 3425565, 5423060, 5423060, 5423060, 3425565, 5809933, 8823987, 3998958, 3901920, 2595110, 2158386]⟩,
⟨59598,115677103592,17126573050,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 149816645, 149816645, 115065339, 73189076, 73189076, 73189076, 126717152, 73189076, 73189076, 73189076, 126717152, 68474442, 50409317, 100898057, 101165544, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2574664, 2574664, 3408452, 5482740, 5482740, 5482740, 3081404, 5482740, 5482740, 5482740, 3081404, 5873599, 8045950, 3923970, 3912660, 2586375, 2154052]⟩,
⟨49350,95946475148,16110987440,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55328019, 100037092, 100037092, 149707024, 176053996],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 7311060, 3960374, 3960374, 2576490, 2163245]⟩,
⟨29424,119221046703,29607115786,0,0,0,0,[180317223, 180317223, 180317223, 180317223, 180317223, 180317223, 135260962, 135260962, 202924353, 202924353, 172962127, 114107177, 114107177, 114107177, 172962127, 114107177, 114107177, 114107177, 172962127, 106756715, 66962384, 107651602, 115032234, 151110657, 178181228],[2111741, 2111741, 2111741, 2111741, 2111741, 2111741, 2879141, 2879141, 1838628, 1838628, 2200597, 3441775, 3441775, 3441775, 2200597, 3441775, 3441775, 3441775, 2200597, 3697411, 6010878, 3666288, 3409603, 2553110, 2137546]⟩,
⟨50208,95946475148,16110980098,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 123195946, 69859219, 69859219, 69859219, 123195946, 65359085, 49148926, 100037092, 100037092, 148961545, 176053996],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3180018, 5747876, 5747876, 5747876, 3180018, 6158834, 8259919, 3960374, 3960374, 2588908, 2163245]⟩,
⟨47855,95666064401,16639066006,0,0,0,0,[106609864, 106609864, 106609864, 106609864, 106609864, 106609864, 83118061, 83118061, 146544520, 146544520, 112552212, 71590563, 71590563, 71590563, 120819226, 71590563, 71590563, 71590563, 120819226, 66978901, 48298195, 100036733, 100623826, 148858908, 176640729],[3702518, 3702518, 3702518, 3702518, 3702518, 3702518, 4805673, 4805673, 2631295, 2631295, 3495854, 5610020, 5610020, 5610020, 3246579, 5610020, 5610020, 5610020, 3246579, 6009379, 8407230, 3960390, 3935566, 2590617, 2156157]⟩,
⟨47901,96577853354,15899327239,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 81227109, 81227109, 141580089, 141580089, 108739325, 69165316, 69165316, 69165316, 118928274, 69165316, 69165316, 69165316, 118928274, 64709882, 47621342, 99760582, 99801936, 148777249, 175818840],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 4918164, 4918164, 2740340, 2740340, 3628459, 5810875, 5810875, 5810875, 3299537, 5810875, 5810875, 5810875, 3299537, 6225498, 8528664, 3972066, 3970318, 2591977, 2166086]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 101530915327227463 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 101530915327227463 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 101530915327227463 ≤ 103809937033961221 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![162706431695,55806802163,2214318466,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158193489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573314,0,284211943],
![0,0,0,0],
![496008995722,1451440579463,137027882054,1512224335],
![7478926910633,0,0,0],
![39837016925931,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136709987409,104854649054,17636632117,530235103]
  | some i => match i.val with
    | 1 => ![448961411439,132141405469,16819776530,402054099]
    | 3 => ![414257559585,122050107979,19103189803,437450760]
    | 4 => ![414257559585,132141405469,16819776530,437450760]
    | 5 => ![1065815782767,96834304840,16819776530,566135063]
    | 7 => ![1158822231552,96841355076,16825630185,519071532]
    | 9 => ![1046388546821,94976686424,17793027688,578059888]
    | 10 => ![1158419075559,96834304840,16819776622,519274987]
    | 12 => ![1003619469924,96183991249,17359052217,604312031]
    | 13 => ![1179812610457,97218071984,21035877393,511031186]
    | 15 => ![1660853924722,96834304840,16819776622,519274987]
    | 16 => ![1934600605550,122647930658,37179050252,332400310]
    | 17 => ![1380412521870,96834304840,16819776622,519274987]
    | 18 => ![1346472169594,97734509088,17442994987,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283627,16815981559,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 90334620, 173368745, 145283841, 173368310],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4406566, 2195685, 2658986, 2195690]⟩,
⟨67524,122029615956,19099026044,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89985308, 175905383, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4424213, 2165040, 2661255, 2195690]⟩,
⟨67524,132119283627,16815981559,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89985308, 173368745, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4424213, 2195685, 2661255, 2195690]⟩,
⟨52162,96817885356,16816038026,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93761891, 173368745, 146297299, 173368310],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3053291, 3053291, 4303575, 6463227, 6463227, 6463227, 4303575, 6463227, 6463227, 6463227, 4303575, 6918699, 8977057, 4233420, 2195685, 2636725, 2195690]⟩,
⟨53724,96824934454,16821886558,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94698049, 173375248, 146574125, 173374812],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 3052192, 3052192, 4041219, 6461256, 6461256, 6461256, 4013377, 6461256, 6461256, 6461256, 4013377, 6916629, 8533499, 4186125, 2195607, 2630645, 2195612]⟩,
⟨51492,94960566959,17789134967,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93566345, 170456466, 146239475, 174092759],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 6135913, 6135913, 6135913, 4371221, 6135913, 6135913, 6135913, 4371221, 6574493, 9076017, 4243299, 2230868, 2637995, 2186938]⟩,
⟨54930,96817885356,16816036654,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94693991, 173368745, 146572925, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 4014551, 6463227, 6463227, 6463227, 4014551, 6918699, 8535383, 4186330, 2195685, 2630671, 2195690]⟩,
⟨51440,96167676796,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 93135853, 173967825, 146112177, 173967390],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6281698, 6281698, 6281698, 4520144, 6281698, 6281698, 6281698, 4520144, 6727975, 9296809, 4265047, 2188448, 2640792, 2188453]⟩,
⟨59598,97201590519,21031417922,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94909328, 178052401, 146636601, 174364446],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2738100, 2738100, 3952204, 5256938, 5256938, 5256938, 3952204, 5256938, 5256938, 5256938, 3952204, 5632690, 8439182, 4177192, 2139103, 2629272, 2183656]⟩,
⟨49350,96817885356,16816050049,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 99751257, 173368745, 148068380, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 6733520, 3972460, 2195685, 2603785, 2195690]⟩,
⟨29424,122627342082,37172121302,0,0,0,0,[188484555, 188484555, 170456466, 188484555, 170456466, 170456466, 141038789, 141038789, 170456466, 202924353, 152253124, 129133695, 129133695, 129133695, 152253124, 129133695, 129133695, 129133695, 152253124, 120815265, 66734872, 102506658, 195985811, 148883164, 175901397],[2013073, 2013073, 2230868, 2013073, 2230868, 2230868, 2752230, 2752230, 2230868, 1838628, 2534080, 3013727, 3013727, 3013727, 2534080, 3013727, 3013727, 3013727, 2534080, 3246690, 6031534, 3855954, 1922451, 2590213, 2165088]⟩,
⟨50208,96817885356,16816042726,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 96928468, 173368745, 147233670, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3841772, 3841772, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3443540, 6463227, 6463227, 6463227, 3443540, 6918699, 7634499, 4091816, 2195685, 2617689, 2195690]⟩,
⟨47855,97717944214,17439169978,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 96586842, 174061077, 147132649, 174060641],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3940683, 3940683, 2952902, 2952902, 3906688, 6253442, 6253442, 6253442, 3524897, 6253442, 6253442, 6253442, 3524897, 6698288, 7759752, 4106261, 2187321, 2619371, 2187326]⟩,
⟨54277,104836934225,17632726795,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 94475477, 174276188, 146508310, 174275752],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2924362, 2924362, 4077818, 6188261, 6188261, 6188261, 4077818, 6188261, 6188261, 6188261, 4077818, 6629805, 8636849, 4197370, 2184722, 2632090, 2184728]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 100615688195155112 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 100615688195155112 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 100615688195155112 ≤ 102940732639622157 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6249518823,0,277268923],
![0,0,0,0],
![334851522675,86330259502,1534992171,23703453],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1263329497],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12604059323,0,303787273],
![0,0,0,0],
![638344864895,1447030756787,138275947966,1364432144],
![7554416918754,0,0,0],
![39761526917810,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![854815716641,88707084814,16251037027,551633382]
  | some i => match i.val with
    | 1 => ![448961411439,134654888568,16251036913,402054099]
    | 3 => ![414257557146,124376888525,18576696397,437450886]
    | 4 => ![414257557146,133617905520,16485680759,437450886]
    | 5 => ![763108762300,93036357758,16251037027,620698179]
    | 7 => ![854815716641,96614299394,16251037027,551633382]
    | 9 => ![749842133345,90937176854,16251037027,632562499]
    | 10 => ![822623053001,88210705871,18113497973,573931944]
    | 12 => ![725617692875,93807437428,16352341491,655306358]
    | 13 => ![850192850270,115416212348,17189656212,554621258]
    | 15 => ![1071493462357,90648459262,17651607032,493651549]
    | 16 => ![1366641987316,110117336043,28288011601,348807104]
    | 17 => ![880552915044,88210714478,16367570619,534998903]
    | 18 => ![849686056478,88846102647,16633513322,554948823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134632360780,16247333798,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 91194348, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 91094466, 173368745, 145283841, 173368310],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3691055, 3691055, 4363132, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4368178, 2195685, 2658986, 2195690]⟩,
⟨67524,124356020710,18572617671,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90745154, 175952314, 145180548, 173368310],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4385825, 2164473, 2661255, 2195690]⟩,
⟨67524,133595545212,16481939748,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90745154, 173629410, 145180548, 173368310],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4385825, 2192536, 2661255, 2195690]⟩,
⟨52162,93020551670,16247390379,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 42835987, 93515912, 173368745, 145999873, 173368310],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3287829, 3287829, 4339462, 6927955, 6927955, 6927955, 3592644, 6927955, 6927955, 6927955, 3592644, 7422451, 9505535, 4245847, 2195685, 2643258, 2195690]⟩,
⟨53724,96597915443,16247386201,0,0,0,0,[106618168, 106618168, 106618168, 106618168, 106618168, 106618168, 90920344, 90920344, 119346317, 119346317, 91662885, 58229542, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 45098467, 94438990, 173368745, 146272831, 173368310],[3702229, 3702229, 3702229, 3702229, 3702229, 3702229, 4376975, 4376975, 3287829, 3287829, 4339462, 6937482, 6927955, 6927955, 3592644, 6927955, 6927955, 6927955, 3592644, 7422451, 9018933, 4199213, 2195685, 2637263, 2195690]⟩,
⟨51492,90921709799,16247393349,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 42508690, 93382377, 173368745, 145960386, 173368310],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3287829, 3287829, 4339462, 6927955, 6927955, 6927955, 3592644, 6927955, 6927955, 6927955, 3592644, 7422451, 9578924, 4252593, 2195685, 2644126, 2195690]⟩,
⟨54930,88195679162,18109549059,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 131843652, 131843652, 101261354, 64408836, 64408836, 64408836, 121263597, 64408836, 64408836, 64408836, 121263597, 60259798, 44304252, 94114955, 175437748, 146177012, 174050025],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 2954203, 2954203, 3908609, 6256412, 6256412, 6256412, 3234134, 6256412, 6256412, 6256412, 3234134, 6701408, 9182917, 4215583, 2170690, 2639367, 2187455]⟩,
⟨51440,93791506805,16348674103,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 120026081, 120026081, 92184973, 58635662, 58635662, 58635662, 110394350, 58635662, 58635662, 58635662, 110394350, 54858516, 41911053, 93138545, 173481284, 145888284, 173480849],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3268792, 3268792, 4313086, 6888699, 6888699, 6888699, 3570900, 6888699, 6888699, 6888699, 3570900, 7378092, 9718129, 4264911, 2194326, 2645709, 2194331]⟩,
⟨59598,115396791749,17185817935,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 125644562, 125644562, 96500197, 61380428, 61380428, 61380428, 115561965, 61380428, 61380428, 61380428, 115561965, 57426472, 44984417, 94392458, 174411455, 146259071, 174106165],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 3111443, 3111443, 4109925, 6572180, 6572180, 6572180, 3393812, 6572180, 6572180, 6572180, 3393812, 7040821, 9042481, 4201564, 2183088, 2637565, 2186776]⟩,
⟨49350,90633038838,17647746111,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 128744307, 128744307, 98880930, 62894730, 62894730, 62894730, 118412965, 62894730, 62894730, 62894730, 118412965, 58843227, 50444074, 96619963, 174924635, 146917754, 174556792],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 3909425, 3909425, 3024632, 3024632, 4009261, 6411891, 6411891, 6411891, 3313968, 6411891, 6411891, 6411891, 3313968, 6864763, 8040473, 4104861, 2176889, 2623097, 2181332]⟩,
⟨29424,110098771251,28282518619,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 200115848, 200115848, 153697216, 97761483, 97761483, 97761483, 170456466, 97761483, 97761483, 97761483, 180975124, 91463962, 57725615, 99590785, 186740590, 147796238, 175157794],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2657325, 2657325, 1872557, 1872557, 2510026, 4056594, 4056594, 4056594, 2230868, 4056594, 4056594, 4056594, 2103793, 4349511, 7002327, 3979246, 2034142, 2608318, 2174072]⟩,
⟨50208,88195687767,16363909758,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 120128270, 120128270, 92263457, 58685584, 58685584, 58685584, 110488338, 58685584, 58685584, 58685584, 110488338, 54905222, 45733426, 94698049, 173498202, 146349435, 173497767],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 4967129, 4967129, 3265930, 3265930, 4309121, 6882942, 6882942, 6882942, 3567632, 6882942, 6882942, 6882942, 3567632, 7371424, 8887831, 4186125, 2194121, 2635580, 2194126]⟩,
⟨47855,88830973317,16629819050,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 121912778, 121912778, 93634033, 59557360, 59557360, 59557360, 112129645, 59557360, 59557360, 59557360, 112129645, 55720841, 44971914, 94387357, 173793637, 146257563, 173793202],[3724481, 3724481, 3724481, 3724481, 3724481, 3724481, 4404539, 4404539, 3215954, 3215954, 4239879, 6782411, 6782411, 6782411, 3510550, 6782411, 6782411, 6782411, 3510550, 7260300, 9045063, 4201821, 2190552, 2637598, 2190557]⟩,
⟨47901,88691977936,16247388964,0,0,0,0,[106618168, 106618168, 106618168, 106618168, 106618168, 106618168, 80404006, 89208722, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 45098467, 94438990, 173368745, 146272831, 173368310],[3702229, 3702229, 3702229, 3702229, 3702229, 3702229, 4967129, 4463446, 3287829, 3287829, 4339462, 6927955, 6927955, 6927955, 3592644, 6927955, 6927955, 6927955, 3592644, 7422451, 9018933, 4199213, 2195685, 2637263, 2195690]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 96072645159028064 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 96072645159028064 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 96072645159028064 ≤ 98351666865761822 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277268923],
![0,0,0,0],
![676880841485,116009329197,2774085249,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1156315841],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7803889460,193776408,262063062],
![0,0,0,0],
![389366746376,506671393024,70827083333,1329896219],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,908713175825,68406695591,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817496274676,94688814557,19629744074,577960635]
  | some i => match i.val with
    | 1 => ![448961411439,135471589100,16066237917,402054099]
    | 3 => ![414257554518,125132924209,18405624090,437450729]
    | 4 => ![414257554518,135471589100,16066237917,437450729]
    | 5 => ![763108762300,94993019581,16066237917,620698179]
    | 7 => ![850192751571,97253108493,16111600022,554621325]
    | 9 => ![749842133345,94993019581,16066237917,632562499]
    | 10 => ![822623077740,94460224694,16703200884,573931944]
    | 12 => ![725617692875,95177500806,16066237917,655306358]
    | 13 => ![850192850270,94460224694,21618756603,554621325]
    | 15 => ![1501805067656,94460501123,16244754840,539269773]
    | 16 => ![1885833396820,132614200456,32773863416,273956488]
    | 17 => ![1239739797811,94460501123,16244754840,539269773]
    | 18 => ![1124809943275,94767925253,18897654915,458761855]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135448929409,16062564648,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 126420753, 126420753, 97096344, 54538404, 54538404, 54538404, 116275869, 54538404, 54538404, 54538404, 117471790, 54538404, 39196622, 96323350, 99826450, 147760845, 175818840],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3089705, 3089705, 4084718, 7423796, 7423796, 7423796, 3373819, 7423796, 7423796, 7423796, 3340326, 7423796, 10403645, 4117403, 3969281, 2608908, 2166086]⟩,
⟨67524,125111934288,18401572993,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 142118315, 142118315, 109152719, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 95974038, 102425268, 147657552, 175818840],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 2728517, 2728517, 3614082, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4132173, 3859395, 2610628, 2166086]⟩,
⟨67524,135448929409,16062564648,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 126420753, 126420753, 97096344, 52960399, 52960399, 52960399, 116275869, 52960399, 52960399, 52960399, 117471790, 52960399, 38340451, 95974038, 99826450, 147657552, 175818840],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3089705, 3089705, 4084718, 7649094, 7649094, 7649094, 3373819, 7649094, 7649094, 7649094, 3340326, 7649094, 10642971, 4132173, 3969281, 2610628, 2166086]⟩,
⟨52162,94976897478,16062621115,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 45131632, 98744796, 99826450, 148476877, 175818840],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3089705, 3089705, 4084718, 6528455, 6528455, 6528455, 3373819, 6528455, 6528455, 6528455, 3340326, 6918699, 9012085, 4015017, 3969281, 2596981, 2166086]⟩,
⟨53724,97236621369,16107971716,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 126725139, 126725139, 97330125, 61908300, 61908300, 61908300, 116555829, 61908300, 61908300, 61908300, 117751750, 58514634, 47280062, 99621342, 99876842, 148736075, 175869233],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 3081180, 3081180, 4074833, 6513185, 6513185, 6513185, 3365978, 6513185, 6513185, 6513185, 3332486, 6902656, 8593320, 3977954, 3967150, 2592663, 2165477]⟩,
⟨51492,94976897478,16062624085,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 44804335, 98611261, 99826450, 148437390, 175818840],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3089705, 3089705, 4084718, 6528455, 6528455, 6528455, 3373819, 6528455, 6528455, 6528455, 3340326, 6918699, 9079663, 4020663, 3969281, 2597638, 2166086]⟩,
⟨54930,94444188641,16699479744,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 130694852, 130694852, 100379029, 63847603, 63847603, 63847603, 120206985, 63847603, 63847603, 63847603, 121402906, 60329012, 46599897, 99343839, 100534050, 148654016, 176500555],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 2979436, 2979436, 3945916, 6314044, 6314044, 6314044, 3263725, 6314044, 6314044, 6314044, 3230233, 6693426, 8722177, 3989687, 3939362, 2594030, 2157850]⟩,
⟨51440,95161348908,16062616737,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 44206698, 98367429, 99826450, 148365288, 175818840],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3089705, 3089705, 4084718, 6528455, 6528455, 6528455, 3373819, 6528455, 6528455, 6528455, 3340326, 6918699, 9203059, 4030973, 3969281, 2598839, 2166086]⟩,
⟨59598,94444188641,21614202993,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 163678814, 163678814, 125712072, 69436963, 69436963, 69436963, 150544086, 69436963, 69436963, 69436963, 151740007, 69436963, 47280062, 99621342, 105994729, 148736075, 176556695],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4967129, 4967129, 2343763, 2343763, 3109552, 5786212, 5786212, 5786212, 2562547, 5786212, 5786212, 5786212, 2542627, 5786212, 8593320, 3977954, 3723911, 2592663, 2157172]⟩,
⟨49350,94444465026,16241121137,0,0,0,0,[109004182, 109004182, 109004182, 109004182, 109004182, 109004182, 80404006, 80404006, 127618624, 127618624, 98016359, 62344790, 62344790, 62344790, 117377615, 62344790, 62344790, 62344790, 118573535, 58923006, 63355842, 100024764, 100024764, 150675544, 176017154],[3619248, 3619248, 3619248, 3619248, 3619248, 3619248, 4967129, 4967129, 3056158, 3056158, 4045817, 6468363, 6468363, 6468363, 3342964, 6468363, 6468363, 6468363, 3309471, 6855563, 6364541, 3960896, 3960896, 2560358, 2163690]⟩,
⟨29424,132592002254,32767645936,0,0,0,0,[202924353, 219916467, 202924353, 219916467, 202924353, 202924353, 192042816, 192042816, 202924353, 202924353, 183201567, 116528168, 116528168, 116528168, 202924353, 116528168, 116528168, 116528168, 202924353, 109616045, 72830115, 110045599, 118386909, 151818572, 178665537],[1838628, 1698665, 1838628, 1698665, 1838628, 1838628, 1970086, 1970086, 1838628, 1838628, 2076896, 3366753, 3366753, 3366753, 1838628, 3366753, 3366753, 3366753, 1838628, 3597968, 5511322, 3583029, 3314698, 2541318, 2131695]⟩,
⟨50208,94444465026,16241113815,0,0,0,0,[109004182, 109004182, 109004182, 109004182, 109004182, 109004182, 80404006, 80404006, 127618624, 127618624, 98016359, 62344790, 62344790, 62344790, 117377615, 62344790, 62344790, 62344790, 118573535, 58923006, 56890489, 100024764, 100024764, 149895529, 176017154],[3619248, 3619248, 3619248, 3619248, 3619248, 3619248, 4967129, 4967129, 3056158, 3056158, 4045817, 6468363, 6468363, 6468363, 3342964, 6468363, 6468363, 6468363, 3309471, 6855563, 7109791, 3960896, 3960896, 2573350, 2163690]⟩,
⟨47855,94751839505,18893594968,0,0,0,0,[126805456, 126805456, 126805456, 126805456, 126805456, 126805456, 87626273, 87626273, 145419898, 145419898, 111688471, 71041150, 71041150, 71041150, 133750391, 71041150, 71041150, 71041150, 134946312, 67059171, 54055080, 102385505, 102971864, 149553450, 177115889],[3078931, 3078931, 3078931, 3078931, 3078931, 3078931, 4543391, 4543391, 2655998, 2655998, 3525893, 5653766, 5653766, 5653766, 2912321, 5653766, 5653766, 5653766, 2886052, 6002091, 7492802, 3861077, 3836284, 2579048, 2150416]⟩,
⟨54277,94672741585,19625516850,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 86950954, 86950954, 150332303, 150332303, 115461400, 67950230, 67950230, 67950230, 138268591, 67950230, 67950230, 67950230, 139464511, 67950230, 46473412, 99292234, 103785140, 148638756, 176490116],[3878923, 3878923, 3878923, 3878923, 3878923, 3878923, 4577657, 4577657, 2566075, 2566075, 3396629, 5921192, 5921192, 5921192, 2813077, 5921192, 5921192, 5921192, 2786809, 5921192, 8746139, 3991869, 3801896, 2594284, 2157976]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 99428678796447604 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 99428678796447604 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 99428678796447604 ≤ 101753723240914649 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![932676829249,101998131252,5958735414,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823199639],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129891,0,237517303],
![0,0,0,0],
![0,489954460066,73435077073,1449903067],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,911915902731,62054289163,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136709987409,104854649054,17636631793,530235103]
  | some i => match i.val with
    | 1 => ![448961398827,132141405468,16819776600,402054099]
    | 3 => ![414257560091,122050107977,19103189834,437450760]
    | 4 => ![414257560091,132141405468,16819776600,437450760]
    | 5 => ![1065815812505,96834231086,16819776600,566135063]
    | 7 => ![1158822202698,96841355076,16825629924,519071820]
    | 9 => ![1046388546821,94976734510,17793027657,578059888]
    | 10 => ![1158419075559,96834231086,16819776600,519275259]
    | 12 => ![1003619499435,96183991249,17359052287,604312031]
    | 13 => ![1179812605040,97218071984,21035877305,512458248]
    | 15 => ![1660853908730,96834231086,16819776600,519275259]
    | 16 => ![2302918943821,128671203531,32514522247,273956488]
    | 17 => ![1380412521870,96834231086,16819776600,519275259]
    | 18 => ![1346472183515,97734509088,17442994781,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981629,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 152846456, 152846456, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 106883322, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2524197, 2524197, 3342551, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 3855119, 3693008, 2608908, 2166086]⟩,
⟨67524,122029615954,19099026075,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 168168430, 168168430, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 109419960, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2268980, 2268980, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3604788, 2610628, 2166086]⟩,
⟨67524,132119283626,16815981629,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 152846456, 152846456, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106883322, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2524197, 2524197, 3342551, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3693008, 2610628, 2166086]⟩,
⟨52162,96817811613,16816038096,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 105953667, 106883322, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 3725339, 3693008, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886297,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 152885732, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69867060, 54354662, 106889824, 106889824, 149051129, 175825342],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2523543, 2523543, 3341706, 5363359, 5363359, 5363359, 2761492, 5363359, 5363359, 5363359, 2761492, 5747252, 7450030, 3692782, 3692782, 2587415, 2166007]⟩,
⟨51492,94960615038,17789134936,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 105758120, 107964504, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2415417, 2415417, 3202080, 5143180, 5143180, 5143180, 2684913, 5143180, 5143180, 5143180, 2684913, 5510210, 7861319, 3732140, 3655406, 2592990, 2157334]⟩,
⟨54930,96817811613,16816036632,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 106883322, 106883322, 149049929, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7451450, 3693008, 3693008, 2587435, 2166086]⟩,
⟨51440,96167676796,17355222308,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 105327629, 107482402, 148589181, 176417920],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2463922, 2463922, 3264717, 5241610, 5241610, 5241610, 2749662, 5241610, 5241610, 5241610, 2749662, 5616186, 8027610, 3747112, 3672173, 2595110, 2158848]⟩,
⟨59598,97201590519,21031417834,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 170456466, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 107101103, 111566977, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2101838, 2230868, 2794362, 4765000, 4765000, 4765000, 2516650, 4765000, 4765000, 4765000, 2516650, 4825215, 7376094, 3685434, 3530118, 2586375, 2154052]⟩,
⟨49350,96817811613,16816050027,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66740172, 106883322, 106883322, 150545384, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6031053, 3693008, 3693008, 2562526, 2166086]⟩,
⟨29424,128649642152,32508346653,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166424662, 166424662, 202924353, 202924353, 198277555, 126117487, 126117487, 126117487, 202924353, 126117487, 126117487, 126117487, 202924353, 117993354, 82580408, 118405747, 124318575, 152456436, 179101922],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2298025, 2298025, 1838628, 1838628, 1894765, 3098198, 3098198, 3098198, 1838628, 3098198, 3098198, 3098198, 1838628, 3325720, 4837657, 3314170, 3148578, 2530693, 2126423]⟩,
⟨50208,96817811613,16816042704,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59821462, 106883322, 106883322, 149710674, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3841772, 3841772, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6751956, 3693008, 3693008, 2576429, 2166086]⟩,
⟨47855,97717944214,17439169772,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 157028323, 157028323, 120604206, 76712143, 76712143, 76712143, 144427259, 76712143, 76712143, 76712143, 144427259, 71770564, 58984132, 107575653, 107575653, 149609653, 176511171],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3940683, 3940683, 2454540, 2454540, 3252601, 5222571, 5222571, 5222571, 2677801, 5222571, 5222571, 5222571, 2677801, 5595687, 6848514, 3668930, 3668930, 2578112, 2157722]⟩,
⟨54277,104836934225,17632726471,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158327651, 158327651, 121602143, 77346897, 77346897, 77346897, 145622320, 77346897, 77346897, 77346897, 145622320, 72364428, 53809135, 106667253, 107790764, 148985314, 176726282],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2432897, 2432897, 3224653, 5178652, 5178652, 5178652, 2651551, 5178652, 5178652, 5178652, 2651551, 5548402, 7527917, 3700522, 3661448, 2588512, 2155123]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 103975322952388945 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 103975322952388945 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 103975322952388945 ≤ 106300367396855990 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![932676829249,102869777173,6663911881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798679542],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517303],
![0,0,0,0],
![0,489082814146,72729900607,1474423164],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,912787548651,62759465630,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1109851842064,95962585166,16114600116,543795073]
  | some i => match i.val with
    | 1 => ![448961398827,135257856440,16114600116,402054099]
    | 3 => ![414257560091,124935067697,18450394220,437450760]
    | 4 => ![414257560091,135257856440,16114600116,437450760]
    | 5 => ![1065815812505,95962585166,16114600116,566135063]
    | 7 => ![1158822202698,96841355076,16825629931,519071820]
    | 9 => ![1046388546821,94976734510,17793027670,578059888]
    | 10 => ![1158419075559,96834123262,16819776748,519275259]
    | 12 => ![1003619624609,96183991249,17359052287,604312031]
    | 13 => ![1179812605040,115696569472,17130402024,512458248]
    | 15 => ![1379186278609,95962585166,16114600122,543795073]
    | 16 => ![1974968289484,122508905080,28039941944,332400310]
    | 17 => ![1128724207187,95962585166,16114600116,543795073]
    | 18 => ![1091108827161,95626092035,16723152524,553257646]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135235231268,16110919037,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 146945235, 152846456, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 106099943, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2622493, 2524197, 3342551, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 3855119, 3720252, 2608908, 2166086]⟩,
⟨67524,124914109731,18446335893,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 168519912, 168519912, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 108694771, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2263125, 2263125, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3630009, 2610628, 2166086]⟩,
⟨67524,135235231268,16110919037,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 152846456, 152846456, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106099943, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2524197, 2524197, 3342551, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3720252, 2610628, 2166086]⟩,
⟨52162,95946306471,16110975504,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 105953667, 106099943, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 3725339, 3720252, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886304,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 106889824, 106889824, 149051129, 176608721],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2444725, 2444725, 3239927, 5202654, 5202654, 5202654, 2665897, 5202654, 5202654, 5202654, 2665897, 5574244, 7450030, 3692782, 3692782, 2587415, 2156543]⟩,
⟨51492,94960615038,17789134949,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 105758120, 107964504, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2336599, 2336599, 3100301, 5079863, 5079863, 5079863, 2684913, 5079863, 5079863, 5079863, 2684913, 5340565, 7861319, 3732140, 3655406, 2592990, 2157334]⟩,
⟨54930,96817703807,16816036780,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 106883322, 106883322, 149049929, 176602219],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2445379, 2445379, 3240772, 5203982, 5203982, 5203982, 2666691, 5203982, 5203982, 5203982, 2666691, 5575673, 7451450, 3693008, 3693008, 2587435, 2156622]⟩,
⟨51440,96167676796,17355222308,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 105327629, 107482402, 148589181, 176456200],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2385104, 2385104, 3162938, 5191358, 5191358, 5191358, 2749662, 5191358, 5191358, 5191358, 2749662, 5443983, 8027610, 3747112, 3672173, 2595110, 2158386]⟩,
⟨59598,115677103592,17126573317,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 107101103, 107228395, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2410661, 2410661, 3195939, 5133529, 5133529, 5133529, 2624582, 5133529, 5133529, 5133529, 2624582, 5499819, 7376094, 3685434, 3681007, 2586375, 2154052]⟩,
⟨49350,95946306471,16110987440,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 106099943, 106099943, 149707024, 175818840],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6755444, 3720252, 3720252, 2576490, 2166086]⟩,
⟨29424,122488338958,28034489028,0,0,0,0,[188151277, 188151277, 188151277, 188151277, 188151277, 170456466, 143821088, 143821088, 202924353, 202924353, 178851374, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 115104756, 119347775, 151480319, 178434126],[2017099, 2017099, 2017099, 2017099, 2017099, 2230868, 2691116, 2691116, 1838628, 1838628, 2129450, 3453809, 3453809, 3453809, 1838628, 3453809, 3453809, 3453809, 1838628, 3708669, 5379186, 3407081, 3287788, 2546953, 2134491]⟩,
⟨50208,95946306471,16110980112,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 106099943, 106099943, 148961545, 175818840],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7556045, 3720252, 3720252, 2588908, 2166086]⟩,
⟨47855,95609867686,16719443775,0,0,0,0,[106304716, 106304716, 106304716, 106304716, 106304716, 106304716, 82902190, 82902190, 156929915, 156929915, 120528624, 76664068, 76664068, 76664068, 144336747, 76664068, 76664068, 76664068, 144336747, 71725585, 52684120, 106208254, 106775982, 148849586, 176494879],[3713131, 3713131, 3713131, 3713131, 3713131, 3713131, 4818515, 4818515, 2456179, 2456179, 3254718, 5225897, 5225897, 5225897, 2679789, 5225897, 5225897, 5225897, 2679789, 5599269, 7688539, 3716485, 3696741, 2590773, 2157919]⟩,
⟨47901,95946306471,16110974089,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 84194029, 84194029, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53146525, 106099943, 106099943, 148905373, 175818840],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4741664, 4741664, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7622520, 3720252, 3720252, 2589843, 2166086]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 102725716677806573 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 102725716677806573 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 102725716677806573 ≤ 105004738384540331 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78801264503,0,0,539794018],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250448560580,36113946001,0,304857284],
![0,0,0,0],
![991486786094,100777742783,5045361888,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,768310999],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8791193808,0,237517303],
![0,0,0,0],
![0,487726514962,72315321565,1488838730],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,911610558554,63892962492,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817496158864,87396600887,21059532304,577960655]
  | some i => match i.val with
    | 1 => ![448961398827,131282029552,17014232295,402054099]
    | 3 => ![414257560091,121254566855,19283201299,437450744]
    | 4 => ![414257560091,129296828261,17463434629,437450744]
    | 5 => ![763108815877,89496326542,17014232313,628382674]
    | 7 => ![837035664421,89824232691,17733150100,563125139]
    | 9 => ![749842186923,89430933490,17014232313,639764522]
    | 10 => ![822623063480,87368607304,18303630275,573931944]
    | 12 => ![725617746452,90637879683,17014232313,664321478]
    | 13 => ![850192759749,87217851373,23149551453,558980635]
    | 15 => ![1546072082626,87025852338,17733150100,563125139]
    | 16 => ![2067996861627,124541641641,32998427904,332400310]
    | 17 => ![1268016249591,87025852338,17733150100,563125139]
    | 18 => ![1185176904711,89612809399,19482602807,507300935]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131260046506,17010405919,140361184,2767113,103142248,3829079,[65825995, 65825995, 65825995, 65825995, 65825995, 65825995, 53637224, 53637224, 148022447, 148022447, 113687309, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 104840744, 147760845, 175818840],[6114050, 6114050, 6114050, 6114050, 6114050, 6114050, 7552461, 7552461, 2604550, 2604550, 3456377, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 3855119, 3764045, 2608908, 2166086]⟩,
⟨67524,121234203318,19279008468,129511539,3005428,95169554,4166189,[61497506, 61497506, 61497506, 61497506, 61497506, 61497506, 51245306, 51245306, 163247499, 163247499, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 107361336, 147657552, 175818840],[6558679, 6558679, 6558679, 6558679, 6558679, 6558679, 7914198, 7914198, 2350947, 2350947, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3676383, 2610628, 2166086]⟩,
⟨67524,129275165840,17459535702,129511539,3005428,95169554,4166189,[61497506, 61497506, 61497506, 61497506, 61497506, 61497506, 51245306, 51245306, 151036648, 151036648, 116002340, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 105339762, 147657552, 175818840],[6558679, 6558679, 6558679, 6558679, 6558679, 6558679, 7914198, 7914198, 2554343, 2554343, 3381479, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3746690, 2610628, 2166086]⟩,
⟨52162,89481092196,17010462403,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69858154, 69858154, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 136144062, 72312544, 72312544, 72312544, 136144062, 67654374, 49465985, 104840744, 104840744, 148461333, 175818840],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5747973, 5747973, 2604550, 2604550, 3456377, 5552533, 5552533, 5552533, 2859743, 5552533, 5552533, 5552533, 2859743, 5948053, 8205017, 3764045, 3764045, 2597240, 2166086]⟩,
⟨53724,89808945386,17729259901,0,0,0,0,[104400536, 104400536, 104400536, 104400536, 104400536, 104400536, 74953474, 74953474, 146945235, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 51289820, 105639388, 105639388, 148681370, 176519269],[3779355, 3779355, 3779355, 3779355, 3779355, 3779355, 5344254, 5344254, 2622493, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7907183, 3736270, 3736270, 2593575, 2157624]⟩,
⟨51492,89415709705,17010465373,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68943771, 68943771, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 136144062, 72312544, 72312544, 72312544, 136144062, 67654374, 49138688, 104761741, 104840744, 148421846, 175818840],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5830989, 5830989, 2604550, 2604550, 3456377, 5552533, 5552533, 5552533, 2859743, 5552533, 5552533, 5552533, 2859743, 5948053, 8261692, 3766793, 3764045, 2597897, 2166086]⟩,
⟨54930,87353716600,18299650653,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73960105, 73960105, 156674460, 156674460, 120332412, 76539265, 76539265, 76539265, 142297079, 76539265, 76539265, 76539265, 142297079, 71608822, 50934250, 105494318, 106273133, 148638472, 176489921],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5421348, 5421348, 2460434, 2460434, 3260213, 5234532, 5234532, 5234532, 2724591, 5234532, 5234532, 5234532, 2724591, 5608566, 7963221, 3741315, 3714229, 2594289, 2157979]⟩,
⟨51440,90622460967,17010458025,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67274126, 67274126, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 135611101, 72312544, 72312544, 72312544, 135611101, 67654374, 48541050, 104517908, 104840744, 148349744, 175818840],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5982575, 5982575, 2604550, 2604550, 3456377, 5552533, 5552533, 5552533, 2871450, 5552533, 5552533, 5552533, 2871450, 5948053, 8365178, 3775273, 3764045, 2599098, 2166086]⟩,
⟨59598,87202985018,23144750609,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75860310, 75860310, 189191168, 189191168, 144197285, 78825965, 78825965, 78825965, 144197285, 78825965, 78825965, 78825965, 144197285, 78825965, 51614415, 105771821, 111656455, 148720531, 176546060],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5281509, 5281509, 2004537, 2004537, 2682853, 5076315, 5076315, 5076315, 2682853, 5076315, 5076315, 5076315, 2682853, 5076315, 7856027, 3731664, 3527007, 2592922, 2157300]⟩,
⟨49350,87011016991,17729276010,0,0,0,0,[105310221, 105310221, 105310221, 105310221, 105310221, 105310221, 109442752, 109442752, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68782293, 105639388, 105639388, 150791757, 176617484],[3747717, 3747717, 3747717, 3747717, 3747717, 3747717, 3603995, 3603995, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 5845650, 3736270, 3736270, 2558422, 2156438]⟩,
⟨29424,124520747217,32992174155,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 159795916, 159795916, 202924353, 202924353, 196064228, 124709666, 124709666, 124709666, 202924353, 124709666, 124709666, 124709666, 170456466, 116676221, 81658582, 118029648, 122597547, 152345222, 179025836],[2230868, 1838628, 2230868, 2230868, 1838628, 2230868, 2408440, 2408440, 1838628, 1838628, 1921504, 3137625, 3137625, 3137625, 1838628, 3137625, 3137625, 3137625, 2230868, 3362607, 4892496, 3324703, 3196776, 2532546, 2127343]⟩,
⟨50208,87011016991,17729268688,0,0,0,0,[105310221, 105310221, 105310221, 105310221, 105310221, 105310221, 104658267, 104658267, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61922444, 105639388, 105639388, 149964147, 176617484],[3747717, 3747717, 3747717, 3747717, 3747717, 3747717, 3770391, 3770391, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6511733, 3736270, 3736270, 2572207, 2156438]⟩,
⟨47855,89597556240,19478448386,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 98948665, 98948665, 164585506, 164585506, 126408422, 80404006, 80404006, 80404006, 151377987, 80404006, 80404006, 80404006, 151377987, 75224606, 59878731, 107582851, 107582851, 149717583, 177228178],[3404697, 3404697, 3404697, 3404697, 3404697, 3404697, 4006396, 4006396, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 6745352, 3668679, 3668679, 2576314, 2149060]⟩,
⟨54277,87381705662,21055074158,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 73606740, 73606740, 175166891, 175166891, 134535362, 77594042, 77594042, 77594042, 141943714, 77594042, 77594042, 77594042, 141943714, 77594042, 50807765, 105442713, 109334658, 148623212, 176479481],[3878923, 3878923, 3878923, 3878923, 3878923, 3878923, 5449484, 5449484, 2173962, 2173962, 2895079, 5161552, 5161552, 5161552, 2732353, 5161552, 5161552, 5161552, 2732353, 5161552, 7983155, 3743110, 3607755, 2594543, 2158105]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 101575287026768749 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 101575287026768749 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 101575287026768749 ≤ 103900331471235794 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13467366922,0,228564036],
![0,0,0,0],
![61465391241,58536249000,802414156,125015955],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1140247814],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606375543,0,284208041],
![0,0,0,0],
![496008995722,1451440579463,137027882054,1492134408],
![7393173695797,0,0,0],
![39922770140767,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955214,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,125901647389,18231680840,402054099]
    | 3 => ![414257559585,117463762325,20140968470,437450642]
    | 4 => ![414257559585,125901647389,18231680840,437450642]
    | 5 => ![1379896529750,105722640912,18231680932,532874369]
    | 7 => ![1510636588171,105741497675,18246188929,477003326]
    | 9 => ![1353830289897,103710500866,20651633119,544803462]
    | 10 => ![1509435478983,105722640912,18231680932,477463315]
    | 12 => ![1289366741649,104326879743,20342252689,574305735]
    | 13 => ![1519722013252,105885553567,19203984805,473930438]
    | 15 => ![2544200955803,105721789784,18231989943,477427839]
    | 16 => ![2967652305588,141146496290,47110963110,332400310]
    | 17 => ![2176284244763,105721789784,18231989943,477427839]
    | 18 => ![2116867826596,108253108441,19907170117,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657836,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89471470, 173368745, 145283841, 173368310],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4450172, 2195685, 2658986, 2195690]⟩,
⟨67524,117444011031,20136637102,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 53389890, 66513043, 56909178, 56909178, 53389890, 66513043, 54424538, 36044806, 89122158, 175489768, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7587774, 6051674, 7107386, 7107386, 7587774, 6051674, 7440053, 11332644, 4467819, 2170061, 2661255, 2195690]⟩,
⟨67524,125880533314,18227657836,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 173368745, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨52162,105704785896,18227714395,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93916747, 173368745, 146598328, 173368310],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4225597, 2195685, 2630113, 2195690]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 95232712, 173384862, 146987465, 173384427],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 4039333, 6458343, 6458343, 6458343, 3641821, 6458343, 6458343, 6458343, 3641821, 6913568, 7949408, 4163518, 2195490, 2621790, 2195496]⟩,
⟨51492,103692970825,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93654377, 176057064, 146520744, 174285184],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5710585, 5710585, 5710585, 4065643, 5710585, 5710585, 5710585, 4065643, 6116660, 8617323, 4238852, 2163208, 2631817, 2184614]⟩,
⟨54930,105704785896,18227712931,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 95220622, 173368745, 146983890, 173368310],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 4042494, 6463227, 6463227, 6463227, 3644700, 6463227, 6463227, 6463227, 3644700, 6918699, 7954079, 4164029, 2195685, 2621849, 2195690]⟩,
⟨51440,104309250153,20337940901,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 93005518, 175713374, 146328874, 174153919],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5797432, 5797432, 5797432, 4266637, 5797432, 5797432, 5797432, 4266637, 6211273, 8923020, 4271632, 2167360, 2636032, 2186200]⟩,
⟨59598,105867672239,19199821199,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95324162, 174448875, 147014507, 174448440],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3830618, 6136195, 6136195, 6136195, 3620042, 6136195, 6136195, 6136195, 3620042, 6574828, 7914083, 4159651, 2182636, 2621339, 2182641]⟩,
⟨49350,105703934905,18228035287,0,0,0,0,[122332294, 122332294, 122332294, 122332294, 122332294, 122332294, 112521418, 112521418, 127723032, 127723032, 98096544, 62395826, 62395826, 62395826, 117473639, 62395826, 62395826, 62395826, 117473639, 58376461, 76520723, 105636071, 173369088, 150063782, 173368653],[3204205, 3204205, 3204205, 3204205, 3204205, 3204205, 3496925, 3496925, 3053234, 3053234, 4042427, 6463123, 6463123, 6463123, 3340274, 6463123, 6463123, 6463123, 3340274, 6918589, 5235815, 3736385, 2195681, 2570548, 2195686]⟩,
⟨29424,141122920059,47102430082,0,0,0,0,[170456466, 222633370, 202924353, 202924353, 222633370, 202924353, 202924353, 170456466, 245503829, 170456466, 170456466, 157062778, 157062778, 157062778, 170456466, 157062778, 157062778, 157062778, 202924353, 146945235, 86967597, 109898329, 205450667, 151324149, 177571359],[2230868, 1676286, 1838628, 1838628, 1676286, 1838628, 1838628, 2230868, 1487903, 2230868, 2230868, 2453966, 2453966, 2453966, 2230868, 2453966, 2453966, 2453966, 1838628, 2622493, 4576667, 3588151, 1817819, 2549554, 2144914]⟩,
⟨50208,105703934905,18228027965,0,0,0,0,[122332294, 122332294, 122332294, 122332294, 122332294, 122332294, 112521418, 112521418, 127723032, 127723032, 98096544, 62395826, 62395826, 62395826, 117473639, 62395826, 62395826, 62395826, 117473639, 58376461, 67443935, 101932800, 173369088, 148968709, 173368653],[3204205, 3204205, 3204205, 3204205, 3204205, 3204205, 3496925, 3496925, 3053234, 3053234, 4042427, 6463123, 6463123, 6463123, 3340274, 6463123, 6463123, 6463123, 3340274, 6918589, 5967158, 3880218, 2195681, 2588788, 2195686]⟩,
⟨47855,108234844736,19902947126,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 101334744, 175230042, 148791861, 175229606],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2797810, 2797810, 3698346, 5926918, 5926918, 5926918, 3050735, 5926918, 5926918, 5926918, 3050735, 6348294, 6100242, 3905506, 2173199, 2591734, 2173204]⟩,
⟨60285,106579376829,21592378727,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 95776057, 177107220, 147148134, 174714403],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 2955366, 2955366, 3512426, 5463845, 5463845, 5463845, 3512426, 5463845, 5463845, 5463845, 3512426, 5853443, 7739524, 4140544, 2150521, 2619114, 2179428]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 106324422899684291 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 106324422899684291 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 106324422899684291 ≤ 108716710682746081 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13467366922,0,228564036],
![0,0,0,0],
![61465391241,59512029627,1545917216,125015955],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119479485],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573314,0,284211943],
![0,0,0,0],
![496008995722,1451440579463,137027882054,1512952694],
![7393173695797,0,0,0],
![39922770140767,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526168823,105042132848,17713404037,493845717]
  | some i => match i.val with
    | 1 => ![448961411439,129187478584,17488177780,402054099]
    | 3 => ![414257559585,119315599990,19721941934,437450642]
    | 4 => ![414257559585,129187478584,17488177780,437450642]
    | 5 => ![1379896529750,104746662514,17488177872,532820510]
    | 7 => ![1510636588171,105741497675,18246188495,477003111]
    | 9 => ![1353830289897,103710500866,20651633350,544749604]
    | 10 => ![1509435478983,105722456682,18231681134,477409456]
    | 12 => ![1289366741649,104326879743,20342252538,574251876]
    | 13 => ![1519722013252,105885553567,19203984875,473930438]
    | 15 => ![1955690201978,104746662514,17488177872,498227894]
    | 16 => ![2503756333686,132484521144,38942766799,332400310]
    | 17 => ![1565946406379,104746662514,17488177872,498227894]
    | 18 => ![1571521046185,105652081741,18178072226,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129165833823,17484274858,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89471470, 173368745, 145283841, 173368310],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4450172, 2195685, 2658986, 2195690]⟩,
⟨67524,119295549611,19717678243,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 175850228, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4467819, 2165707, 2661255, 2195690]⟩,
⟨67524,129165833823,17484274858,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 170456466, 145180548, 173368310],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4467819, 2230868, 2661255, 2195690]⟩,
⟨52162,104728965126,17484331416,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93916747, 173368745, 146598328, 173368310],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4225597, 2195685, 2630113, 2195690]⟩,
⟨53724,105723639613,18242215437,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 95232712, 174210817, 146987465, 174210382],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 3877315, 6208069, 6208069, 6208069, 3641821, 6208069, 6208069, 6208069, 3641821, 6650616, 7949408, 4163518, 2185512, 2621790, 2185517]⟩,
⟨51492,103692970825,20647278943,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 93654377, 176883020, 146520744, 174285184],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5516522, 5516522, 5516522, 4065643, 5516522, 5516522, 5516522, 4065643, 5909638, 8617323, 4238852, 2153230, 2631817, 2184614]⟩,
⟨54930,105704601696,18227713133,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 95220622, 174194701, 146983890, 174194266],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 3880476, 6212952, 6212952, 6212952, 3644700, 6212952, 6212952, 6212952, 3644700, 6655747, 7954079, 4164029, 2185707, 2621849, 2185712]⟩,
⟨51440,104309250153,20337940750,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 93005518, 170456466, 146328874, 174153919],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5597274, 5597274, 5597274, 4266637, 5597274, 5597274, 5597274, 4266637, 5995782, 8923020, 4271632, 2230868, 2636032, 2186200]⟩,
⟨59598,105867672239,19199821269,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 95324162, 146945235, 147014507, 174622984],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3691119, 5914919, 5914919, 5914919, 3620042, 5914919, 5914919, 5914919, 3620042, 6335597, 7914083, 4159651, 2622493, 2621339, 2180533]⟩,
⟨49350,104728965126,17484343347,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 99712408, 173368745, 148312129, 173368310],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656576, 3656576, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 6503593, 3974103, 2195685, 2599725, 2195690]⟩,
⟨29424,132462343887,38935552996,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 176804659, 132724203, 132724203, 132724203, 176804659, 132724203, 132724203, 132724203, 176804659, 124174482, 75522923, 105228976, 197202594, 149943402, 176626742],[1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 1838628, 2154176, 2934861, 2934861, 2934861, 2154176, 2934861, 2934861, 2934861, 2154176, 3152613, 5304853, 3750543, 1907752, 2572553, 2156326]⟩,
⟨50208,104728965126,17484336025,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 112167293, 62394813, 62394813, 62394813, 112167293, 58375513, 52386427, 95789434, 173368745, 147152090, 173368310],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656576, 3656576, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3509241, 6463227, 6463227, 6463227, 3509241, 6918699, 7734357, 4139978, 2195685, 2619048, 2195690]⟩,
⟨47855,105634238121,18174128497,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 95845547, 174135147, 147168682, 174134712],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3643213, 3643213, 2943075, 2943075, 3892158, 6230998, 6230998, 6230998, 3495878, 6230998, 6230998, 6230998, 3495878, 6674706, 7712682, 4137606, 2186426, 2618771, 2186432]⟩,
⟨54277,105024387739,17709486316,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 94788719, 173618948, 146856174, 173618513],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 3916342, 3916342, 3161963, 3161963, 3993415, 6387412, 6387412, 6387412, 3747555, 6387412, 6387412, 6387412, 3747555, 6839044, 8124036, 4182291, 2192662, 2624449, 2192668]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 103724048790039244 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 103724048790039244 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 103724048790039244 ≤ 106049093234506289 := by decide +kernel
end p_15_9_8_0_0_v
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

namespace p_16_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13736451463,0,200542547],
![0,0,0,0],
![1304716539011,118719683693,6621255223,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773625265],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9088503718,0,207723698],
![0,0,0,0],
![0,396769062323,70635327537,1671697978],
![5963871125021,0,0,0],
![39109023650308,0,0,0],
![0,990989833109,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106825852,24487652892,389813152]
  | some i => match i.val with
    | 1 => ![448961405522,131973726380,16857718335,402054219]
    | 3 => ![414257554518,131973735266,16857718335,437450629]
    | 4 => ![414257554518,131973735266,16857718335,437450629]
    | 5 => ![1842096383947,119755602997,18230113484,531850801]
    | 7 => ![2031974061519,116470077459,20109216371,430059770]
    | 9 => ![1827480767398,118271364005,24446881299,481503479]
    | 10 => ![2029361336120,116433621817,20083358794,430959043]
    | 12 => ![1706374003294,117964121546,23255763850,516939214]
    | 13 => ![2017217062132,116264054873,19963174507,442149995]
    | 15 => ![3337046873536,116015120044,19289591576,458559250]
    | 16 => ![3629128920581,139941189836,39023813229,332400310]
    | 17 => ![2193762630897,116015120044,19289591576,458559250]
    | 18 => ![2539173054125,119904685341,23077017002,382992558]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131951631619,16853917237,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 104551248, 104551248, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,131951640504,16853917237,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 129133695, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 3013727, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨67524,131951640504,16853917237,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,119735481554,18226147201,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 166755538, 166755538, 128075115, 81464121, 81464121, 81464121, 153373903, 81464121, 81464121, 81464121, 153373903, 76216432, 78291719, 106075838, 106075838, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2292514, 2292514, 3043373, 4904064, 4904064, 4904064, 2515411, 4904064, 4904064, 4904064, 2515411, 5256869, 5113279, 3721091, 3721091, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942420,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 170456466, 179364542, 137759350, 87623930, 87623930, 87623930, 164971073, 87623930, 87623930, 87623930, 164971073, 81979443, 82976148, 108163329, 108163329, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2230868, 2123251, 2824263, 4543509, 4543509, 4543509, 2322238, 4543509, 4543509, 4543509, 2322238, 4873408, 4814115, 3648491, 3648491, 2683532, 2216891]⟩,
⟨51492,118251482278,24441913931,0,0,0,0,[121355554, 121355554, 121355554, 121355554, 121355554, 121355554, 102918698, 102918698, 170456466, 170456466, 160114148, 95282606, 95282606, 95282606, 170456466, 95282606, 95282606, 95282606, 175340732, 95282606, 77931137, 112007094, 112007094, 143557696, 171197052],[3231559, 3231559, 3231559, 3231559, 3231559, 3231559, 3838532, 3838532, 2230868, 2230868, 2403139, 4161408, 4161408, 4161408, 2230868, 4161408, 4161408, 4161408, 2171862, 4161408, 5138228, 3514812, 3514812, 2696901, 2221921]⟩,
⟨54930,116414036899,20079091734,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179191034, 179191034, 137626088, 87539167, 87539167, 87539167, 164811489, 87539167, 87539167, 87539167, 164811489, 81900141, 82911687, 108134604, 108134604, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2125347, 2125347, 2827190, 4547792, 4547792, 4547792, 2324896, 4547792, 4547792, 4547792, 2324896, 4878126, 4817950, 3649490, 3649490, 2683703, 2216955]⟩,
⟨51440,117944289440,23250981508,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 110520167, 111359634, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2230868, 2230868, 2505390, 4341144, 4341144, 4341144, 2261485, 4341144, 4341144, 4341144, 2261485, 4341144, 5344955, 3566525, 3537329, 2704819, 2224900]⟩,
⟨59598,116244497340,19958888286,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178384584, 178384584, 137006701, 87145196, 87145196, 87145196, 164069754, 87145196, 87145196, 87145196, 164069754, 81531548, 82612079, 107777074, 107777074, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2135089, 2135089, 2840795, 4567695, 4567695, 4567695, 2337251, 4567695, 4567695, 4567695, 2337251, 4900053, 4835773, 3661925, 3661925, 2684497, 2217254]⟩,
⟨49350,115995602716,19285466109,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173864760, 133535290, 84937151, 84937151, 84937151, 159912632, 84937151, 84937151, 84937151, 159912632, 79465739, 115173298, 107252810, 107252810, 148050792, 172662067],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2230868, 2189693, 2917045, 4697457, 4697457, 4697457, 2406496, 4697457, 4697457, 4697457, 2406496, 5032048, 3404697, 3680158, 3680158, 2604078, 2204222]⟩,
⟨29424,139917808271,39016586336,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 208811822, 202924353, 170456466, 202924353, 170456466, 146945235, 235238525, 149627078, 149627078, 149627078, 202924353, 149627078, 149627078, 149627078, 202924353, 139988523, 122379191, 129175507, 129175507, 148920149, 174865691],[2230868, 2230868, 1838628, 1838628, 1790133, 1838628, 2230868, 1838628, 2230868, 2622493, 1572458, 2577822, 2577822, 2577822, 1838628, 2577822, 2577822, 2577822, 1838628, 2775299, 3202891, 3012809, 3012809, 2589597, 2177601]⟩,
⟨50208,115995602716,19285458787,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 173864760, 173864760, 133535290, 84937151, 84937151, 84937151, 159912632, 84937151, 84937151, 84937151, 159912632, 79465739, 86967597, 107252810, 107252810, 144647903, 171942900],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2189693, 2189693, 2917045, 4697457, 4697457, 4697457, 2406496, 4697457, 4697457, 4697457, 2406496, 5032048, 4576667, 3680158, 3680158, 2672955, 2212911]⟩,
⟨47855,119884539820,23072282057,0,0,0,0,[150071904, 150071904, 150071904, 150071904, 150071904, 150071904, 142423220, 142423220, 146945235, 170456466, 153054350, 97352553, 97352553, 97352553, 170456466, 97352553, 97352553, 97352553, 183287308, 91081376, 95489135, 111460251, 111460251, 145675988, 172646248],[2570412, 2570412, 2570412, 2570412, 2570412, 2570412, 2721820, 2721820, 2622493, 2230868, 2520734, 4073885, 4073885, 4073885, 2230868, 4073885, 4073885, 4073885, 2075860, 4368839, 4152676, 3533830, 3533830, 2650372, 2204413]⟩,
⟨67749,119086809191,24482570349,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 208744373, 160324271, 101976699, 101976699, 101976699, 191993263, 101976699, 101976699, 101976699, 170456466, 95407648, 87578684, 113027323, 113027323, 144721628, 171993338],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 1838628, 1790689, 2399639, 3878362, 3878362, 3878362, 1970685, 3878362, 3878362, 3878362, 2230868, 4156121, 4545795, 3479330, 3479330, 2671335, 2212301]⟩]  -- adjusted tangent
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 118358513763619915 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 118358513763619915 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 118358513763619915 ≤ 120834340874123644 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13696881090,0,200542547],
![0,0,0,0],
![1304716539011,118693865984,6630209029,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,766942789],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9082709962,0,207636851],
![0,0,0,0],
![0,343703630216,66186975657,1837595190],
![4227157149251,0,0,0],
![39369631213579,0,0,0],
![0,1064758508368,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106842021,24487652825,389813152]
  | some i => match i.val with
    | 1 => ![448961405522,132013296753,16848764530,402054219]
    | 3 => ![414257554518,132013305639,16848764530,437450629]
    | 4 => ![414257554518,132013305639,16848764530,437450629]
    | 5 => ![1842096383947,119795161817,18230113474,538000604]
    | 7 => ![2031974061519,116470077459,20109216482,430059976]
    | 9 => ![1866463351608,116380742692,23877136280,470701286]
    | 10 => ![2029361336120,116433592772,20083359010,431152787]
    | 12 => ![1706374003294,117714335122,23246810044,516939214]
    | 13 => ![2017217062132,116263918260,19963174543,446179376]
    | 15 => ![2507107321683,116054700772,19289591263,464709439]
    | 16 => ![3540219451495,138736457834,38196740142,332400310]
    | 17 => ![2048253018957,116054700772,19289591263,464709439]
    | 18 => ![2521202234832,120976818467,22915388662,373826997]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131991195601,16844964877,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 99609600, 99609600, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,131991204486,16844964877,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨67524,131991204486,16844964877,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,119775033985,18226147191,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 166815619, 166815619, 128121259, 81493472, 81493472, 81493472, 153429163, 81493472, 81493472, 81493472, 153429163, 76243893, 78291719, 101144137, 101144137, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2291513, 2291513, 3042081, 4902318, 4902318, 4902318, 2514491, 4902318, 4902318, 4902318, 2514491, 5254969, 5113279, 3913565, 3913565, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942531,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 179424623, 179424623, 137805494, 87653281, 87653281, 87653281, 165026333, 87653281, 87653281, 87653281, 165026333, 82006904, 82976148, 103231628, 103231628, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2122525, 2122525, 2823249, 4542027, 4542027, 4542027, 2321317, 4542027, 4542027, 4542027, 2321317, 4871774, 4814115, 3825300, 3825300, 2780036, 2284168]⟩,
⟨51492,116361166314,23872260930,0,0,0,0,[123944227, 123944227, 123944227, 123944227, 123944227, 123944227, 105082536, 105082536, 170456466, 170456466, 157224028, 96458466, 96458466, 96458466, 170456466, 96458466, 96458466, 96458466, 129133695, 93562718, 78892866, 103079900, 103079900, 139280218, 166919586],[3159062, 3159062, 3159062, 3159062, 3159062, 3159062, 3755636, 3755636, 2230868, 2230868, 2451280, 4111690, 4111690, 4111690, 2230868, 4111690, 4111690, 4111690, 3013727, 4243482, 5071686, 3831715, 3831715, 2790857, 2289782]⟩,
⟨54930,116414007858,20079091950,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179251115, 179251115, 137672233, 87568518, 87568518, 87568518, 164866748, 87568518, 87568518, 87568518, 146945235, 81927601, 82911687, 103202903, 103202903, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2124621, 2124621, 2826177, 4546309, 4546309, 4546309, 2323976, 4546309, 4546309, 4546309, 2622493, 4876492, 4817950, 3826514, 3826514, 2780207, 2284256]⟩,
⟨51440,117694543359,23242029149,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 104963364, 104963364, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 1868179, 2230868, 2622493, 4341144, 4341144, 4341144, 2261485, 4341144, 4341144, 4341144, 2261485, 4341144, 5344955, 3759780, 3759780, 2801323, 2295211]⟩,
⟨59598,116244360750,19958888322,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178444665, 178444665, 137052846, 87174547, 87174547, 87174547, 164125014, 87174547, 87174547, 87174547, 164125014, 81559009, 82612079, 102808035, 102808035, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2134364, 2134364, 2839782, 4566212, 4566212, 4566212, 2336331, 4566212, 4566212, 4566212, 2336331, 4898419, 4835773, 3843211, 3843211, 2781001, 2284668]⟩,
⟨49350,116035177052,19285465796,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173924841, 133581435, 84966502, 84966502, 84966502, 159967891, 84966502, 84966502, 84966502, 159967891, 79493200, 94698049, 102321108, 102321108, 141187041, 168224109],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2230868, 2188967, 2916032, 4695711, 4695711, 4695711, 2405576, 4695711, 4695711, 4695711, 2405576, 5030148, 4186125, 3863799, 3863799, 2748973, 2268052]⟩,
⟨29424,138713270842,38189646827,0,0,0,0,[170456466, 205923357, 205923357, 170456466, 202924353, 202924353, 146945235, 197989179, 202924353, 170456466, 231022226, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479438, 120185727, 123325012, 123325012, 144262012, 170327802],[2230868, 1813925, 1813925, 2230868, 1838628, 1838628, 2622493, 1898249, 1838628, 2230868, 1607187, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 2622493, 2230868, 2830411, 3264321, 3176403, 3176403, 2681431, 2233011]⟩,
⟨50208,116035177052,19285458474,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173924841, 133581435, 84966502, 84966502, 84966502, 159967891, 84966502, 84966502, 84966502, 146945235, 79493200, 83377760, 102321108, 102321108, 139821300, 167289758],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2230868, 2188967, 2916032, 4695711, 4695711, 4695711, 2405576, 4695711, 4695711, 4695711, 2622493, 5030148, 4790223, 3863799, 3863799, 2778972, 2283616]⟩,
⟨47855,120956499788,22910679821,0,0,0,0,[153764882, 153764882, 153764882, 153764882, 153764882, 153764882, 141425706, 141425706, 170456466, 198254373, 152267519, 96852077, 96852077, 96852077, 182345053, 96852077, 96852077, 96852077, 182345053, 90613139, 95045785, 106348997, 106348997, 141228993, 168252810],[2508899, 2508899, 2508899, 2508899, 2508899, 2508899, 2743731, 2743731, 2230868, 1895045, 2533840, 4095047, 4095047, 4095047, 2087244, 4095047, 4095047, 4095047, 2087244, 4392495, 4171422, 3711591, 3711591, 2748052, 2267574]⟩,
⟨67749,119086825358,24482570282,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 170456466, 160370415, 102006050, 102006050, 102006050, 170456466, 102006050, 102006050, 102006050, 192048522, 95435108, 87578684, 106444390, 106444390, 140328122, 167636493],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 1838628, 2230868, 2398871, 3877121, 3877121, 3877121, 2230868, 3877121, 3877121, 3877121, 1970017, 4154960, 4545795, 3708273, 3708273, 2767839, 2277840]⟩]  -- adjusted tangent
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 116627652250403574 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 116627652250403574 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 116627652250403574 ≤ 119103479360907303 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![1304716539011,119177801727,6462375917,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793574911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9191310041,0,209264737],
![0,0,0,0],
![0,396124376593,70635327537,1666231648],
![5963871125021,0,0,0],
![39109023650308,0,0,0],
![0,990371444604,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552193,421838665]
  | some i => match i.val with
    | 1 => ![448961405522,131271576504,17016597641,402054219]
    | 3 => ![414257554518,131271585389,17016597641,437450629]
    | 4 => ![414257554518,131271585389,17016597641,437450629]
    | 5 => ![1842096383947,119053464210,18230113628,521351037]
    | 7 => ![2031974061519,116470077459,20109216377,430059383]
    | 9 => ![1820982666114,118081991130,24541851397,483304043]
    | 10 => ![2029361336120,116433581030,20083358773,430627332]
    | 12 => ![1706374003294,117964121546,23414643361,516939214]
    | 13 => ![2017217062132,116264054873,19963174599,433266629]
    | 15 => ![2507107302510,115312972786,19289591234,448059404]
    | 16 => ![3902914560588,146013222422,41701989837,273956488]
    | 17 => ![2496511358282,115312972786,19289591234,448059404]
    | 18 => ![2477720722501,116386786779,20050223081,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770882,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 146945235, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 104551248, 104551248, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 2445907, 2622493, 3241453, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,131249604030,17012770882,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨67524,131249604030,17012770882,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,119033456168,18226147344,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 105899340, 105899340, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2310272, 2310272, 3066305, 4935047, 4935047, 4935047, 2531744, 4935047, 4935047, 4935047, 2531744, 5290583, 5113279, 3727229, 3727229, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942426,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 170456466, 170456466, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 107986830, 107986830, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2230868, 2230868, 2842248, 4569821, 4569821, 4569821, 2338571, 4569821, 4569821, 4569821, 2338571, 4902395, 4814115, 3654630, 3654630, 2683532, 2216891]⟩,
⟨51492,118062139987,24536868691,0,0,0,0,[120924051, 120924051, 120924051, 120924051, 120924051, 120924051, 102558010, 102558010, 208041952, 170456466, 159784783, 95086603, 95086603, 95086603, 174980044, 95086603, 95086603, 95086603, 129133695, 95086603, 77770827, 111927313, 112911033, 143538355, 171183820],[3243644, 3243644, 3243644, 3243644, 3243644, 3243644, 3853783, 3853783, 1796474, 2230868, 2408626, 4169696, 4169696, 4169696, 2176219, 4169696, 4169696, 4169696, 3013727, 4169696, 5149320, 3517587, 3483375, 2697326, 2222081]⟩,
⟨54930,116413996117,20079091713,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 107958105, 107958105, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2138226, 2138226, 2845175, 4574103, 4574103, 4574103, 2341229, 4574103, 4574103, 4574103, 2341229, 4907113, 4817950, 3655629, 3655629, 2683703, 2216955]⟩,
⟨51440,117944289440,23409835359,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 110520167, 111658821, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 1868179, 2230868, 2505390, 4341144, 4341144, 4341144, 2261485, 4341144, 4341144, 4341144, 2261485, 4341144, 5344955, 3566525, 3526924, 2704819, 2224900]⟩,
⟨59598,116244497340,19958888378,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 177318485, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 163089206, 81044282, 82612079, 107824593, 107824593, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2230868, 2147969, 2858780, 4597085, 4597085, 4597085, 2353584, 4597085, 4597085, 4597085, 2353584, 4929040, 4835773, 3660272, 3660272, 2684497, 2217254]⟩,
⟨49350,115293568861,19285465767,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94698049, 107076311, 107076311, 145580547, 172485568],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2230868, 2230868, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 4186125, 3686296, 3686296, 2652469, 2206355]⟩,
⟨29424,145988860179,41694330399,0,0,0,0,[223369960, 202924353, 223369960, 202924353, 202924353, 223369960, 202924353, 218121612, 250671240, 250671240, 202924353, 146945235, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 170456466, 147714943, 129133695, 131974188, 131974188, 149735049, 175423192],[1670218, 1838628, 1670218, 1838628, 1838628, 1670218, 1838628, 1713449, 1445339, 1445339, 1838628, 2622493, 2440262, 2440262, 1838628, 2440262, 2440262, 2440262, 2230868, 2609672, 3013727, 2951335, 2951335, 2576023, 2170866]⟩,
⟨50208,115293568861,19285458445,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94436642, 107076311, 107076311, 145549009, 172485568],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2202572, 2202572, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 4199332, 3686296, 3686296, 2653162, 2206355]⟩,
⟨47855,116367209425,20045976986,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 115173298, 86909730, 86909730, 86909730, 163626438, 81311251, 93973061, 107921295, 107921295, 145493080, 172521115],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2140912, 2140912, 2848926, 4580110, 4580110, 4580110, 3404697, 4580110, 4580110, 4580110, 2344635, 4913158, 4222752, 3656909, 3656909, 2654390, 2205925]⟩,
⟨60285,116978888196,20479155529,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 108402679, 108402679, 144278937, 171690478],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2105785, 2105785, 2799873, 4507828, 4507828, 4507828, 2300089, 4507828, 4507828, 4507828, 2300089, 4834099, 4758601, 3640167, 3640167, 2681059, 2215960]⟩]  -- adjusted tangent
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 114657071474842416 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 114657071474842416 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 114657071474842416 ≤ 117049359257904206 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![1304716539011,119177801727,6462375917,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793574911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9191310041,0,209264737],
![0,0,0,0],
![0,343030979271,66186975657,1833080108],
![4227157149251,0,0,0],
![39369631213579,0,0,0],
![0,1064838623489,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552193,421838665]
  | some i => match i.val with
    | 1 => ![448961405522,131271576504,17016597641,402054219]
    | 3 => ![414257554518,131271585389,17016597641,437450629]
    | 4 => ![414257554518,131271585389,17016597641,437450629]
    | 5 => ![1842096383947,119053464210,18230113628,521351037]
    | 7 => ![2031974061519,116470077459,20109216377,430059383]
    | 9 => ![1873165317199,115627029935,23779182550,468844090]
    | 10 => ![2029361336120,116433581030,20083358773,430627332]
    | 12 => ![1706374003294,116972614873,23414643156,516939214]
    | 13 => ![2017217062132,116263900715,19963174599,433266629]
    | 15 => ![2881592086220,115312984352,19289591234,448059677]
    | 16 => ![4272472563826,157400258314,45102556746,332400310]
    | 17 => ![2193762630897,115312984352,19289591234,448059677]
    | 18 => ![2202638386393,116386786779,20050223081,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770882,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 99609600, 99609600, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,131249604030,17012770882,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨67524,131249604030,17012770882,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,119033456168,18226147344,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 100957692, 100957692, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2310272, 2310272, 3066305, 4935047, 4935047, 4935047, 2531744, 4935047, 4935047, 4935047, 2531744, 5290583, 5113279, 3921449, 3921449, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942426,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 146945235, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 103045182, 103045182, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2136130, 2622493, 2842248, 4569821, 4569821, 4569821, 2338571, 4569821, 4569821, 4569821, 2338571, 4902395, 4814115, 3833183, 3833183, 2780036, 2284168]⟩,
⟨51492,115607575287,23774323021,0,0,0,0,[124389286, 124389286, 124389286, 124389286, 124389286, 124389286, 105454555, 105454555, 170456466, 202924353, 155854256, 96660626, 96660626, 96660626, 170456466, 96660626, 96660626, 96660626, 170456466, 92747578, 79058212, 102865480, 102865480, 139300166, 166933233],[3146597, 3146597, 3146597, 3146597, 3146597, 3146597, 3742698, 3742698, 2230868, 1838628, 2474096, 4103142, 4103142, 4103142, 2230868, 4103142, 4103142, 4103142, 2230868, 4284663, 5060245, 3840782, 3840782, 2790419, 2289554]⟩,
⟨54930,116413996117,20079091713,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 103016457, 103016457, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2138226, 2138226, 2845175, 4574103, 4574103, 4574103, 2341229, 4574103, 4574103, 4574103, 2341229, 4907113, 4817950, 3834398, 3834398, 2780207, 2284256]⟩,
⟨51440,116952942903,23409835154,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 104878164, 104878164, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 1868179, 2230868, 2505390, 4341144, 4341144, 4341144, 2261485, 4341144, 4341144, 4341144, 2261485, 4341144, 5344955, 3762744, 3762744, 2801323, 2295211]⟩,
⟨59598,116244343207,19958888378,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 146945235, 81044282, 82612079, 102882945, 102882945, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2230868, 2230868, 2858780, 4597085, 4597085, 4597085, 2353584, 4597085, 4597085, 4597085, 2622493, 4929040, 4835773, 3840043, 3840043, 2781001, 2284668]⟩,
⟨49350,115293580424,19285465767,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 103936881, 102134663, 102134663, 142301663, 168128723],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2202572, 2230868, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 3795480, 3871683, 3871683, 2724490, 2269641]⟩,
⟨29424,157374056980,45094348091,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 250671240, 250671240, 170456466, 202924353, 202924353, 146945235, 202924353, 169032737, 169032737, 169032737, 202924353, 169032737, 146945235, 169032737, 170456466, 158144125, 138250977, 130810221, 130810221, 146441501, 171818866],[1838628, 1838628, 1445339, 2230868, 1445339, 1445339, 2230868, 1838628, 1838628, 2622493, 1838628, 2254583, 2254583, 2254583, 1838628, 2254583, 2622493, 2254583, 2230868, 2435954, 2813464, 2976902, 2976902, 2633558, 2214409]⟩,
⟨50208,115293580424,19285458445,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86967597, 102134663, 102134663, 140254397, 167586055],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2202572, 2202572, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 4576667, 3871683, 3871683, 2769459, 2278680]⟩,
⟨47855,116367209425,20045976986,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 163626438, 86909730, 86909730, 86909730, 163626438, 81311251, 87186565, 102979647, 102979647, 140280815, 167604128],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2140912, 2140912, 2848926, 4580110, 4580110, 4580110, 2344635, 4580110, 4580110, 4580110, 2344635, 4913158, 4565605, 3835954, 3835954, 2768879, 2278379]⟩,
⟨60285,116978888196,20479155529,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 103461031, 103461031, 139885431, 167333633],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2105785, 2105785, 2799873, 4507828, 4507828, 4507828, 2300089, 4507828, 4507828, 4507828, 2300089, 4834099, 4758601, 3815600, 3815600, 2777563, 2282885]⟩]  -- adjusted tangent
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 112928668160636322 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 112928668160636322 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 112928668160636322 ≤ 115320955943698112 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![1304716539011,119177801727,6462375917,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793574911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9191310041,0,209264737],
![0,0,0,0],
![0,296696676228,62524525849,1987909389],
![2896639050640,0,0,0],
![39000731335537,0,0,0],
![0,1135920293858,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552386,421838665]
  | some i => match i.val with
    | 1 => ![448961405522,131271576504,17016597892,402054219]
    | 3 => ![414257554518,131271585389,17016597892,437450629]
    | 4 => ![414257554518,131271585389,17016597892,437450629]
    | 5 => ![1842096383947,119053464210,18230113628,521351037]
    | 7 => ![2031974061519,116470077459,20109216377,430059383]
    | 9 => ![1873165317199,115626980905,23779182550,468844090]
    | 10 => ![2029361336120,116433581030,20083358840,430627332]
    | 12 => ![1706374003294,116972703783,23600269339,516939214]
    | 13 => ![2017217062132,116263900715,19963174599,433266629]
    | 15 => ![2881592086220,115312972786,19289591622,448059404]
    | 16 => ![4272472563826,157400258314,45102556899,332400310]
    | 17 => ![2193762630897,115312972786,19289591622,448059404]
    | 18 => ![2202638386393,116386786779,20050223081,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012771133,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 115173298, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 95541006, 95541011, 132401847, 160586905],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 2445907, 2445907, 3404697, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,131249604030,17012771133,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 95541006, 95541011, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨67524,131249604030,17012771133,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 146945235, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 129133695, 72007441, 62949534, 95541006, 95541011, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2622493, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 3013727, 5576826, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,119033456168,18226147344,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 96889098, 96889102, 134149518, 161853213],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2310272, 2310272, 3066305, 4935047, 4935047, 4935047, 2531744, 4935047, 4935047, 4935047, 2531744, 5290583, 5113279, 4093481, 4093481, 2903554, 2374172]⟩,
⟨53724,116450486652,20104942426,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 146945235, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 98976588, 98976593, 134714673, 162239855],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2136130, 2622493, 2842248, 4569821, 4569821, 4569821, 2338571, 4569821, 4569821, 4569821, 2338571, 4902395, 4814115, 4005216, 4005216, 2891140, 2367732]⟩,
⟨51492,115607526265,23774323021,0,0,0,0,[124389286, 124389286, 124389286, 124389286, 124389286, 124389286, 105454555, 105454555, 170456466, 202924353, 155854256, 96660626, 96660626, 96660626, 170456466, 96660626, 96660626, 96660626, 170456466, 92747578, 79058212, 98416584, 103053549, 134241992, 161916478],[3146597, 3146597, 3146597, 3146597, 3146597, 3146597, 3742698, 3742698, 2230868, 1838628, 2474096, 4103142, 4103142, 4103142, 2230868, 4103142, 4103142, 4103142, 2230868, 4284663, 5060245, 4028894, 3832830, 2901523, 2373118]⟩,
⟨54930,116413996117,20079091780,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 98947863, 98947868, 134706896, 162234535],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2138226, 2138226, 2845175, 4574103, 4574103, 4574103, 2341229, 4574103, 4574103, 4574103, 2341229, 4907113, 4817950, 4006430, 4006430, 2891311, 2367820]⟩,
⟨51440,116953031799,23595431357,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 201723822, 154932199, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 99918396, 102854795, 133745552, 161576846],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2230868, 1853131, 2489455, 4341144, 4341144, 4341144, 2261485, 4341144, 4341144, 4341144, 2261485, 4341144, 5344955, 3965393, 3841234, 2912427, 2378775]⟩,
⟨59598,116244343207,19958888378,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 146945235, 81044282, 82612079, 98814351, 98814355, 134670750, 162209806],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2230868, 2230868, 2858780, 4597085, 4597085, 4597085, 2353584, 4597085, 4597085, 4597085, 2622493, 4929040, 4835773, 4012076, 4012075, 2892105, 2368232]⟩,
⟨49350,115293568861,19285466155,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 103936881, 98066069, 98066074, 137243489, 163111968],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2202572, 2230868, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 3795480, 4043715, 4043715, 2835594, 2353205]⟩,
⟨29424,157374056980,45094348244,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 250671240, 250671240, 170456466, 202924353, 202924353, 146945235, 202924353, 169032737, 169032737, 169032737, 202924353, 169032737, 169032737, 169032737, 170456466, 158144125, 138250977, 126741627, 126741632, 141383327, 166802111],[1838628, 1838628, 1445339, 2230868, 1445339, 1445339, 2230868, 1838628, 1838628, 2622493, 1838628, 2254583, 2254583, 2254583, 1838628, 2254583, 2254583, 2254583, 2230868, 2435954, 2813464, 3080719, 3080719, 2744662, 2291738]⟩,
⟨50208,115293568861,19285458833,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86967597, 98066069, 98066074, 135196223, 162569300],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2202572, 2202572, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 4576667, 4043715, 4043715, 2880563, 2362244]⟩,
⟨47855,116367209425,20045976986,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 163626438, 86909730, 86909730, 86909730, 163626438, 81311251, 87186565, 98911053, 98911057, 135222641, 162587373],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2140912, 2140912, 2848926, 4580110, 4580110, 4580110, 2344635, 4580110, 4580110, 4580110, 2344635, 4913158, 4565605, 4007987, 4007987, 2879982, 2361943]⟩,
⟨60285,116978888196,20479155722,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 99392437, 99392442, 134827257, 162316878],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2105785, 2105785, 2799873, 4507828, 4507828, 4507828, 2300089, 4507828, 4507828, 4507828, 2300089, 4834099, 4758601, 3987632, 3987632, 2888667, 2366449]⟩]  -- adjusted tangent
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 110991605326122391 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 110991605326122391 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 110991605326122391 ≤ 113383893109184181 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,27478237944,0,191702112],
![0,0,0,0],
![1383589140503,119257965872,6296290304,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845658502],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136809],
![0,0,0,0],
![0,290113120992,61475528126,1999327478],
![2896639050640,0,0,0],
![39000731335537,0,0,0],
![0,1144725365516,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,113111866457,25656218361,424329828]
  | some i => match i.val with
    | 1 => ![448961405522,125901647389,18231681228,402054122]
    | 3 => ![414257554518,122946192180,18900431631,437450629]
    | 4 => ![414257554518,125901647389,18231681228,437450629]
    | 5 => ![1379896525519,105722579667,18231681228,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003706]
    | 9 => ![1353830285048,105722472799,20651633262,535532923]
    | 10 => ![1509435478983,105722579667,18231681228,477616724]
    | 12 => ![1289366741649,106968891633,20342252623,562606809]
    | 13 => ![1519722013252,105885565183,19203985174,473930438]
    | 15 => ![1877101574408,105722579667,18231681228,477616724]
    | 16 => ![4003011503269,133985856584,45702963351,332400310]
    | 17 => ![2564931029731,105722579667,18231681228,477616724]
    | 18 => ![2564931029731,117592842035,24442971887,348386912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227658224,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,122925555433,18896300619,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 96283924, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2253914, 2253914, 2997885, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 4150483, 4119070, 2944211, 2395265]⟩,
⟨67524,125880533314,18227658224,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,105704724660,18227714691,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5362342, 4150483, 4150482, 2913069, 2395265]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 95557123, 95557127, 134105471, 160603022],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2327038, 2327038, 3087956, 4964300, 4964300, 4964300, 2547165, 4964300, 4964300, 4964300, 2547165, 5322415, 5138541, 4149801, 4149801, 2904521, 2394996]⟩,
⟨51492,105704617810,20647278855,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 180823689, 180823689, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 95541006, 98229329, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2105623, 2105623, 2799647, 4507498, 4507498, 4507498, 2299884, 4507498, 4507498, 4507498, 2299884, 4833735, 5413546, 4150483, 4036812, 2914773, 2379992]⟩,
⟨54930,105704724660,18227713227,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 95541006, 95541011, 134101896, 160586905],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5140591, 4150483, 4150482, 2904600, 2395265]⟩,
⟨51440,106950835338,20337940835,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 178747708, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 96932217, 97885639, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2230868, 2130703, 2834669, 4558734, 4558734, 4558734, 2354264, 4558734, 4558734, 4558734, 2354264, 4890180, 5540177, 4091658, 4051344, 2918987, 2382179]⟩,
⟨59598,105867683853,19199821567,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 171109796, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 95723051, 96621141, 134132513, 161667035],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2222975, 2622493, 2963522, 4777522, 4777522, 4777522, 2448703, 4777522, 4777522, 4777522, 2448703, 5119171, 5123032, 4142785, 4104811, 2903927, 2377273]⟩,
⟨49350,105704724660,18227726621,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 95541006, 95541011, 135196223, 160586905],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4576667, 4150483, 4150482, 2880563, 2395265]⟩,
⟨29424,133963436850,45694657726,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 118604318, 126058789, 141523814, 166898223],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 2787887, 3308609, 3099842, 2741576, 2290137]⟩,
⟨50208,105704724660,18227719299,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 146945235, 80404006, 80404006, 80404006, 151378006, 75224606, 103936881, 95541006, 95541011, 137243489, 160586905],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2622493, 4967129, 4967129, 4967129, 2548657, 5325494, 3795480, 4150483, 4150482, 2835594, 2395265]⟩,
⟨47855,117573069893,24438016330,0,0,0,0,[164015165, 164015165, 164015165, 164015165, 164015165, 164015165, 150853419, 150853419, 202924353, 206264022, 158419245, 100764978, 100764978, 100764978, 189711936, 100764978, 100764978, 100764978, 189711936, 94273983, 103936881, 102441113, 102441118, 137243489, 163969905],[2338160, 2338160, 2338160, 2338160, 2338160, 2338160, 2557395, 2557395, 1838628, 1811119, 2431371, 3929597, 3929597, 3929597, 1998245, 3929597, 3929597, 3929597, 1998245, 4207549, 3795480, 3858725, 3858725, 2835594, 2338914]⟩,
⟨67749,113092818026,25650947086,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 214405049, 202924353, 164671889, 100581188, 100581188, 100581188, 185091277, 100581188, 100581188, 100581188, 185091277, 97994881, 82264819, 103788906, 103788910, 134628855, 162181144],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3644044, 3644044, 1744062, 1838628, 2327221, 3937368, 3937368, 3937368, 2054067, 3937368, 3937368, 3937368, 2054067, 4046725, 4856431, 3801737, 3801736, 2893025, 2368710]⟩]  -- adjusted tangent
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 110458944994258107 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 110458944994258107 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 110458944994258107 ≤ 112934772104761836 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,27478237944,0,191702112],
![0,0,0,0],
![1383589140503,119257965872,6296290304,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845767358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136809],
![0,0,0,0],
![0,390604726305,69586329814,1660594695],
![5963871125021,0,0,0],
![39109023650308,0,0,0],
![0,997994324081,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,107412634682,21437585141,458746803]
  | some i => match i.val with
    | 1 => ![448961405522,125901647389,18231680886,402054122]
    | 3 => ![414257554518,122946192180,18900431631,437450629]
    | 4 => ![414257554518,125901647389,18231680886,437450629]
    | 5 => ![1379896525519,105722902362,18231680989,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003225]
    | 9 => ![1353830285048,105722513419,20651633262,535532923]
    | 10 => ![1509435478983,105722902362,18231680989,477508222]
    | 12 => ![1289366741649,106968859953,20342252741,562606809]
    | 13 => ![1519722013252,105885602090,19203984785,473930438]
    | 15 => ![1877101574408,105722902362,18231680989,477508222]
    | 16 => ![3586253504100,132484521144,41868075450,332400310]
    | 17 => ![2165373469690,105722902362,18231680989,477508222]
    | 18 => ![1950464294259,108277878307,19920839416,434196270]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657882,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,122925555433,18896300619,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 105294161, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2253914, 2253914, 2997885, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3774113, 3748276, 2736602, 2239129]⟩,
⟨67524,125880533314,18227657882,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,105705047303,18227714452,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 104551248, 104551248, 143168014, 169960505],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5362342, 3774113, 3774113, 2705461, 2239129]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 129133695, 75269100, 77926619, 104567365, 104567365, 143557151, 169976622],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2327038, 2327038, 3087956, 4964300, 4964300, 4964300, 2547165, 4964300, 4964300, 4964300, 3013727, 5322415, 5138541, 3773553, 3773553, 2696913, 2238861]⟩,
⟨51492,105704658423,20647278855,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 180823689, 180823689, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 146945235, 82646346, 74058090, 104551248, 104551248, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2105623, 2105623, 2799647, 4507498, 4507498, 4507498, 2299884, 4507498, 4507498, 4507498, 2622493, 4833735, 5413546, 3774113, 3774113, 2707165, 2225783]⟩,
⟨54930,105705047303,18227712988,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 129133695, 75224606, 77896986, 104551248, 104551248, 143553576, 169960505],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2622493, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 3013727, 5325494, 5140591, 3774113, 3774113, 2696992, 2239129]⟩,
⟨51440,106950803663,20337940953,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 146945235, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 106895877, 106895877, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2130703, 2622493, 2834669, 4558734, 4558734, 4558734, 2354264, 4558734, 4558734, 4558734, 2354264, 4890180, 5540177, 3692571, 3692571, 2711379, 2227369]⟩,
⟨59598,105867720755,19199821179,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 171109796, 171109796, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 104894917, 104894917, 143584193, 171040635],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2222975, 2222975, 2963522, 4777522, 4777522, 4777522, 2448703, 4777522, 4777522, 4777522, 2448703, 5119171, 5123032, 3762161, 3762161, 2696319, 2223811]⟩,
⟨49350,105705047303,18227726382,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 104551248, 104551248, 144647903, 169960505],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4576667, 3774113, 3774113, 2672955, 2239129]⟩,
⟨29424,132462343887,41860389188,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 248222097, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 170456466, 147714943, 129133695, 130808859, 130808859, 149735049, 175423192],[2230868, 2230868, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 1465512, 2440262, 2440262, 2440262, 2230868, 2440262, 2440262, 2440262, 2230868, 2609672, 3013727, 2976932, 2976932, 2576023, 2170866]⟩,
⟨50208,105705047303,18227719060,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94079483, 104551248, 104551248, 145505920, 169960505],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4217375, 3774113, 3774113, 2654108, 2239129]⟩,
⟨47855,108259610601,19916614217,0,0,0,0,[133671116, 133671116, 133671116, 133671116, 133671116, 133671116, 122944386, 122944386, 175919973, 175919973, 135113764, 85941164, 85941164, 85941164, 161802903, 85941164, 85941164, 85941164, 161802903, 80405077, 88777510, 106427730, 106427730, 144866261, 171836987],[2914062, 2914062, 2914062, 2914062, 2914062, 2914062, 3187063, 3187063, 2164864, 2164864, 2882374, 4637729, 4637729, 4637729, 2375010, 4637729, 4637729, 4637729, 2375010, 4967066, 4485231, 3708852, 3708852, 2668158, 2214190]⟩,
⟨60285,107394506719,21433034394,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 129133695, 170456466, 142930539, 90913145, 90913145, 90913145, 171163732, 90913145, 90913145, 90913145, 171163732, 85056777, 79258368, 108112679, 108112679, 143717820, 171306598],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 3013727, 2230868, 2710677, 4377338, 4377338, 4377338, 2222324, 4377338, 4377338, 4377338, 2222324, 4690340, 5046396, 3650253, 3650253, 2693384, 2220598]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 110046632673828448 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 110046632673828448 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 110046632673828448 ≤ 112438920456890238 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,27478237944,0,191702112],
![0,0,0,0],
![1383589140503,119257965872,6296290304,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845658502],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136809],
![0,0,0,0],
![0,337624640768,65137977934,1844498197],
![4227157149251,0,0,0],
![39369631213579,0,0,0],
![0,1072466478414,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,107266432423,21466161136,458746803]
  | some i => match i.val with
    | 1 => ![448961405522,125901647389,18231680886,402054122]
    | 3 => ![414257554518,122946192180,18900431631,437450629]
    | 4 => ![414257554518,125901647389,18231680886,437450629]
    | 5 => ![1379896525519,105722507796,18231680989,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003217]
    | 9 => ![1353830285048,105722507796,20651633262,535532923]
    | 10 => ![1509435478983,105722507796,18231680989,477617135]
    | 12 => ![1289366741649,106968859953,20342252741,562606809]
    | 13 => ![1519722013252,105885591366,19203984785,473930438]
    | 15 => ![1762654867040,105722507796,18231680989,477617135]
    | 16 => ![3541094507165,132484521144,41452535630,332400310]
    | 17 => ![1877101574408,105722507796,18231680989,477617135]
    | 18 => ![1950191818860,108273433462,19918388244,434250069]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657882,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 115173298, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 99609600, 99609600, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 3404697, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,122925555433,18896300619,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 146945235, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 100352513, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2622493, 2622493, 2997885, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3978450, 3947038, 2833107, 2311701]⟩,
⟨67524,125880533314,18227657882,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 99609600, 99609600, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,105704652801,18227714452,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 99609600, 99609600, 138774508, 165603660],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5362342, 3978450, 3978450, 2801965, 2311701]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 146945235, 146945235, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 99625717, 99625717, 139163645, 165619777],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2622493, 2622493, 3087956, 4964300, 4964300, 4964300, 2547165, 4964300, 4964300, 4964300, 2547165, 5322415, 5138541, 3977769, 3977769, 2793417, 2311432]⟩,
⟨51492,105704652801,20647278855,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 170456466, 129133695, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 99609600, 99609600, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2230868, 2230868, 3013727, 4507498, 4507498, 4507498, 2299884, 4507498, 4507498, 4507498, 2299884, 4833735, 5413546, 3978450, 3978450, 2803669, 2296429]⟩,
⟨54930,105704652801,18227712988,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 146945235, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 99609600, 99609600, 139160070, 165603660],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2622493, 4967129, 4967129, 4967129, 2548657, 5325494, 5140591, 3978450, 3978450, 2793496, 2311701]⟩,
⟨51440,106950803663,20337940953,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 170456466, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 101954229, 101954229, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2130703, 2230868, 2834669, 4558734, 4558734, 4558734, 2354264, 4558734, 4558734, 4558734, 2354264, 4890180, 5540177, 3879312, 3879312, 2807884, 2298615]⟩,
⟨59598,105867710032,19199821179,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 99989159, 99989159, 139190687, 166683790],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2230868, 2622493, 2963522, 4777522, 4777522, 4777522, 2448703, 4777522, 4777522, 4777522, 2448703, 5119171, 5123032, 3962401, 3962401, 2792823, 2293709]⟩,
⟨49350,105704652801,18227726382,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 84144108, 99609600, 99609600, 139913756, 165603660],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4744634, 3978450, 3978450, 2776941, 2311701]⟩,
⟨29424,132462343887,41444916480,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 211236883, 146945235, 202924353, 170456466, 170456466, 156523316, 156523316, 156523316, 170456466, 156523316, 156523316, 156523316, 202924353, 146440526, 128019588, 125405589, 125405589, 145207131, 170974391],[2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1770158, 2622493, 1838628, 2230868, 2230868, 2462952, 2462952, 2462952, 2230868, 2462952, 2462952, 2462952, 1838628, 2633579, 3044929, 3118135, 3118135, 2660671, 2224611]⟩,
⟨50208,105704652801,18227719060,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 99609600, 99609600, 140254397, 165603660],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4576667, 3978450, 3978450, 2769459, 2311701]⟩,
⟨47855,108255166474,19914163441,0,0,0,0,[133654670, 133654670, 133654670, 133654670, 133654670, 133654670, 122929260, 122929260, 175903527, 175903527, 135101133, 85933130, 85933130, 85933130, 161787777, 85933130, 85933130, 85933130, 161787777, 80397560, 88770787, 101483359, 101483359, 140471944, 167477419],[2914423, 2914423, 2914423, 2914423, 2914423, 2914423, 3187486, 3187486, 2165063, 2165063, 2882651, 4638207, 4638207, 4638207, 2375262, 4638207, 4638207, 4638207, 2375262, 4967575, 4485570, 3899222, 3899222, 2764680, 2280490]⟩,
⟨60285,107248328074,21461605773,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 186289267, 143077810, 91006819, 91006819, 91006819, 171340094, 91006819, 91006819, 91006819, 171340094, 85144417, 79258368, 103202776, 103202776, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2230868, 2039594, 2707442, 4372606, 4372606, 4372606, 2220193, 4372606, 4372606, 4372606, 2220193, 4685127, 5046396, 3826520, 3826520, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 108326449783633596 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 108326449783633596 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 108326449783633596 ≤ 110718737566695386 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,27478237944,0,191702112],
![0,0,0,0],
![1383589140503,119257965872,6296290304,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845658502],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136809],
![0,0,0,0],
![0,290113120992,61475528126,1999327478],
![2896639050640,0,0,0],
![39000731335537,0,0,0],
![0,1144725365516,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597405549,21596955198,458746803]
  | some i => match i.val with
    | 1 => ![448961405522,125901647389,18231681228,402054122]
    | 3 => ![414257554518,122946192180,18900431631,437450629]
    | 4 => ![414257554518,125901647389,18231681228,437450629]
    | 5 => ![1379896525519,105722579667,18231681228,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003706]
    | 9 => ![1353830285048,105722472799,20651633262,535532923]
    | 10 => ![1509435478983,105722579667,18231681228,477616724]
    | 12 => ![1289366741649,106968891633,20342252623,562606809]
    | 13 => ![1519722013252,105885565183,19203985174,473930438]
    | 15 => ![1762654867040,105722579667,18231681228,477616724]
    | 16 => ![3586253504100,139447862028,41868075714,332400310]
    | 17 => ![1877101574408,105722579667,18231681228,477616724]
    | 18 => ![1948944403264,108253108441,19907169775,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227658224,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,122925555433,18896300619,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 96283924, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2253914, 2253914, 2997885, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 4150483, 4119070, 2944211, 2395265]⟩,
⟨67524,125880533314,18227658224,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,105704724660,18227714691,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5362342, 4150483, 4150482, 2913069, 2395265]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 95557123, 95557127, 134105471, 160603022],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2327038, 2327038, 3087956, 4964300, 4964300, 4964300, 2547165, 4964300, 4964300, 4964300, 2547165, 5322415, 5138541, 4149801, 4149801, 2904521, 2394996]⟩,
⟨51492,105704617810,20647278855,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 170456466, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 95541006, 98229329, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2230868, 2230868, 2799647, 4507498, 4507498, 4507498, 2299884, 4507498, 4507498, 4507498, 2299884, 4833735, 5413546, 4150483, 4036812, 2914773, 2379992]⟩,
⟨54930,105704724660,18227713227,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 95541006, 95541011, 134101896, 160586905],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5140591, 4150483, 4150482, 2904600, 2395265]⟩,
⟨51440,106950835338,20337940835,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 170456466, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 96932217, 97885639, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2130703, 2230868, 2834669, 4558734, 4558734, 4558734, 2354264, 4558734, 4558734, 4558734, 2354264, 4890180, 5540177, 4091658, 4051344, 2918987, 2382179]⟩,
⟨59598,105867683853,19199821567,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 95723051, 96621141, 134132513, 161667035],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2230868, 2622493, 2963522, 4777522, 4777522, 4777522, 2448703, 4777522, 4777522, 4777522, 2448703, 5119171, 5123032, 4142785, 4104811, 2903927, 2377273]⟩,
⟨49350,105704724660,18227726621,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 84144108, 95541006, 95541011, 134855582, 160586905],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4744634, 4150483, 4150482, 2888045, 2395265]⟩,
⟨29424,139424560139,41860389452,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 218768290, 202924353, 213743562, 146945235, 202924353, 170456466, 170456466, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 121798617, 121798622, 140283369, 166049592],[2230868, 1838628, 1838628, 2230868, 1708122, 1838628, 1749511, 2622493, 1838628, 2230868, 2230868, 2440262, 2440262, 2440262, 2230868, 2440262, 2440262, 2440262, 1838628, 2609672, 3013727, 3219151, 3219151, 2768822, 2304273]⟩,
⟨50208,105704724660,18227719299,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 95541006, 95541011, 135196223, 160586905],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4576667, 4150483, 4150482, 2880563, 2395265]⟩,
⟨47855,108234844736,19902946784,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 175828251, 175828251, 135043318, 85896355, 85896355, 85896355, 161718541, 85896355, 85896355, 85896355, 161718541, 80363154, 88740015, 97402302, 97402307, 135410057, 162448201],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2165972, 2165972, 2883921, 4640395, 4640395, 4640395, 2376415, 4640395, 4640395, 4640395, 2376415, 4969956, 4487125, 4071781, 4071781, 2875866, 2364261]⟩,
⟨60285,106579409252,21592378711,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 187166912, 143751877, 91435570, 91435570, 91435570, 172147310, 91435570, 91435570, 91435570, 172147310, 85545549, 79258368, 96517573, 99279485, 134266140, 161932998],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2230868, 2028991, 2692636, 4350946, 4350946, 4350946, 2210441, 4350946, 4350946, 4350946, 2210441, 4661264, 5046396, 4109190, 3992408, 2900992, 2372843]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 106378747807092541 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 106378747807092541 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 106378747807092541 ≤ 108771035590154331 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28454216342,0,191702112],
![0,0,0,0],
![1383589140503,119257965872,7039793364,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825047307],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136810],
![0,0,0,0],
![0,337624640768,65137977934,1844498196],
![4227157149251,0,0,0],
![39369631213579,0,0,0],
![0,1072466478414,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713403953,491921327]
  | some i => match i.val with
    | 1 => ![448961405522,129187478584,17488177826,402054122]
    | 3 => ![414257554518,121970213782,19121271776,437450629]
    | 4 => ![414257554518,129187478584,17488177826,437450629]
    | 5 => ![1379896525519,104746529398,17488177929,524585427]
    | 7 => ![1510636588171,105741497675,18246188587,477003111]
    | 9 => ![1353830285048,104746529398,20651633140,535532923]
    | 10 => ![1509435478983,105722456682,18231681134,477409363]
    | 12 => ![1289366743477,105992899714,20342252679,562606809]
    | 13 => ![1519722013252,105885553567,19203985079,473930438]
    | 15 => ![1955690164022,104746529398,17488177929,498228330]
    | 16 => ![2859513452073,121746578011,34437318131,390752480]
    | 17 => ![1644438584982,104746529398,17488177929,498228330]
    | 18 => ![1612537011818,105652081741,18178072226,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129165833823,17484274904,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 99609600, 99609600, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,121949734663,19117105097,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 146945235, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 101423800, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2169409, 2622493, 2888720, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3978450, 3901740, 2833107, 2311701]⟩,
⟨67524,129165833823,17484274904,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 99609600, 99609600, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,104728832031,17484331473,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 74701164, 99609600, 99609600, 138774508, 165603660],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2622493, 5325494, 5362342, 3978450, 3978450, 2801965, 2311701]⟩,
⟨53724,105723639613,18242215529,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 100451672, 100451672, 139163645, 166445732],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2243937, 2243937, 2987781, 4819311, 4819311, 4819311, 2470733, 4819311, 4819311, 4819311, 2470733, 5164644, 5138541, 3942845, 3942845, 2793417, 2297675]⟩,
⟨51492,104728832031,20647278733,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 99609600, 99609600, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2045352, 2045352, 2715482, 4395825, 4395825, 4395825, 2294662, 4395825, 4395825, 4395825, 2294662, 4698085, 5413546, 3978450, 3978450, 2803669, 2296429]⟩,
⟨54930,105704601696,18227713133,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 100435556, 100435556, 139160070, 166429616],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2245559, 2245559, 2989423, 4822140, 4822140, 4822140, 2472224, 4822140, 4822140, 4822140, 2472224, 5167723, 5140591, 3943526, 3943526, 2793496, 2297943]⟩,
⟨51440,105975001049,20337940891,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 102510246, 102510246, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2070431, 2070431, 2750504, 4494059, 4494059, 4494059, 2354264, 4494059, 4494059, 4494059, 2354264, 4754530, 5540177, 3855802, 3855802, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821473,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 170456466, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 101515686, 101515686, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2162704, 2230868, 2879357, 4632532, 4632532, 4632532, 2372270, 4632532, 4632532, 4632532, 2372270, 4962204, 5123032, 3897855, 3897855, 2792823, 2290802]⟩,
⟨49350,104728832031,17484343404,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 99609600, 99609600, 140488309, 165603660],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4478717, 3978450, 3978450, 2764321, 2311701]⟩,
⟨29424,121726135011,34430831991,0,0,0,0,[146945235, 170456466, 146945235, 170456466, 175536736, 170456466, 173403768, 173403768, 250671240, 202924353, 170456466, 135964272, 135964272, 135964272, 250203852, 135964272, 135964272, 135964272, 170456466, 127205838, 111204456, 118438357, 118438357, 143178463, 169586509],[2622493, 2230868, 2622493, 2230868, 2169494, 2230868, 2195262, 2195262, 1445339, 1838628, 2230868, 2863692, 2863692, 2863692, 1449189, 2863692, 2863692, 2863692, 2230868, 3067718, 3542726, 3313257, 3313257, 2705231, 2245359]⟩,
⟨50208,104728832031,17484336082,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 99609600, 99609600, 139561895, 165603660],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3725204, 3725204, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4918133, 3978450, 3978450, 2784670, 2311701]⟩,
⟨47855,105634238121,18174128497,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 100376002, 100376002, 139466943, 166370062],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2251550, 2251550, 2995491, 4832594, 4832594, 4832594, 2477735, 4832594, 4832594, 4832594, 2477735, 5179099, 4964953, 3946044, 3946044, 2786755, 2298935]⟩,
⟨54277,105024387739,17709486232,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 99859803, 99859803, 139032354, 165853863],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2303486, 2303486, 3057543, 4923208, 4923208, 4923208, 2525503, 4923208, 4923208, 4923208, 2525503, 5277701, 5213836, 3967871, 3967871, 2796301, 2307533]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 105726840202599879 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 105726840202599879 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 105726840202599879 ≤ 108051884647066924 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28454216342,0,191702112],
![0,0,0,0],
![1383589140503,119257965872,7039793364,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825047307],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136810],
![0,0,0,0],
![0,290113120991,61475528126,1999327477],
![2896639050640,0,0,0],
![39000731335537,0,0,0],
![0,1144725365517,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713404172,491921327]
  | some i => match i.val with
    | 1 => ![448961405522,129187478584,17488178168,402054122]
    | 3 => ![414257554518,121970213782,19121271604,437450629]
    | 4 => ![414257554518,129187478584,17488178168,437450629]
    | 5 => ![1379896525519,104746601269,17488178168,524585427]
    | 7 => ![1510636588171,105741497675,18246188711,477003111]
    | 9 => ![1353830285048,104746494402,20651633140,535532923]
    | 10 => ![1509435478983,105722456682,18231681134,477409363]
    | 12 => ![1289366743477,105992913236,20342252679,562606809]
    | 13 => ![1519722013252,105885565916,19203984903,473930438]
    | 15 => ![1955690164022,104746601269,17488178168,498227919]
    | 16 => ![2859513452073,126079404910,34437318291,332400310]
    | 17 => ![1644438584982,104746601269,17488178168,498227919]
    | 18 => ![1612537011818,105652081741,18178072226,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129165833823,17484275246,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,121949734663,19117104925,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 146945235, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 97355210, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2169409, 2622493, 2888720, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 4150483, 4073773, 2944211, 2395265]⟩,
⟨67524,129165833823,17484275246,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,104728903890,17484331712,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2622493, 5325494, 5362342, 4150483, 4150482, 2913069, 2395265]⟩,
⟨53724,105723639613,18242215653,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 96383078, 96383083, 134105471, 161428977],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2243937, 2243937, 2987781, 4819311, 4819311, 4819311, 2470733, 4819311, 4819311, 4819311, 2470733, 5164644, 5138541, 4114877, 4114877, 2904521, 2381238]⟩,
⟨51492,104728797041,20647278733,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 95541006, 99055285, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2045352, 2045352, 2715482, 4395825, 4395825, 4395825, 2294662, 4395825, 4395825, 4395825, 2294662, 4698085, 5413546, 4150483, 4001888, 2914773, 2379992]⟩,
⟨54930,105704601696,18227713133,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 146945235, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 96366962, 96366966, 134101896, 161412861],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2245559, 2245559, 2989423, 4822140, 4822140, 4822140, 2622493, 4822140, 4822140, 4822140, 2472224, 5167723, 5140591, 4115559, 4115558, 2904600, 2381507]⟩,
⟨51440,105975014569,20337940891,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 96932217, 98711595, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2070431, 2070431, 2750504, 4494059, 4494059, 4494059, 2354264, 4494059, 4494059, 4494059, 2354264, 4754530, 5540177, 4091658, 4016420, 2918987, 2382179]⟩,
⟨59598,105867684586,19199821297,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 170456466, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 96812421, 97447096, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2162704, 2230868, 2879357, 4632532, 4632532, 4632532, 2372270, 4632532, 4632532, 4632532, 2372270, 4962204, 5123032, 4096723, 4069887, 2903927, 2374366]⟩,
⟨49350,104728903890,17484343643,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 95541006, 95541011, 135430135, 160586905],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4478717, 4150483, 4150482, 2875425, 2395265]⟩,
⟨29424,126058262126,34430832151,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 186587746, 173403768, 173403768, 250671240, 202924353, 213758342, 135964272, 135964272, 135964272, 250203852, 135964272, 135964272, 135964272, 170456466, 127205838, 111204456, 114369763, 114369768, 138120289, 164569754],[2230868, 2230868, 2230868, 2230868, 2230868, 2035988, 2195262, 2195262, 1445339, 1838628, 1749389, 2863692, 2863692, 2863692, 1449189, 2863692, 2863692, 2863692, 2230868, 3067718, 3542726, 3432643, 3432642, 2816335, 2328923]⟩,
⟨50208,104728903890,17484336321,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 95541006, 95541011, 134503721, 160586905],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3725204, 3725204, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4918133, 4150483, 4150482, 2895774, 2395265]⟩,
⟨47855,105634238121,18174128497,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 146945235, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 96307408, 96307412, 134408769, 161353307],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2251550, 2251550, 2995491, 4832594, 4832594, 4832594, 2622493, 4832594, 4832594, 4832594, 2477735, 5179099, 4964953, 4118077, 4118077, 2897859, 2382499]⟩,
⟨54277,105024387739,17709486451,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 95791209, 95791214, 133974180, 160837108],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2303486, 2303486, 3057543, 4923208, 4923208, 4923208, 2525503, 4923208, 4923208, 4923208, 2525503, 5277701, 5213836, 4139903, 4139903, 2907405, 2391097]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 103779137287252110 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 103779137287252110 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 103779137287252110 ≤ 106104181731719155 := by decide +kernel
end p_19_17_16_0_0_v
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

namespace p_19_19_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43223242494,0,221934271],
![0,0,0,0],
![1451007582143,112402522632,7707971030,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773739603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323339,0,221136810],
![0,0,0,0],
![0,291667441921,61475751710,1999312011],
![2896639050640,0,0,0],
![39000731335537,0,0,0],
![0,1143169819351,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136709987409,104866190211,17634369252,530235103]
  | some i => match i.val with
    | 1 => ![448961405522,132141405468,16819776918,402054099]
    | 3 => ![414257554518,122050107977,19103190152,437450698]
    | 4 => ![414257554518,132141405468,16819776918,437450698]
    | 5 => ![1065815785806,96833084130,16820000263,568159396]
    | 7 => ![1158822214549,96841355076,16825629843,519071383]
    | 9 => ![1046388546821,95278590559,17793027846,578551912]
    | 10 => ![1158419071238,96834243593,16819776918,519318930]
    | 12 => ![1003619468656,95278590559,17359052217,604478517]
    | 13 => ![1179812614552,97218107342,21035877268,509033580]
    | 15 => ![1660706721757,96833084130,16820000263,519309929]
    | 16 => ![2389974270011,128671203531,31408012409,273956488]
    | 17 => ![1380275887395,96833084130,16820000263,519309929]
    | 18 => ![1346332718582,97734850629,17443196283,499487064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981947,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164584035, 164584035, 126407285, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75223921, 63805705, 95541006, 95541011, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2328685, 2328685, 3090082, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325541, 6318346, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,122029615954,19099026393,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 170456466, 179906010, 138175194, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98077649, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2230868, 2116709, 2815129, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 4150483, 4043226, 2944211, 2395265]⟩,
⟨67524,132119283626,16815981947,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164584035, 164584035, 126407285, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75223921, 62949534, 95541006, 95541011, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2328685, 2328685, 3090082, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325541, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,96816664843,16816261723,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 95541254, 95541259, 133415305, 160587153],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5561016, 4150472, 4150472, 2919681, 2395261]⟩,
⟨53724,96824934454,16821886216,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164623311, 164623311, 126437451, 80422460, 80422460, 80422460, 151412750, 80422460, 80422460, 80422460, 151412750, 75241872, 74500551, 95547508, 95547513, 133692131, 160593407],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2328030, 2328030, 3089237, 4966031, 4966031, 4966031, 2548078, 4966031, 4966031, 4966031, 2548078, 5324299, 5378315, 4150208, 4150207, 2913600, 2395156]⟩,
⟨51492,95262422335,17789135125,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171114665, 171114665, 131423079, 83593646, 83593646, 83593646, 157383194, 83593646, 83593646, 83593646, 157383194, 78208779, 71726722, 95541006, 96622193, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2222916, 2222916, 2963441, 4777381, 4777381, 4777381, 2448629, 4777381, 4777381, 4777381, 2448629, 5119018, 5599178, 4150483, 4104767, 2920951, 2383198]⟩,
⟨54930,96817824119,16816036950,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164584035, 164584035, 126407285, 80403273, 80403273, 80403273, 151376626, 80403273, 80403273, 80403273, 151376626, 75223921, 74490605, 95541006, 95541011, 133690931, 160586905],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2328685, 2328685, 3090082, 4967180, 4967180, 4967180, 2548680, 4967180, 4967180, 4967180, 2548680, 5325541, 5379107, 4150483, 4150482, 2913627, 2395265]⟩,
⟨51440,95262422335,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168202638, 168202638, 129186522, 82171049, 82171049, 82171049, 154704847, 82171049, 82171049, 82171049, 154704847, 76877822, 70671579, 95541006, 96140090, 133230183, 161185985],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2268410, 2268410, 3012567, 4862010, 4862010, 4862010, 2493242, 4862010, 4862010, 4862010, 2493242, 5211107, 5683193, 4150483, 4125151, 2923747, 2385286]⟩,
⟨59598,97201625871,21031417797,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192874572, 192874572, 148135585, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154258, 75018400, 97705843, 100224666, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 1960038, 1960038, 2602666, 4336508, 4336508, 4336508, 2258672, 4336508, 4336508, 4336508, 2258672, 4516717, 5339761, 4058947, 3952443, 2912228, 2378672]⟩,
⟨49350,96816664843,16816273653,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86882427, 95541254, 95541259, 135185948, 160587153],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4581734, 4150472, 4150472, 2880788, 2395261]⟩,
⟨29424,128649642152,31402015524,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 155418386, 155418386, 202924353, 202924353, 201589919, 128224357, 128224357, 128224357, 202924353, 128224357, 128224357, 128224357, 202924353, 119964506, 104874020, 111747040, 111747045, 137356551, 164047255],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2481356, 2481356, 1838628, 1838628, 1854749, 3039194, 3039194, 3039194, 1838628, 3039194, 3039194, 3039194, 1838628, 3270516, 3762888, 3523856, 3523856, 2833111, 2337626]⟩,
⟨50208,96816664843,16816266331,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 99372188, 99372188, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 79963984, 95541254, 95541259, 134351269, 160587153],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3988489, 3988489, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4997575, 4150472, 4150472, 2899122, 2395261]⟩,
⟨47855,97718285700,17439371242,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 97488075, 97488075, 168767254, 168767254, 129620171, 82446878, 82446878, 82446878, 155224155, 82446878, 82446878, 82446878, 155224155, 77135883, 79126580, 96233561, 96233566, 134250240, 161279460],[3352255, 3352255, 3352255, 3352255, 3352255, 3352255, 4068155, 4068155, 2259005, 2259005, 3003042, 4845601, 4845601, 4845601, 2484592, 4845601, 4845601, 4845601, 2484592, 5193252, 5055515, 4121199, 4121199, 2901341, 2383729]⟩,
⟨54277,104848473518,17630464296,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 146945235, 170050047, 130605408, 83073554, 83073554, 83073554, 156404008, 83073554, 83073554, 83073554, 156404008, 77722190, 73955024, 96445935, 96445939, 133626316, 161491834],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4643012, 4643012, 2622493, 2237638, 2981401, 4808320, 4808320, 4808320, 2464939, 4808320, 4808320, 4808320, 2464939, 5152685, 5421752, 4112219, 4112219, 2915046, 2380191]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 100658634567790802 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 100658634567790802 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 100658634567790802 ≤ 102983679012257847 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111374007625,0,0,477140014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501920396199,58281140403,0,932769694],
![0,0,0,0],
![1524031499328,108817047728,6595911023,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9921878771,0,221136809],
![0,0,0,0],
![0,289908636453,61956543544,1974931365],
![2896639050640,0,0,0],
![39000731335537,0,0,0],
![0,1142881562224,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817496342633,86300762331,21274310213,577961150]
  | some i => match i.val with
    | 1 => ![448961405522,129351584189,17451045091,402054099]
    | 3 => ![414257555006,119467515763,19687567409,437450718]
    | 4 => ![414257555006,126823673137,18023049271,437450718]
    | 5 => ![763108821715,87470327750,17451045091,620698179]
    | 7 => ![833318422755,86665256402,18422681621,565527959]
    | 9 => ![749842192761,87470327750,17451045091,632562499]
    | 10 => ![822623064695,86395578893,18523108018,573931975]
    | 12 => ![725617752290,88546143033,17451045091,655306358]
    | 13 => ![850192918227,87217383114,23149551337,554621258]
    | 15 => ![1557981716016,85954925183,17781097663,592651074]
    | 16 => ![2173330942924,124541641641,32044718528,332400310]
    | 17 => ![1273463979457,85954925183,17781097663,592651074]
    | 18 => ![1200707697939,89612809399,19272289275,529611053]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129329912924,17447148166,140361184,2767113,103142248,3829079,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161357879, 161357879, 123929454, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73749383, 63805705, 95541006, 95541011, 132401847, 160586905],[5745530, 5745530, 5745530, 5745530, 5745530, 5745530, 6850887, 6850887, 2382423, 2382423, 3159475, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5438126, 6318346, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,119447440848,19683309269,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176365211, 176365211, 135455703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98025558, 132298554, 160586905],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2159485, 2159485, 2874863, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 4150483, 4045428, 2944211, 2395265]⟩,
⟨67524,126802410148,18019059963,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 165196096, 165196096, 126877362, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75503660, 62949534, 95541006, 96176449, 132298554, 160586905],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2318490, 2318490, 3076917, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5306186, 6406264, 4150483, 4123614, 2944211, 2395265]⟩,
⟨52162,87455420618,17447204633,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68808279, 95541006, 95541011, 133005385, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719223, 5719223, 2382423, 2382423, 3159475, 5076228, 5076228, 5076228, 2598106, 5076228, 5076228, 5076228, 2598106, 5438126, 5843290, 4150483, 4150482, 2928685, 2395265]⟩,
⟨53724,86650479294,18418680058,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 74116251, 74116251, 167877677, 167877677, 128936927, 82012290, 82012290, 82012290, 154405949, 82012290, 82012290, 82012290, 154405949, 76729290, 70540403, 96620395, 96620399, 133214357, 161213438],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 5408915, 5408915, 2273823, 2273823, 3019238, 4871454, 4871454, 4871454, 2498221, 4871454, 4871454, 4871454, 2498221, 5221384, 5693638, 4104843, 4104843, 2924095, 2384829]⟩,
⟨51492,87455420618,17447207603,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161357879, 161357879, 123929454, 78647616, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68480982, 95541006, 95541011, 132965898, 160586905],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5782063, 5782063, 2382423, 2382423, 3159475, 5088655, 5076228, 5076228, 2598106, 5076228, 5076228, 5076228, 2598106, 5438126, 5873005, 4150483, 4150482, 2929552, 2395265]⟩,
⟨54930,86380845341,18519092949,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 146945235, 168551550, 129454489, 82341494, 82341494, 82341494, 155025747, 82341494, 82341494, 82341494, 155025747, 77037287, 70276544, 96399547, 96731963, 133182524, 161191659],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5456185, 5456185, 2622493, 2262598, 3006681, 4851870, 4851870, 4851870, 2487897, 4851870, 4851870, 4851870, 2487897, 5200074, 5714647, 4114181, 4100125, 2924794, 2385191]⟩,
⟨51440,88531062148,17447200255,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 67883344, 95541006, 95541011, 132893796, 160586905],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5904143, 5904143, 2382423, 2382423, 3159475, 5076228, 5076228, 5076228, 2598106, 5076228, 5076228, 5076228, 2598106, 5438126, 5927265, 4150483, 4150482, 2931136, 2395265]⟩,
⟨59598,87202516834,23144750493,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199595537, 199595537, 153297551, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 97316812, 101871467, 133264583, 161247799],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5337373, 5337373, 1878843, 1878843, 2516683, 4589296, 4589296, 4589296, 2410893, 4589296, 4589296, 4589296, 2410893, 4589296, 5660490, 4075396, 3882812, 2922992, 2384256]⟩,
⟨49350,85940262799,17777215829,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 88418407, 95907661, 95907665, 135371257, 160953560],[3944055, 3944055, 3944055, 3944055, 3944055, 3944055, 3593705, 3593705, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4503373, 4134979, 4134979, 2876718, 2389157]⟩,
⟨29424,124520747217,32038618810,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 148497487, 148497487, 202924353, 250671240, 199140112, 126666119, 126666119, 126666119, 202924353, 126666119, 126666119, 126666119, 202924353, 118506645, 103599546, 111753081, 111753086, 137202791, 163942063],[1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2596637, 2596637, 1838628, 1445339, 1884345, 3082833, 3082833, 3082833, 1838628, 3082833, 3082833, 3082833, 1838628, 3311345, 3809743, 3523646, 3523646, 2836488, 2339378]⟩,
⟨50208,85940262799,17777208507,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 98547793, 98547793, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 81399134, 95907661, 95907665, 134524414, 160953560],[3944055, 3944055, 3944055, 3944055, 3944055, 3944055, 4023347, 4023347, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4907930, 4134979, 4134979, 2895319, 2389157]⟩,
⟨47855,89597556240,19268168822,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 94509255, 94509255, 173578645, 173578645, 133315506, 84797354, 84797354, 84797354, 159649433, 84797354, 84797354, 84797354, 159649433, 79334947, 79604184, 97564222, 97564226, 134307861, 161961541],[3404697, 3404697, 3404697, 3404697, 3404697, 3404697, 4195663, 4195663, 2193149, 2193149, 2921873, 4705773, 4705773, 4705773, 2410880, 4705773, 4705773, 4705773, 2410880, 5041098, 5022469, 4064935, 4064935, 2900076, 2372367]⟩,
⟨54277,86286044092,21269817379,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 73238000, 73238000, 187012445, 187012445, 143633218, 85769061, 85769061, 85769061, 157833740, 85769061, 85769061, 85769061, 157833740, 85474936, 70150059, 96293681, 99788266, 133167264, 161181220],[3878923, 3878923, 3878923, 3878923, 3878923, 3878923, 5478845, 5478845, 2030857, 2030857, 2695242, 4647967, 4647967, 4647967, 2441124, 4647967, 4647967, 4647967, 2441124, 4665464, 5724718, 4118657, 3970896, 2925129, 2385365]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 98120082863426031 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 98120082863426031 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 98120082863426031 ≤ 100445127307893076 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43525136645,0,221432255],
![0,0,0,0],
![1451007582143,112971049164,8413371080,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,749749974],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136809],
![0,0,0,0],
![0,338610435167,65531822271,1827848462],
![4227157149251,0,0,0],
![39369631213579,0,0,0],
![0,1069322419363,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1056633215777,98120773417,15720755794,573573739]
  | some i => match i.val with
    | 1 => ![448961405522,136998408804,15720755794,402054099]
    | 3 => ![414257554518,126546331121,18085804756,437450698]
    | 4 => ![414257554518,136998408804,15720755794,437450698]
    | 5 => ![1065815785806,95962688125,16114600351,568661411]
    | 7 => ![1158822214549,96841355076,16825629961,519071291]
    | 9 => ![1046388546821,94976731405,17793027740,579053928]
    | 10 => ![1158419071238,96834123262,16819776542,519274791]
    | 12 => ![1003619624609,94976928148,17359052214,604980533]
    | 13 => ![1179812598959,115696569472,17130401736,509535595]
    | 15 => ![1379186266339,95962688125,16114600351,543795653]
    | 16 => ![2027839940034,120634739128,27370355904,308636350]
    | 17 => ![1128724207187,95962688125,16114600351,543795653]
    | 18 => ![1091735755761,95637335497,16707064565,554795757]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136975502520,15717138324,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 161942793, 161942793, 124378703, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 74016727, 63805705, 99609600, 99609600, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2372680, 2372680, 3146894, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5416839, 6318346, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,126525112925,18081805313,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 177812553, 170456466, 136567333, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102236927, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2142000, 2230868, 2850446, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3978450, 3867359, 2833107, 2311701]⟩,
⟨67524,136975502520,15717138324,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 161942793, 161942793, 124378703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 74016727, 62949534, 99609600, 99609600, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2372680, 2372680, 3146894, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5416839, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,95946409414,16110975739,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 100047121, 100047121, 138473479, 166041181],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5561016, 3959950, 3959950, 2808577, 2304413]⟩,
⟨53724,96824934454,16821886334,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 169356629, 169356629, 130072835, 82734802, 82734802, 82734802, 155766234, 82734802, 82734802, 82734802, 155766234, 77405260, 74500551, 100837002, 100837002, 138750305, 166557054],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2249188, 2249188, 2993099, 4828472, 4828472, 4828472, 2475562, 4828472, 4828472, 4828472, 2475562, 5174614, 5378315, 3926552, 3926552, 2802497, 2295820]⟩,
⟨51492,94960611933,17789135019,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 175847984, 175847984, 135058463, 85905989, 85905989, 85905989, 161381144, 85905989, 85905989, 85905989, 161381144, 80372167, 71726722, 99609600, 99609600, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2165734, 2165734, 2883589, 4639821, 4639821, 4639821, 2382035, 4639821, 4639821, 4639821, 2382035, 4969332, 5599178, 3978450, 3978450, 2809847, 2299634]⟩,
⟨54930,96817703807,16816036574,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 169317353, 169317353, 130042669, 82715615, 82715615, 82715615, 155730110, 82715615, 82715615, 82715615, 155730110, 77387308, 74490605, 100830499, 100830499, 138749105, 166556233],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2249842, 2249842, 2993761, 4829614, 4829614, 4829614, 2476164, 4829614, 4829614, 4829614, 2476164, 5175856, 5379107, 3926827, 3926827, 2802523, 2295834]⟩,
⟨51440,94960808644,17355222235,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 172935956, 170456466, 132821906, 84483392, 84483392, 84483392, 159007131, 84483392, 84483392, 84483392, 159007131, 79041210, 70671579, 99609600, 99609600, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2200914, 2230868, 2932715, 4724450, 4724450, 4724450, 2421579, 4724450, 4724450, 4724450, 2421579, 5061422, 5683193, 3978450, 3978450, 2812643, 2301084]⟩,
⟨59598,115677103592,17126573029,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171401685, 171401685, 131643522, 83733862, 83733862, 83733862, 157647181, 83733862, 83733862, 83733862, 157647181, 78339963, 75018400, 101175572, 101175572, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2219449, 2219449, 2958598, 4769039, 4769039, 4769039, 2444232, 4769039, 4769039, 4769039, 2444232, 5109941, 5339761, 3912236, 3912236, 2801124, 2295108]⟩,
⟨49350,95946409414,16110987669,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99311705, 99311705, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 79937102, 100047121, 100047121, 139406200, 166041181],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3991046, 3991046, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4999435, 3959950, 3959950, 2788090, 2304413]⟩,
⟨29424,120614475698,27365011131,0,0,0,0,[183658275, 183658275, 183658275, 183658275, 183658275, 183658275, 135317082, 135317082, 202924353, 170456466, 184416642, 117301027, 117301027, 117301027, 170456466, 117301027, 117301027, 117301027, 202924353, 109744826, 95939887, 112551111, 112551111, 141336863, 168326607],[2071379, 2071379, 2071379, 2071379, 2071379, 2071379, 2877908, 2877908, 1838628, 2230868, 2062217, 3345109, 3345109, 3345109, 2230868, 3345109, 3345109, 3345109, 1838628, 3593490, 4133617, 3495892, 3495892, 2745682, 2266345]⟩,
⟨50208,95946409414,16110980347,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 73758009, 100047121, 100047121, 138660721, 166041181],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4669382, 4669382, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5437439, 3959950, 3959950, 2804464, 2304413]⟩,
⟨47855,95621109332,16703358414,0,0,0,0,[106365784, 106365784, 106365784, 106365784, 106365784, 106365784, 83355931, 83355931, 168561041, 168561041, 129461790, 82346138, 82346138, 82346138, 155034489, 82346138, 82346138, 82346138, 155034489, 77041632, 72845472, 100705288, 100705288, 138550628, 166420448],[3711007, 3711007, 3711007, 3711007, 3711007, 3711007, 4791522, 4791522, 2262440, 2262440, 3006521, 4851594, 4851594, 4851594, 2487751, 4851594, 4851594, 4851594, 2487751, 5199773, 5510099, 3932121, 3932121, 2806882, 2298096]⟩,
⟨47901,98104146159,15717193376,0,0,0,0,[102945824, 102945824, 102945824, 102945824, 102945824, 102945824, 81407473, 81407473, 161942793, 161942793, 124378703, 79112961, 79112961, 79112961, 148947335, 79112961, 79112961, 79112961, 148947335, 74016727, 71979469, 99609600, 99609600, 138446148, 165603660],[3837385, 3837385, 3837385, 3837385, 3837385, 3837385, 4907434, 4907434, 2372680, 2372680, 3146894, 5056457, 5056457, 5056457, 2589144, 5056457, 5056457, 5056457, 2589144, 5416839, 5579054, 3978450, 3978450, 2809177, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 101354452387602989 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 101354452387602989 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 101354452387602989 ≤ 103633474094336747 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28454216342,0,191702112],
![0,0,0,0],
![1383589140503,119257965872,7039793364,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825047307],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221136810],
![0,0,0,0],
![0,390604726305,69586329814,1660594695],
![5963871125021,0,0,0],
![39109023650308,0,0,0],
![0,997994324081,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713403953,491921327]
  | some i => match i.val with
    | 1 => ![448961405522,129187478584,17488177826,402054122]
    | 3 => ![414257554518,121970213782,19121271776,437450629]
    | 4 => ![414257554518,129187478584,17488177826,437450629]
    | 5 => ![1379896525519,104746923964,17488177929,524585427]
    | 7 => ![1510636588171,105741497675,18246188587,477003111]
    | 9 => ![1353830285048,104746535021,20651633140,535532923]
    | 10 => ![1509435478983,105722456682,18231681134,477409363]
    | 12 => ![1289366743477,105992922819,20342252679,562606809]
    | 13 => ![1519722013252,105885553567,19203985079,473930438]
    | 15 => ![1877101574408,104746923964,17488177929,498228272]
    | 16 => ![2859513452073,144858036750,34437318131,273956488]
    | 17 => ![1644438584982,104746923964,17488177929,498228272]
    | 18 => ![1612537011818,105652081741,18178072226,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129165833823,17484274904,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,121949734663,19117105097,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 170456466, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 106365448, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2169409, 2230868, 2888720, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3774113, 3711018, 2736602, 2239129]⟩,
⟨67524,129165833823,17484274904,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,104729226533,17484331473,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 104551248, 104551248, 143168014, 169960505],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5362342, 3774113, 3774113, 2705461, 2239129]⟩,
⟨53724,105723639613,18242215529,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 105393320, 105393320, 143557151, 170802577],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2243937, 2243937, 2987781, 4819311, 4819311, 4819311, 2470733, 4819311, 4819311, 4819311, 2470733, 5164644, 5138541, 3744827, 3744827, 2696913, 2226687]⟩,
⟨51492,104728837653,20647278733,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 104551248, 104551248, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2045352, 2045352, 2715482, 4395825, 4395825, 4395825, 2294662, 4395825, 4395825, 4395825, 2294662, 4698085, 5413546, 3774113, 3774113, 2707165, 2225783]⟩,
⟨54930,105704601696,18227713133,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 105377204, 105377204, 143553576, 170786461],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2622493, 2245559, 2989423, 4822140, 4822140, 4822140, 2472224, 4822140, 4822140, 4822140, 2472224, 5167723, 5140591, 3745388, 3745388, 2696992, 2226881]⟩,
⟨51440,105975024150,20337940891,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 107177613, 107177613, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2070431, 2070431, 2750504, 4494059, 4494059, 4494059, 2354264, 4494059, 4494059, 4494059, 2354264, 4754530, 5540177, 3682773, 3682773, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821473,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 106457334, 106457334, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2162704, 2162704, 2879357, 4632532, 4632532, 4632532, 2372270, 4632532, 4632532, 4632532, 2372270, 4962204, 5123032, 3707823, 3707823, 2696319, 2221702]⟩,
⟨49350,104729226533,17484343404,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 104551248, 104551248, 144647903, 169960505],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4576667, 3774113, 3774113, 2672955, 2239129]⟩,
⟨29424,144833861078,34430831991,0,0,0,0,[202924353, 202924353, 202924353, 231078418, 231078418, 231078418, 173403768, 173403768, 170456466, 170456466, 213758342, 135964272, 135964272, 135964272, 202924353, 135964272, 135964272, 135964272, 202924353, 127205838, 111204456, 123380005, 123380005, 147571969, 173943354],[1838628, 1838628, 1838628, 1606724, 1606724, 1606724, 2195262, 2195262, 2230868, 2230868, 1749389, 2863692, 2863692, 2863692, 1838628, 2863692, 2863692, 2863692, 1838628, 3067718, 3542726, 3174863, 3174863, 2612054, 2188743]⟩,
⟨50208,104729226533,17484336082,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 104551248, 104551248, 143955401, 169960505],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3725204, 3725204, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4918133, 3774113, 3774113, 2688166, 2239129]⟩,
⟨47855,105634238121,18174128497,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 105317650, 105317650, 143860449, 170726907],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2251550, 2251550, 2995491, 4832594, 4832594, 4832594, 2477735, 4832594, 4832594, 4832594, 2477735, 5179099, 4964953, 3747459, 3747459, 2690251, 2227601]⟩,
⟨54277,105024387739,17709486232,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 104801451, 104801451, 143425860, 170210708],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2303486, 2303486, 3057543, 4923208, 4923208, 4923208, 2525503, 4923208, 4923208, 4923208, 2525503, 5277701, 5213836, 3765411, 3765411, 2699797, 2234962]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 107447021970970862 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 107447021970970862 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 107447021970970862 ≤ 109772066415437907 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28689585679,0,191702112],
![0,0,0,0],
![1383589140503,119022596535,7039793364,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825047307],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323338,0,221408598],
![0,0,0,0],
![0,390840095642,70032780446,1644799115],
![5963871125021,0,0,0],
![39109023650308,0,0,0],
![0,995312407902,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426812499,107193470806,17041727199,531922406]
  | some i => match i.val with
    | 1 => ![448961405522,131160518769,17041727148,402054122]
    | 3 => ![414257554518,121734844445,19174529872,437450629]
    | 4 => ![414257554518,131160518769,17041727148,437450629]
    | 5 => ![1379896525519,104746733815,17488177929,524585427]
    | 7 => ![1510636588171,105741497675,18246188587,477003111]
    | 9 => ![1353830285048,104511165684,20651633140,535532923]
    | 10 => ![1509435478983,105722456682,18231681241,477409363]
    | 12 => ![1289366743477,105757553482,20342252679,562606809]
    | 13 => ![1519722013252,105885553567,19203985187,473930438]
    | 15 => ![1740650896201,104746733815,17488177929,498227860]
    | 16 => ![2579284516404,135174831757,31858730295,273956488]
    | 17 => ![1447879264131,104746733815,17488177929,498227860]
    | 18 => ![1416310167634,105041864714,18048452014,509292106]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896330,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 161589784, 161589784, 124107588, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73855389, 63805705, 104551248, 104551248, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2378560, 2378560, 3154487, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5429686, 6318346, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,121714403340,19170354591,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175901144, 175901144, 135099303, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 106920573, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2165092, 2165092, 2882692, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3774113, 3691712, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896330,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 161589784, 161589784, 124107588, 76965330, 76965330, 76965330, 115173298, 76965330, 76965330, 76965330, 141632958, 73855389, 62949534, 104551248, 104551248, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2378560, 2378560, 3154487, 5205053, 5205053, 5205053, 3404697, 5205053, 5205053, 5205053, 2739178, 5429686, 6406264, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,104729036415,17484331473,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 146945235, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 105047209, 105047209, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2622493, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5362342, 3756864, 3756864, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215529,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 105889281, 105889281, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2243937, 2243937, 2987781, 4819311, 4819311, 4819311, 2470733, 4819311, 4819311, 4819311, 2470733, 5164644, 5138541, 3727579, 3727579, 2696913, 2221926]⟩,
⟨51492,104493506330,20647278733,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 104551248, 104551248, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2230868, 2045352, 2715482, 4395825, 4395825, 4395825, 2294662, 4395825, 4395825, 4395825, 2294662, 4698085, 5413546, 3774113, 3774113, 2707165, 2225783]⟩,
⟨54930,105704601696,18227713240,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 105873165, 105873165, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2245559, 2245559, 2989423, 4822140, 4822140, 4822140, 2472224, 4822140, 4822140, 4822140, 2472224, 5167723, 5140591, 3728139, 3728139, 2696992, 2221955]⟩,
⟨51440,105739692827,20337940891,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 107177613, 107177613, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2070431, 2070431, 2750504, 4494059, 4494059, 4494059, 2354264, 4494059, 4494059, 4494059, 2354264, 4754530, 5540177, 3682773, 3682773, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821580,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 106953295, 106953295, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2230868, 2162704, 2879357, 4632532, 4632532, 4632532, 2372270, 4632532, 4632532, 4632532, 2372270, 4962204, 5123032, 3690574, 3690574, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343404,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 83601253, 105047209, 105047209, 144241769, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4776928, 3756864, 3756864, 2681875, 2230868]⟩,
⟨29424,135152219994,31852660616,0,0,0,0,[209045750, 209045750, 209045750, 202924353, 202924353, 202924353, 157848849, 157848849, 202924353, 170456466, 200469208, 127511512, 127511512, 127511512, 202924353, 127511512, 127511512, 127511512, 202924353, 119297580, 104290987, 121011419, 121011419, 146737891, 173372733],[1788206, 1788206, 1788206, 1838628, 1838628, 1838628, 2440872, 2440872, 1838628, 2230868, 1868288, 3059158, 3059158, 3059158, 1838628, 3059158, 3059158, 3059158, 1838628, 3289194, 3783165, 3241197, 3241197, 2627048, 2195637]⟩,
⟨50208,104729036415,17484336082,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 76378351, 105047209, 105047209, 143370359, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2622493, 5325494, 5245666, 3756864, 3756864, 2701016, 2230868]⟩,
⟨47855,105024119648,18044529220,0,0,0,0,[114789058, 114789058, 114789058, 114789058, 114789058, 114789058, 93294632, 93294632, 168345027, 168345027, 129295894, 82240617, 82240617, 82240617, 154835823, 82240617, 82240617, 82240617, 154835823, 76942908, 75599517, 105669616, 105669616, 143276396, 171004605],[3418060, 3418060, 3418060, 3418060, 3418060, 3418060, 4257026, 4257026, 2266038, 2266038, 3010165, 4857871, 4857871, 4857871, 2491060, 4857871, 4857871, 4857871, 2491060, 5206604, 5299554, 3735218, 3735218, 2703080, 2224246]⟩,
⟨47901,107175378240,17037951433,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 161589784, 161589784, 124107588, 78940514, 78940514, 78940514, 148622668, 78940514, 78940514, 78940514, 148622668, 73855389, 74270173, 104551248, 104551248, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2378560, 2378560, 3154487, 5068389, 5068389, 5068389, 2594552, 5068389, 5068389, 5068389, 2594552, 5429686, 5396659, 3774113, 3774113, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 106148259797682180 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 106148259797682180 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 106148259797682180 ≤ 108427281504415938 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![1304716539011,119177801727,6462375917,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793574911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9191310041,0,209264737],
![0,0,0,0],
![0,460904294145,77924035609,1412792413],
![8491626670454,0,0,0],
![38565976895637,0,0,0],
![0,909855543376,56864869151,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552429,421838665]
  | some i => match i.val with
    | 1 => ![448961405522,131271576504,17016597935,402054219]
    | 3 => ![414257554518,131271585389,17016597935,437450629]
    | 4 => ![414257554518,131271585389,17016597935,437450629]
    | 5 => ![1842096383947,119053464210,18230113507,521351037]
    | 7 => ![2031974061519,116470077459,20109216377,430059383]
    | 9 => ![1820982666114,118375299486,24541851397,483304043]
    | 10 => ![2029361336120,116433581030,20083358883,430627332]
    | 12 => ![1706374003294,117964216747,23414643156,516939214]
    | 13 => ![2017217062132,116264150074,19963174599,433266629]
    | 15 => ![2507107302510,115312972786,19289591234,448059404]
    | 16 => ![4272472563826,155157051219,45102556942,332400310]
    | 17 => ![2191078729639,115313275354,19289591215,448059404]
    | 18 => ![2477720722501,116386786779,20050222978,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012771176,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111504922, 112648236, 147760845, 175818840],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 3532277, 3492514, 2608908, 2166086]⟩,
⟨67524,131249604030,17012771176,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 112648236, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3544425, 3492514, 2610628, 2166086]⟩,
⟨67524,131249604030,17012771176,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 112648236, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 2445907, 2445907, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3544425, 3492514, 2610628, 2166086]⟩,
⟨52162,119033456168,18226147224,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 113996327, 113996327, 149508516, 177085148],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2310272, 2310272, 3066305, 4935047, 4935047, 4935047, 2531744, 4935047, 4935047, 4935047, 2531744, 5290583, 5113279, 3445630, 3445630, 2579797, 2150788]⟩,
⟨53724,116450486652,20104942426,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 170456466, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 116083818, 116083818, 150073671, 177471790],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2136130, 2230868, 2842248, 4569821, 4569821, 4569821, 2338571, 4569821, 4569821, 4569821, 2338571, 4902395, 4814115, 3379197, 3379197, 2570383, 2146117]⟩,
⟨51492,118355400972,24536868691,0,0,0,0,[120924051, 120924051, 120924051, 120924051, 120924051, 120924051, 102558010, 102558010, 208041952, 170456466, 159784783, 95086603, 95086603, 95086603, 170456466, 95086603, 95086603, 95086603, 174980044, 95086603, 77770827, 117202602, 121008021, 149445673, 177042155],[3243644, 3243644, 3243644, 3243644, 3243644, 3243644, 3853783, 3853783, 1796474, 2230868, 2408626, 4169696, 4169696, 4169696, 2230868, 4169696, 4169696, 4169696, 2176219, 4169696, 5149320, 3347865, 3241292, 2580844, 2151307]⟩,
⟨54930,116413996117,20079091823,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 116055093, 116055093, 150065894, 177466470],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2138226, 2138226, 2845175, 4574103, 4574103, 4574103, 2341229, 4574103, 4574103, 4574103, 2341229, 4907113, 4817950, 3380002, 3380002, 2570513, 2146181]⟩,
⟨51440,117944384626,23409835154,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 200478250, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 116049006, 119755808, 149104550, 176808781],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 1868179, 1868179, 2622493, 4341144, 4341144, 4341144, 2261485, 4341144, 4341144, 4341144, 2261485, 4341144, 5344955, 3380172, 3276361, 2586526, 2154127]⟩,
⟨59598,116244592526,19958888378,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 177318485, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 163089206, 81044282, 82612079, 115921580, 115921580, 150029748, 177441741],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2147969, 2230868, 2858780, 4597085, 4597085, 4597085, 2353584, 4597085, 4597085, 4597085, 2353584, 4929040, 4835773, 3383741, 3383741, 2571115, 2146480]⟩,
⟨49350,115293568861,19285465767,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94698049, 115173298, 115173298, 151487865, 178343903],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2230868, 2202572, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 4186125, 3404697, 3404697, 2546827, 2135581]⟩,
⟨29424,155131212180,45094348287,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 238634989, 238634989, 202924353, 170456466, 202924353, 169032737, 169032737, 169032737, 170456466, 169032737, 169032737, 169032737, 202924353, 158144125, 138250977, 141878113, 143848857, 156742325, 182034046],[1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1544481, 1544481, 1838628, 2230868, 1838628, 2254583, 2254583, 2254583, 2230868, 2254583, 2254583, 2254583, 1838628, 2435954, 2813464, 2733794, 2690506, 2459304, 2091001]⟩,
⟨50208,115293871379,19285458426,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86901379, 115173298, 115173298, 150547232, 177795770],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2202572, 2202572, 2935031, 4728440, 4728440, 4728440, 2422829, 4728440, 4728440, 4728440, 2422829, 5065762, 4580607, 3404697, 3404697, 2562495, 2142203]⟩,
⟨47855,116367209425,20045976883,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 170456466, 170456466, 136636510, 86909730, 86909730, 86909730, 146945235, 86909730, 86909730, 86909730, 163626438, 81311251, 93973061, 116018282, 116018282, 151400398, 178379450],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2230868, 2230868, 2848926, 4580110, 4580110, 4580110, 2622493, 4580110, 4580110, 4580110, 2344635, 4913158, 4222752, 3381033, 3381033, 2548284, 2135151]⟩,
⟨60285,116978888196,20479155765,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 146945235, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 116499667, 116499667, 150186255, 177548813],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2622493, 2105785, 2799873, 4507828, 4507828, 4507828, 2300089, 4507828, 4507828, 4507828, 2300089, 4834099, 4758601, 3367551, 3367551, 2568508, 2145186]⟩]  -- adjusted tangent
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 116917348622307712 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 116917348622307712 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 116917348622307712 ≤ 119309636405369502 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11455403749,0,228564036],
![0,0,0,0],
![1457113288087,135875219041,6145327695,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,819446829],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9921878771,0,221136809],
![0,0,0,0],
![0,337091666361,65288940543,1834055038],
![4418068941934,0,0,0],
![39369631213579,0,0,0],
![0,1072466478414,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,111580388025,25954738495,424329828]
  | some i => match i.val with
    | 1 => ![448961396626,125901647389,18231680903,402054099]
    | 3 => ![414257564013,119475725498,19685710607,437450639]
    | 4 => ![414257564013,125901647389,18231680903,437450639]
    | 5 => ![1379896529650,105722507796,18231680903,524585427]
    | 7 => ![1510636588171,105741497675,18246188929,477003111]
    | 9 => ![1353830300953,105722507796,20651633173,535532923]
    | 10 => ![1509435478983,105722507796,18231680903,477410044]
    | 12 => ![1289366743477,106338852851,20342252538,562606809]
    | 13 => ![1519722013252,105885591366,19203984832,473930438]
    | 15 => ![2381357911824,105722507796,18231680903,477410044]
    | 16 => ![4193923422185,139812672068,45853925821,332400310]
    | 17 => ![2381357911824,105722507796,18231680903,477410044]
    | 18 => ![2211407029246,115818013075,24696548412,361511568]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125880533314,18227657899,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 163572544, 163572544, 125630448, 72253512, 72253512, 72253512, 150446339, 72253512, 72253512, 72253512, 150446339, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2345533, 2345533, 3111838, 5557233, 5557233, 5557233, 2564176, 5557233, 5557233, 5557233, 2564176, 5557233, 6835641, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,119455649257,19681452767,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 170456466, 173329254, 133124003, 71206714, 71206714, 71206714, 159420103, 71206714, 71206714, 71206714, 159420103, 71206714, 58239593, 99609600, 101224878, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2230868, 2196162, 2926079, 5640583, 5640583, 5640583, 2414700, 5640583, 5640583, 5640583, 2414700, 5640583, 6936189, 3978450, 3910151, 2833107, 2311701]⟩,
⟨67524,125880533314,18227657899,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 163572544, 163572544, 125630448, 71206714, 71206714, 71206714, 150446339, 71206714, 71206714, 71206714, 150446339, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2345533, 2345533, 3111838, 5640583, 5640583, 5640583, 2564176, 5640583, 5640583, 5640583, 2564176, 5640583, 6936189, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,105704652801,18227714366,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 99609600, 99609600, 138774508, 165603660],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5737365, 3978450, 3978450, 2801965, 2311701]⟩,
⟨53724,105723639613,18242215871,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 163669892, 163669892, 125705215, 79956698, 79956698, 79956698, 150535875, 79956698, 79956698, 79956698, 150535875, 74806113, 73216677, 99625717, 99625717, 139163645, 165619777],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2343912, 2343912, 3109744, 4998079, 4998079, 4998079, 2562684, 4998079, 4998079, 4998079, 2562684, 5354450, 5480542, 3977769, 3977769, 2793417, 2311432]⟩,
⟨51492,105704652801,20647278766,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 146945235, 170456466, 138102030, 84788604, 84788604, 84788604, 165381444, 84788604, 84788604, 84788604, 165381444, 82183359, 69348149, 99609600, 99609600, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2622493, 2230868, 2816736, 4706294, 4706294, 4706294, 2315402, 4706294, 4706294, 4706294, 2315402, 4861277, 5794276, 3978450, 3978450, 2803669, 2296429]⟩,
⟨54930,105704652801,18227712902,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 73187045, 99609600, 99609600, 139160070, 165603660],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2622493, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5482902, 3978450, 3978450, 2793496, 2311701]⟩,
⟨51440,106320898312,20337940750,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 177734731, 177734731, 136507591, 82844142, 82844142, 82844142, 163472054, 82844142, 82844142, 82844142, 163472054, 81234521, 67757783, 101044055, 101044055, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2142940, 2142940, 2851758, 4821968, 4821968, 4821968, 2347207, 4821968, 4821968, 4821968, 2347207, 4917723, 5938664, 3917797, 3917797, 2807884, 2298615]⟩,
⟨59598,105867710032,19199821226,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 170096819, 170096819, 130641360, 83096410, 83096410, 83096410, 156447061, 83096410, 83096410, 83096410, 156447061, 77743574, 73440824, 99989159, 99989159, 139190687, 166683790],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2236859, 2236859, 2980611, 4806961, 4806961, 4806961, 2464222, 4806961, 4806961, 4806961, 2464222, 5151206, 5462695, 3962401, 3962401, 2792823, 2293709]⟩,
⟨49350,105704652801,18227726296,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 94698049, 99609600, 99609600, 141755273, 165603660],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3651818, 3651818, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4186125, 3978450, 3978450, 2736492, 2311701]⟩,
⟨29424,139789311260,45845595814,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 211429232, 250671240, 202924353, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 130295082, 130295082, 147150221, 172303726],[1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1768574, 1445339, 1838628, 1445339, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2230868, 2230868, 2413767, 2787887, 2988217, 2988217, 2619079, 2208551]⟩,
⟨50208,105704652801,18227718974,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 94698049, 99609600, 99609600, 141755273, 165603660],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3651818, 3651818, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4186125, 3978450, 3978450, 2736492, 2311701]⟩,
⟨47855,115798527581,24691551900,0,0,0,0,[158727005, 158727005, 158727005, 158727005, 158727005, 158727005, 152418427, 152418427, 206952574, 202924353, 158948099, 101101353, 101101353, 101101353, 190345255, 101101353, 101101353, 101101353, 170456466, 94588689, 90505226, 106791405, 106791405, 141249429, 168266790],[2426245, 2426245, 2426245, 2426245, 2426245, 2426245, 2531327, 2531327, 1805448, 1838628, 2422562, 3915374, 3915374, 3915374, 1990594, 3915374, 3915374, 3915374, 2230868, 4191650, 4397947, 3696204, 3696204, 2747603, 2267341]⟩,
⟨67749,111561586939,25949419007,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 170456466, 202924353, 165432369, 94822572, 94822572, 94822572, 170456466, 94822572, 94822572, 94822572, 170456466, 94822572, 77554878, 108189125, 108189125, 139687029, 167197899],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3374865, 3374865, 2230868, 1838628, 2314554, 4180860, 4180860, 4180860, 2230868, 4180860, 4180860, 4180860, 2230868, 4180860, 5164262, 3647594, 3647594, 2781921, 2285146]⟩]  -- adjusted tangent
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 111535220629115273 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 111535220629115273 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 111535220629115273 ≤ 114011047739619002 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12724629649,0,228564036],
![0,0,0,0],
![1457113288087,135581971538,6888830755,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798628543],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9921878772,0,227545111],
![0,0,0,0],
![0,337384913864,65903264521,1801676243],
![4418068941934,0,0,0],
![39369631213579,0,0,0],
![0,1068806739119,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,108113004151,16873853925,540725061]
  | some i => match i.val with
    | 1 => ![448961396626,131902416828,16873853872,402054099]
    | 3 => ![414257564013,121828871511,19153250463,437450639]
    | 4 => ![414257564013,131902416828,16873853872,437450639]
    | 5 => ![1379896529650,104746695404,17488177843,524585427]
    | 7 => ![1510636588171,105741497675,18246188558,477003111]
    | 9 => ![1353830300953,104453281895,20651633173,535532923]
    | 10 => ![1509435478983,105722456682,18231681172,477409363]
    | 12 => ![1289366743477,105069626950,20342252616,562606809]
    | 13 => ![1519722013252,105885553567,19203985117,473930438]
    | 15 => ![1740650898965,104746695404,17488177843,498227929]
    | 16 => ![2647847682093,132484521144,30883876154,332400310]
    | 17 => ![1447879254777,104746695404,17488177843,498227929]
    | 18 => ![1416113830722,105016354917,18053494691,509374668]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131880333584,16870050168,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 159450357, 159450357, 122464438, 72253512, 72253512, 72253512, 146654945, 72253512, 72253512, 72253512, 146654945, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2414196, 2414196, 3200504, 5557233, 5557233, 5557233, 2628870, 5557233, 5557233, 5557233, 2628870, 5557233, 6835641, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,121808415219,19149078619,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 146945235, 174745378, 134211645, 71206714, 71206714, 71206714, 160722587, 71206714, 71206714, 71206714, 160722587, 71206714, 58239593, 99609600, 102141776, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2622493, 2179054, 2902189, 5640583, 5640583, 5640583, 2393005, 5640583, 5640583, 5640583, 2393005, 5640583, 6936189, 3978450, 3871382, 2833107, 2311701]⟩,
⟨67524,131880333584,16870050168,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 159450357, 159450357, 122464438, 71206714, 71206714, 71206714, 146654945, 71206714, 71206714, 71206714, 146654945, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2414196, 2414196, 3200504, 5640583, 5640583, 5640583, 2628870, 5640583, 5640583, 5640583, 2628870, 5640583, 6936189, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,104728998010,17484331387,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 100292051, 100292051, 138774508, 166286111],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5737365, 3949594, 3949594, 2801965, 2300333]⟩,
⟨53724,105723639613,18242215500,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 168658886, 168658886, 129536968, 82393944, 82393944, 82393944, 155124518, 82393944, 82393944, 82393944, 155124518, 77086359, 73216677, 101134123, 101134123, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2260810, 2260810, 3004869, 4848750, 4848750, 4848750, 2486251, 4848750, 4848750, 4848750, 2486251, 5196679, 5480542, 3913989, 3913989, 2793417, 2291110]⟩,
⟨51492,104435631890,20647278766,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 170456466, 184799706, 141933783, 84788604, 84788604, 84788604, 169970086, 84788604, 84788604, 84788604, 169970086, 84463605, 69348149, 99609600, 99609600, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2230868, 2057589, 2732571, 4706294, 4706294, 4706294, 2238970, 4706294, 4706294, 4706294, 2238970, 4725628, 5794276, 3978450, 3978450, 2803669, 2296429]⟩,
⟨54930,105704601696,18227713171,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 168561538, 168561538, 129462201, 82346388, 82346388, 82346388, 155034981, 82346388, 82346388, 82346388, 146945235, 77041866, 73187045, 101118007, 101118007, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2262432, 2262432, 3006512, 4851579, 4851579, 4851579, 2487743, 4851579, 4851579, 4851579, 2622493, 5199757, 5482902, 3914670, 3914670, 2793496, 2291151]⟩,
⟨51440,105051877401,20337940828,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 182723725, 182723725, 140339345, 82844142, 82844142, 82844142, 168060697, 82844142, 82844142, 82844142, 168060697, 82844142, 67757783, 101044055, 101044055, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2082669, 2082669, 2767593, 4821968, 4821968, 4821968, 2270774, 4821968, 4821968, 4821968, 2270774, 4821968, 5938664, 3917797, 3917797, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821511,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 170456466, 175085813, 134473113, 85533656, 85533656, 85533656, 161035704, 85533656, 85533656, 85533656, 161035704, 80023820, 73440824, 102198137, 102198137, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2230868, 2174941, 2896446, 4661971, 4661971, 4661971, 2387789, 4661971, 4661971, 4661971, 2387789, 4993435, 5462695, 3868999, 3868999, 2792823, 2290802]⟩,
⟨49350,104728998010,17484343318,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 146945235, 74761620, 78891312, 100292051, 100292051, 139848263, 166286111],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656576, 3656576, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2622493, 5357528, 5071793, 3949594, 3949594, 2778380, 2300333]⟩,
⟨29424,132462343887,30877963920,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 182499545, 202924353, 170456466, 194667163, 123821019, 123821019, 123821019, 170456466, 123821019, 123821019, 123821019, 202924353, 115844818, 101272553, 115173298, 115173298, 142548457, 169155501],[1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2085377, 1838628, 2230868, 1938382, 3162512, 3162512, 3162512, 2230868, 3162512, 3162512, 3162512, 1838628, 3385891, 3908135, 3404697, 3404697, 2719069, 2252538]⟩,
⟨50208,104728998010,17484335996,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 146945235, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 71668409, 100292051, 100292051, 138976853, 166286111],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3970685, 3970685, 2622493, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5603821, 3949594, 3949594, 2797520, 2300333]⟩,
⟨47855,104998613972,18049571082,0,0,0,0,[114773135, 114773135, 114773135, 114773135, 114773135, 114773135, 97603846, 97603846, 167365887, 167365887, 128543892, 81762283, 81762283, 81762283, 153935278, 81762283, 81762283, 81762283, 146945235, 76495387, 70884728, 100920060, 100920060, 138882306, 166647360],[3418614, 3418614, 3418614, 3418614, 3418614, 3418614, 4063259, 4063259, 2282348, 2282348, 3030245, 4886327, 4886327, 4886327, 2506060, 4886327, 4886327, 4886327, 2622493, 5237568, 5666221, 3923040, 3923040, 2799597, 2294316]⟩,
⟨47901,108094763074,16870105273,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 146945235, 159450357, 122464438, 77895352, 77895352, 77895352, 146654945, 77895352, 77895352, 77895352, 146654945, 72877553, 69560231, 99609600, 99609600, 138722511, 165603660],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4226264, 4226264, 2622493, 2414196, 3200504, 5140704, 5140704, 5140704, 2628870, 5140704, 5140704, 5140704, 2628870, 5507545, 5775021, 3978450, 3978450, 2803107, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 103551602695705413 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 103551602695705413 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 103551602695705413 ≤ 105830624402439171 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12666751485,0,228564036],
![0,0,0,0],
![1457113288087,135639849703,6888830755,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798628543],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9921878772,0,222983359],
![0,0,0,0],
![0,390307121235,70183743055,1632781195],
![6154782917704,0,0,0],
![39109023650308,0,0,0],
![0,995312407902,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,107193470806,17041727242,531922482]
  | some i => match i.val with
    | 1 => ![448961396626,131160518769,17041727222,402054099]
    | 3 => ![414257564013,121142081942,19308653909,437450639]
    | 4 => ![414257564013,131160518769,17041727222,437450639]
    | 5 => ![1379896529650,104746733815,17488177887,524585427]
    | 7 => ![1510636588171,105741497675,18246188558,477003111]
    | 9 => ![1353830300953,104511165684,20651633173,535532923]
    | 10 => ![1509435478983,105722456682,18231681241,477409363]
    | 12 => ![1289366743477,105127534600,20342252616,562606809]
    | 13 => ![1519722013252,105885553567,19203985187,473930438]
    | 15 => ![1740650898965,104746733815,17488177887,498227773]
    | 16 => ![2652720079033,132484521144,30928711608,332400310]
    | 17 => ![1447879254777,104746733815,17488177887,498227773]
    | 18 => ![1416310150329,105041864714,18048452071,509292106]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896404,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 160576807, 160576807, 123329598, 72253512, 72253512, 72253512, 147691001, 72253512, 72253512, 72253512, 147691001, 72253512, 59095763, 104551248, 104551248, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2395433, 2395433, 3176275, 5557233, 5557233, 5557233, 2610071, 5557233, 5557233, 5557233, 2610071, 5557233, 6835641, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,121121736572,19304456967,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 170456466, 170456466, 135012541, 71206714, 71206714, 71206714, 161681685, 71206714, 71206714, 71206714, 161681685, 71206714, 58239593, 104551248, 107069571, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2230868, 2230868, 2884597, 5640583, 5640583, 5640583, 2377029, 5640583, 5640583, 5640583, 2377029, 5640583, 6936189, 3774113, 3686530, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896404,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 160576807, 160576807, 123329598, 71206714, 71206714, 71206714, 147691001, 71206714, 71206714, 71206714, 147691001, 71206714, 58239593, 104551248, 104551248, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2395433, 2395433, 3176275, 5640583, 5640583, 5640583, 2610071, 5640583, 5640583, 5640583, 2610071, 5640583, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,104729036415,17484331431,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 105047209, 105047209, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5737365, 3756864, 3756864, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215500,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 168658886, 168658886, 129536968, 82393944, 82393944, 82393944, 155124518, 82393944, 82393944, 82393944, 155124518, 77086359, 73216677, 105889281, 105889281, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2260810, 2260810, 3004869, 4848750, 4848750, 4848750, 2486251, 4848750, 4848750, 4848750, 2486251, 5196679, 5480542, 3727579, 3727579, 2696913, 2221926]⟩,
⟨51492,104493506330,20647278766,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 184799706, 184799706, 141933783, 84788604, 84788604, 84788604, 169970086, 84788604, 84788604, 84788604, 169970086, 84463605, 69348149, 104551248, 104551248, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2057589, 2057589, 2732571, 4706294, 4706294, 4706294, 2238970, 4706294, 4706294, 4706294, 2238970, 4725628, 5794276, 3774113, 3774113, 2707165, 2225783]⟩,
⟨54930,105704601696,18227713240,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 168561538, 168561538, 129462201, 82346388, 82346388, 82346388, 155034981, 82346388, 82346388, 82346388, 155034981, 77041866, 73187045, 105873165, 105873165, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2262432, 2262432, 3006512, 4851579, 4851579, 4851579, 2487743, 4851579, 4851579, 4851579, 2487743, 5199757, 5482902, 3728139, 3728139, 2696992, 2221955]⟩,
⟨51440,105109775698,20337940828,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 182723725, 182723725, 140339345, 82844142, 82844142, 82844142, 168060697, 82844142, 82844142, 82844142, 146945235, 82844142, 67757783, 105850063, 105850063, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2082669, 2082669, 2767593, 4821968, 4821968, 4821968, 2270774, 4821968, 4821968, 4821968, 2622493, 4821968, 5938664, 3728943, 3728943, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821580,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 175085813, 170456466, 134473113, 85533656, 85533656, 85533656, 161035704, 85533656, 85533656, 85533656, 161035704, 80023820, 73440824, 106953295, 106953295, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2174941, 2230868, 2896446, 4661971, 4661971, 4661971, 2387789, 4661971, 4661971, 4661971, 2387789, 4993435, 5462695, 3690574, 3690574, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343362,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 78891312, 105047209, 105047209, 144241769, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656576, 3656576, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5071793, 3756864, 3756864, 2681875, 2230868]⟩,
⟨29424,132462343887,30922792134,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 182835375, 202924353, 250671240, 194898228, 123967992, 123967992, 123967992, 202924353, 123967992, 123967992, 123967992, 202924353, 115982324, 101392762, 119978264, 119978264, 146956466, 173522267],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2081320, 1838628, 1445339, 1935590, 3158396, 3158396, 3158396, 1838628, 3158396, 3158396, 3158396, 1838628, 3382040, 3903053, 3270131, 3270131, 2622306, 2193830]⟩,
⟨50208,104729036415,17484336040,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 71668409, 105047209, 105047209, 143370359, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3970685, 3970685, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5603821, 3756864, 3756864, 2701016, 2230868]⟩,
⟨47855,105024119648,18044529277,0,0,0,0,[114789058, 114789058, 114789058, 114789058, 114789058, 114789058, 97617387, 97617387, 167332050, 167332050, 128517904, 81745753, 81745753, 81745753, 153904156, 81745753, 81745753, 81745753, 153904156, 76479922, 70889575, 105669616, 105669616, 143276396, 171004605],[3418060, 3418060, 3418060, 3418060, 3418060, 3418060, 4062687, 4062687, 2282911, 2282911, 3030973, 4887310, 4887310, 4887310, 2506579, 4887310, 4887310, 4887310, 2506579, 5238638, 5665835, 3735218, 3735218, 2703080, 2224246]⟩,
⟨47901,107175378240,17037951476,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 160576807, 160576807, 123329598, 78445650, 78445650, 78445650, 147691001, 78445650, 78445650, 78445650, 147691001, 73392403, 69560231, 104551248, 104551248, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4226264, 4226264, 2395433, 2395433, 3176275, 5102629, 5102629, 5102629, 2610071, 5102629, 5102629, 5102629, 2610071, 5466550, 5775021, 3774113, 3774113, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 105271860297715972 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 105271860297715972 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 105271860297715972 ≤ 107550882004449730 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4451927477,0,277268923],
![0,0,0,0],
![1594560856724,183880280653,5389463048,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2729179557],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,322019054956,68902845232,0],
![4696343373905,0,0,0],
![39369631213579,0,0,0],
![0,1068810683138,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![822328316906,94264449816,15373640900,574164274]
  | some i => match i.val with
    | 1 => ![448961393314,138532445610,15373640861,402054099]
    | 3 => ![414257573091,127966419046,17764473691,437450729]
    | 4 => ![414257573091,138532445610,15373640861,437450729]
    | 5 => ![763108762300,97106101825,15373640900,620698179]
    | 7 => ![833318381983,99698070033,15577921763,565528014]
    | 9 => ![749842133879,95009268122,15373640900,632562499]
    | 10 => ![822623052805,90008386476,17707844672,573931944]
    | 12 => ![725617692875,95123509067,16077509773,655306358]
    | 13 => ![850192850270,118713198066,16492830089,554621258]
    | 15 => ![944454747332,91159143033,17555366107,496346285]
    | 16 => ![1612226522030,108335626310,24118507597,353790393]
    | 17 => ![860094997482,90008386476,15987302817,548221286]
    | 18 => ![833318381983,90436140498,15925616204,565527622]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138509291568,15370079452,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 139322843, 139322843, 107005681, 63859711, 63859711, 63859711, 128142606, 63859711, 63859711, 63859711, 128142606, 63678154, 52230518, 99609600, 99609600, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 2789921, 2789921, 3688752, 6312800, 6312800, 6312800, 3041483, 6312800, 6312800, 6312800, 3041483, 6331444, 7758929, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,127944971495,17760526144,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 155365615, 155365615, 119327192, 62812913, 62812913, 62812913, 142897996, 62812913, 62812913, 62812913, 142897996, 62812913, 51374348, 99609600, 102265570, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 2482235, 2482235, 3288365, 6420293, 6420293, 6420293, 2711392, 6420293, 6420293, 6420293, 2711392, 6420293, 7893861, 3978450, 3866148, 2833107, 2311701]⟩,
⟨67524,138509291568,15370079452,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 139322843, 139322843, 107005681, 62812913, 62812913, 62812913, 128142606, 62812913, 62812913, 62812913, 128142606, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 2789921, 2789921, 3688752, 6420293, 6420293, 6420293, 3041483, 6420293, 6420293, 6420293, 3041483, 6420293, 7893861, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,97089638444,15370135958,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 58165529, 99609600, 99609600, 138176053, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 2789921, 2789921, 3688752, 5910994, 5910994, 5910994, 3041483, 5910994, 5910994, 5910994, 3041483, 6331444, 6945719, 3978450, 3978450, 2815110, 2311701]⟩,
⟨53724,99681188030,15574379649,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 140693592, 140693592, 108058473, 68732196, 68732196, 68732196, 129403357, 68732196, 68732196, 68732196, 129403357, 64304662, 59897653, 99836535, 99836535, 138385026, 165830595],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 4492489, 4492489, 2759812, 2759812, 3652138, 5850198, 5850198, 5850198, 3007804, 5850198, 5850198, 5850198, 3007804, 6267109, 6743170, 3968855, 3968855, 2810520, 2307921]⟩,
⟨51492,94993143395,15370138928,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 57838232, 99609600, 99609600, 138136566, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 2789921, 2789921, 3688752, 5910994, 5910994, 5910994, 3041483, 5910994, 5910994, 5910994, 3041483, 6331444, 6987836, 3978450, 3978450, 2815977, 2311701]⟩,
⟨54930,89993069428,17703961275,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 154985628, 154985628, 119035346, 72911335, 72911335, 72911335, 142548501, 72911335, 72911335, 72911335, 142548501, 70836912, 59633793, 100291315, 100291315, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 2488565, 2488565, 3296538, 5504855, 5504855, 5504855, 2719068, 5504855, 5504855, 5504855, 2719068, 5670028, 6773597, 3949625, 3949625, 2811219, 2300346]⟩,
⟨51440,95107365889,16073886772,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 144045887, 144045887, 110633174, 69985287, 69985287, 69985287, 132486640, 69985287, 69985287, 69985287, 132486640, 65836846, 57240594, 100391526, 100391526, 138064464, 166087846],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 2686178, 2686178, 3562594, 5737838, 5737838, 5737838, 2940079, 5737838, 5737838, 5737838, 2940079, 6113065, 7064739, 3945388, 3945388, 2817561, 2303636]⟩,
⟨59598,118693244979,16489104354,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 146832735, 146832735, 112773588, 71731319, 71731319, 71731319, 135049853, 71731319, 71731319, 71731319, 135049853, 67110590, 60313959, 100852904, 100852904, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 2624964, 2624964, 3488155, 5598812, 5598812, 5598812, 2883778, 5598812, 5598812, 5598812, 2883778, 5997423, 6695162, 3925880, 3925880, 2809417, 2299410]⟩,
⟨49350,91143640130,17551520731,0,0,0,0,[117798540, 117798540, 117798540, 117798540, 117798540, 117798540, 94698049, 94698049, 153962479, 153962479, 118249525, 75214374, 75214374, 75214374, 141607456, 75214374, 75214374, 75214374, 141607456, 70369276, 62639474, 102033273, 102033273, 138715814, 166533457],[3331175, 3331175, 3331175, 3331175, 3331175, 3331175, 4186125, 4186125, 2505607, 2505607, 3318545, 5326202, 5326202, 5326202, 2739739, 5326202, 5326202, 5326202, 2739739, 5707263, 6438103, 3875970, 3875970, 2803254, 2296213]⟩,
⟨29424,108317349277,24113688021,0,0,0,0,[161838001, 161838001, 161838001, 161838001, 161838001, 161838001, 148850992, 148850992, 198001939, 170456466, 152073647, 96728733, 96728733, 96728733, 182112886, 96728733, 96728733, 96728733, 146945235, 90497741, 79113917, 109324250, 109324250, 140703380, 167893220],[2374425, 2374425, 2374425, 2374425, 2374425, 2374425, 2590749, 2590749, 1898095, 2230868, 2537070, 4100262, 4100262, 4100262, 2090048, 4100262, 4100262, 4100262, 2622493, 4398325, 5056391, 3608117, 3608117, 2759597, 2273564]⟩,
⟨50208,89993069428,15983703372,0,0,0,0,[107276649, 107276649, 107276649, 107276649, 107276649, 107276649, 80404006, 80404006, 143440587, 143440587, 110168279, 70074171, 70074171, 70074171, 131929914, 70074171, 70074171, 70074171, 131929914, 65560191, 60558255, 100291315, 100291315, 138464724, 166285375],[3679328, 3679328, 3679328, 3679328, 3679328, 3679328, 4967129, 4967129, 2699474, 2699474, 3578763, 5730761, 5730761, 5730761, 2952308, 5730761, 5730761, 5730761, 2952308, 6138183, 6666991, 3949625, 3949625, 2808769, 2300346]⟩,
⟨47855,90420754365,15922036263,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 143026663, 143026663, 109850368, 69871959, 69871959, 69871959, 131549206, 69871959, 69871959, 69871959, 131549206, 65371004, 59897653, 100222788, 100222788, 138385026, 166216848],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 4492489, 4492489, 2708565, 2708565, 3589819, 5746862, 5746862, 5746862, 2960670, 5746862, 5746862, 5746862, 2960670, 6157610, 6743170, 3952523, 3952523, 2810520, 2301487]⟩,
⟨47901,94248445382,15370134543,0,0,0,0,[102566132, 102566132, 102566132, 102566132, 102566132, 102566132, 87464905, 87464905, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 59626520, 99609600, 99609600, 138352315, 165603660],[3853439, 3853439, 3853439, 3853439, 3853439, 3853439, 4551543, 4551543, 2789921, 2789921, 3688752, 5910994, 5910994, 5910994, 3041483, 5910994, 5910994, 5910994, 3041483, 6331444, 6774436, 3978450, 3978450, 2811238, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 96670100943705801 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 96670100943705801 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 96670100943705801 ≤ 98949122650439559 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,24334527000,0,293818893],
![0,0,0,0],
![1558354328541,132756077783,8262408472,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,687806497],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9921878771,0,224698887],
![0,0,0,0],
![0,390307121236,70183743055,1631065667],
![6154782917704,0,0,0],
![39109023650308,0,0,0],
![0,995312407901,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112353924,98409467211,15668149525,575774143]
  | some i => match i.val with
    | 1 => ![448961391997,137230896624,15668149505,402054099]
    | 3 => ![414257564013,126761549651,18037106112,437450760]
    | 4 => ![414257564013,137230896624,15668149505,437450760]
    | 5 => ![1065815782767,95962730220,16114600170,566135063]
    | 7 => ![1158822202278,96841355076,16825629854,519071615]
    | 9 => ![1046388546821,95727162089,17793027705,578059888]
    | 10 => ![1158419082412,96834123262,16819776855,519275054]
    | 12 => ![1003619624609,96934416309,17359052089,604312031]
    | 13 => ![1179812615932,115696569472,17130401797,508473877]
    | 15 => ![1379186266899,95962730220,16114600170,543794962]
    | 16 => ![2101275587809,118031627424,26440337243,319869683]
    | 17 => ![1128724207187,95962730220,16114600170,543794962]
    | 18 => ![1095587368314,96222774232,16608205576,550996583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137207952792,15664540531,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 160576821, 160576821, 123329598, 72253512, 72253512, 72253512, 147691001, 72253512, 72253512, 72253512, 147691001, 72253512, 59095763, 104551248, 104551248, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2395433, 2395433, 3176275, 5557233, 5557233, 5557233, 2610071, 5557233, 5557233, 5557233, 2610071, 5557233, 6835641, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,126740296695,18033114533,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 176472802, 176472802, 135538367, 71206714, 71206714, 71206714, 162311378, 71206714, 71206714, 71206714, 162311378, 71206714, 58239593, 104551248, 107182916, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2158185, 2158185, 2873047, 5640583, 5640583, 5640583, 2366540, 5640583, 5640583, 5640583, 2366540, 5640583, 6936189, 3774113, 3682588, 2736602, 2239129]⟩,
⟨67524,137207952792,15664540531,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 160576821, 160576821, 123329598, 71206714, 71206714, 71206714, 147691001, 71206714, 71206714, 71206714, 147691001, 71206714, 58239593, 104551248, 104551248, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2395433, 2395433, 3176275, 5640583, 5640583, 5640583, 2610071, 5640583, 5640583, 5640583, 2610071, 5640583, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,95946451502,16110975558,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 67496069, 105047209, 105047209, 142866985, 170456466],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5962425, 3756864, 3756864, 2712073, 2230868]⟩,
⟨53724,96824934454,16821886227,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 168343652, 168343652, 129294845, 82239938, 82239938, 82239938, 154834567, 82239938, 82239938, 82239938, 154834567, 76942273, 69790609, 105837090, 105837090, 143143811, 170913899],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2266061, 2266061, 3010188, 4857911, 4857911, 4857911, 2491081, 4857911, 4857911, 4857911, 2491081, 5206648, 5754105, 3729394, 3729394, 2705992, 2225342]⟩,
⟨51492,95710921416,17789134984,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 174835007, 174835007, 134280473, 81938155, 81938155, 81938155, 160805011, 81938155, 81938155, 81938155, 160805011, 79909181, 67016781, 104551248, 104551248, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2177971, 2177971, 2900677, 4875864, 4875864, 4875864, 2391632, 4875864, 4875864, 4875864, 2391632, 5001366, 6005939, 3774113, 3774113, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036887,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 168304376, 168304376, 129264679, 82220751, 82220751, 82220751, 154798443, 82220751, 82220751, 82220751, 154798443, 76924322, 69780664, 105830588, 105830588, 143142611, 170913078],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2266715, 2266715, 3010850, 4859053, 4859053, 4859053, 2491683, 4859053, 4859053, 4859053, 2491683, 5207890, 5755008, 3729620, 3729620, 2706019, 2225352]⟩,
⟨51440,96917980656,17355222110,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 171922979, 171922979, 132043915, 80648082, 80648082, 80648082, 158126664, 80648082, 80648082, 80648082, 158126664, 78578223, 65961638, 106429667, 106429667, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2213151, 2213151, 2949804, 4952609, 4952609, 4952609, 2436245, 4952609, 4952609, 4952609, 2436245, 5093456, 6101735, 3708785, 3708785, 2716139, 2229160]⟩,
⟨59598,115677103592,17126573090,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 170388708, 170388708, 130865532, 83238998, 83238998, 83238998, 156715514, 83238998, 83238998, 83238998, 156715514, 77876977, 70308459, 106175660, 106175660, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2231997, 2231997, 2975687, 4798478, 4798478, 4798478, 2459750, 4798478, 4798478, 4798478, 2459750, 5141975, 5712106, 3717619, 3717619, 2704620, 2224825]⟩,
⟨49350,95946451502,16110987488,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 75227161, 105047209, 105047209, 143799706, 170456466],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5325317, 3756864, 3756864, 2691585, 2230868]⟩,
⟨29424,118011784416,26435142674,0,0,0,0,[177417739, 177417739, 177417739, 177417739, 177417739, 177417739, 152526656, 152526656, 202924353, 202924353, 178845663, 113757508, 113757508, 113757508, 214173202, 113757508, 113757508, 113757508, 202924353, 106429570, 93041661, 116518044, 116518044, 145948944, 172832987],[2146770, 2146770, 2146770, 2146770, 2146770, 2146770, 2529524, 2529524, 1838628, 1838628, 2129519, 3453936, 3453936, 3453936, 1745972, 3453936, 3453936, 3453936, 1838628, 3708788, 4269806, 3367037, 3367037, 2644377, 2202158]⟩,
⟨50208,95946451502,16110980166,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69048067, 105047209, 105047209, 143054227, 170456466],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 5821520, 3756864, 3756864, 2707960, 2230868]⟩,
⟨47855,96206453515,16604515392,0,0,0,0,[106741033, 106741033, 106741033, 106741033, 106741033, 106741033, 83210854, 83210854, 166884708, 166884708, 128174315, 81527208, 81527208, 81527208, 153492699, 81527208, 81527208, 81527208, 153492699, 76275455, 68230551, 105595554, 105595554, 142955597, 170785136],[3697956, 3697956, 3697956, 3697956, 3697956, 3697956, 4800153, 4800153, 2290363, 2290363, 3040595, 4900311, 4900311, 4900311, 2513432, 4900311, 4900311, 4900311, 2513432, 5252785, 5895742, 3737794, 3737794, 2710126, 2226897]⟩,
⟨47901,98392793327,15664595602,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 160576821, 160576821, 123329598, 78445650, 78445650, 78445650, 147691001, 78445650, 78445650, 78445650, 147691001, 73392403, 67108653, 104551248, 104551248, 142820245, 169960505],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4989785, 4989785, 2395433, 2395433, 3176275, 5102629, 5102629, 5102629, 2610071, 5102629, 5102629, 5102629, 2610071, 5466550, 5997598, 3774113, 3774113, 2713099, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 102219958506330792 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 102219958506330792 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 102219958506330792 ≤ 104498980213064550 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

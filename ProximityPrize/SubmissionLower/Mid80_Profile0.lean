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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13540710738,0,200503988],
![0,0,0,0],
![1304465680226,118570869440,6663675857,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,771052775],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9058483296,0,207259953],
![0,0,0,0],
![0,461661135699,76912895806,1454127318],
![8489993979304,0,0,0],
![38558561787600,0,0,0],
![0,910445336735,57850092993,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083925097,24482944767,389738202]
  | some i => match i.val with
    | 1 => ![448875083390,132141451303,16810783381,401976915]
    | 3 => ![414177904920,132141460188,16810783381,437366520]
    | 4 => ![414177904920,132141460188,16810783381,437366520]
    | 5 => ![1841742202754,119925670558,18226608313,531573418]
    | 7 => ![2031583372408,116447683673,20105350167,429977072]
    | 9 => ![1828916420980,118246402645,24416062879,480915623]
    | 10 => ![2028971149360,116411194261,20079497265,430700672]
    | 12 => ![1706045917540,117941535682,23207598867,516839821]
    | 13 => ![2016829210360,116241795882,19959336187,434879372]
    | 15 => ![2506625278360,116185962667,19285882391,458296472]
    | 16 => ![4318842030040,140107382850,45325579724,332336399]
    | 17 => ![2047859199880,116185962667,19285882391,458296472]
    | 18 => ![2535952708360,120044617800,23048007267,381525322]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132140671300,16809704962,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111504922, 111541394, 147760845, 175818840],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 3531601, 3530332, 2608408, 2165671]⟩,
⟨67524,132140680185,16809704962,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111541394, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3543747, 3530332, 2610129, 2165671]⟩,
⟨67524,132140680185,16809704962,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111541394, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3543747, 3530332, 2610129, 2165671]⟩,
⟨52162,119924890555,18225586359,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 167048785, 167048785, 128300340, 81607379, 81607379, 81607379, 153643617, 81607379, 81607379, 81607379, 153643617, 76350462, 78291719, 113114533, 113114533, 149508516, 177085148],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2287192, 2287192, 3036485, 4894605, 4894605, 4894605, 2510438, 4894605, 4894605, 4894605, 2510438, 5246591, 5112301, 3475632, 3475632, 2579303, 2150376]⟩,
⟨53724,116446903670,20104324035,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 179657789, 170456466, 137984575, 87767188, 87767188, 87767188, 165240787, 87767188, 87767188, 87767188, 165240787, 82113473, 82976148, 115202024, 115202024, 150073671, 177471790],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2119302, 2230441, 2818776, 4535404, 4535404, 4535404, 2317302, 4535404, 4535404, 4535404, 2317302, 4864503, 4813194, 3403241, 3403241, 2569891, 2145706]⟩,
⟨51492,118245622642,24415043895,0,0,0,0,[121474246, 121474246, 121474246, 121474246, 121474246, 121474246, 103017910, 103017910, 170456466, 202924353, 160204745, 95336519, 95336519, 95336519, 175439944, 95336519, 95336519, 95336519, 175439944, 95336519, 77975232, 117285998, 119348452, 149470334, 177059026],[3227617, 3227617, 3227617, 3227617, 3227617, 3227617, 3833603, 3833603, 2230441, 1838276, 2401171, 4158333, 4158333, 4158333, 2170248, 4158333, 4158333, 4158333, 2170248, 4158333, 5134194, 3344889, 3287140, 2579939, 2150692]⟩,
⟨54930,116410414258,20078473847,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179484281, 170456466, 137851314, 87682425, 87682425, 87682425, 165081203, 87682425, 87682425, 87682425, 165081203, 82034170, 82911687, 115173298, 115173298, 150065894, 177466470],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2121398, 2230441, 2821703, 4539685, 4539685, 4539685, 2319959, 4539685, 4539685, 4539685, 2319959, 4869220, 4817028, 3404045, 3404045, 2570021, 2145770]⟩,
⟨51440,117940755679,23206572535,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 146945235, 153975548, 91629574, 91629574, 91629574, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 116049006, 118648967, 149104550, 176808781],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2230441, 2621991, 2504910, 4340314, 4340314, 4340314, 2621991, 4340314, 4340314, 4340314, 2261052, 4340314, 5343932, 3379525, 3306726, 2586031, 2153714]⟩,
⟨59598,116241015879,19958274199,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178677831, 178677831, 137231927, 87288454, 87288454, 87288454, 164339468, 87288454, 87288454, 87288454, 129133695, 81665578, 82612079, 115039786, 115039786, 150029748, 177441741],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2131139, 2131139, 2835305, 4559585, 4559585, 4559585, 2332312, 4559585, 4559585, 4559585, 3013150, 4891143, 4834848, 3408688, 3408688, 2570623, 2146069]⟩,
⟨49350,116185182664,19284872367,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 174158007, 170456466, 133760515, 85080409, 85080409, 85080409, 160182346, 85080409, 85080409, 85080409, 160182346, 79599769, 94698049, 114291504, 114291504, 151487865, 178439289],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2185732, 2230441, 2911541, 4688037, 4688037, 4688037, 2401544, 4688037, 4688037, 4688037, 2401544, 5021813, 4185324, 3434707, 3434707, 2546339, 2134020]⟩,
⟨29424,140106602847,45324655494,0,0,0,0,[209274882, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 142353206, 143224501, 156882812, 182130158],[1785977, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2413305, 2787353, 2722837, 2703702, 2456493, 2089440]⟩,
⟨50208,116185182664,19284865045,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 174158007, 174158007, 133760515, 85080409, 85080409, 85080409, 160182346, 85080409, 85080409, 85080409, 160182346, 79599769, 83377760, 114291504, 114291504, 150122124, 177504938],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2185732, 2185732, 2911541, 4688037, 4688037, 4688037, 2401544, 4688037, 4688037, 4688037, 2401544, 5021813, 4789307, 3434707, 3434707, 2569084, 2145306]⟩,
⟨47855,120043837797,23046999462,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170456466, 170456466, 153152911, 97415244, 97415244, 97415244, 183405338, 97415244, 97415244, 97415244, 183405338, 91140029, 95421719, 118471643, 118471643, 151575172, 178499019],[2560568, 2560568, 2560568, 2560568, 2560568, 2560568, 2724630, 2724630, 2230441, 2230441, 2518610, 4070455, 4070455, 4070455, 2074037, 4070455, 4070455, 4070455, 2074037, 4365041, 4154731, 3311691, 3311691, 2544885, 2133299]⟩,
⟨67749,119083145094,24481817196,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 209037619, 160549496, 102119957, 102119957, 102119957, 170456466, 102119957, 102119957, 102119957, 192262977, 95541678, 87578684, 120066018, 120066018, 150628946, 177851673],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 1838276, 1787931, 2395429, 3871564, 3871564, 3871564, 2230441, 3871564, 3871564, 3871564, 1967050, 4149660, 4544925, 3267048, 3267048, 2560644, 2141118]⟩]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 120596729770101024 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 120596729770101024 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 120596729770101024 ≤ 123071938078527646 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![719701465236,88593175143,4574145480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964751782],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,489958023656,74644973378,1408327231],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,911726717258,60790153621,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,109775141798,26297445356,424248241]
  | some i => match i.val with
    | 1 => ![448875076696,125877440188,18228175428,401976818]
    | 3 => ![414177910152,120910976897,19351967959,437366520]
    | 4 => ![414177910152,125877440188,18228175421,437366520]
    | 5 => ![1379631211824,105702239805,18228175468,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476912204]
    | 9 => ![1353569994768,103690620202,20647662472,535429955]
    | 10 => ![1509145258740,105702239805,18228175468,477318104]
    | 12 => ![1289118834180,104936716643,20338341472,562498636]
    | 13 => ![1519429815210,105865194875,19200292506,474050204]
    | 15 => ![3228059543910,105702239805,18228175468,477318104]
    | 16 => ![3683426647520,153439426213,49073435682,273903814]
    | 17 => ![2853646612084,105702239805,18228175468,477318104]
    | 18 => ![2447129891520,117455651395,24387393100,349167290]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097009,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 108274660, 147760845, 175818840],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2520563, 2520563, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5739892, 8563181, 3854381, 3643922, 2608408, 2165671]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109523318, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 3869149, 3600504, 2610129, 2165671]⟩,
⟨67524,125876660185,18227097002,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 108274660, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5739892, 8725351, 3869149, 3643922, 2610129, 2165671]⟩,
⟨52162,105701459802,18227153514,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 108274660, 149075332, 175818840],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 3689229, 3643922, 2586517, 2165671]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 108287638, 108290777, 149464469, 175834957],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2518942, 2518942, 3335750, 5353213, 5353213, 5353213, 2807737, 5353213, 5353213, 5353213, 2807737, 5736350, 6551208, 3643471, 3643361, 2580037, 2165477]⟩,
⟨51492,103689840199,20646643488,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 106709303, 110962979, 148997748, 176735714],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2250137, 2250137, 2998885, 4829953, 4829953, 4829953, 2998885, 4829953, 4829953, 4829953, 2998885, 5176240, 7006485, 3698352, 3550445, 2587809, 2154597]⟩,
⟨54930,105701459802,18227152050,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 108274660, 108274660, 149460894, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2809201, 5356503, 5356503, 5356503, 2809201, 5739892, 6554625, 3643922, 3643922, 2580096, 2165671]⟩,
⟨51440,104935936640,20337315140,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 106060444, 110619289, 148805878, 176604449],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2284710, 2284710, 3095153, 4890274, 4890274, 4890274, 3095153, 4890274, 4890274, 4890274, 3095153, 5241878, 7211093, 3720914, 3562395, 2591005, 2156182]⟩,
⟨59598,105864414872,19199230518,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 108379088, 109354790, 149491511, 176898970],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2411910, 2411910, 3197536, 5136017, 5136017, 5136017, 2796662, 5136017, 5136017, 5136017, 2796662, 5502503, 6525567, 3640291, 3606364, 2579586, 2152625]⟩,
⟨49350,105701459802,18227165444,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 103936881, 108274660, 108274660, 154578081, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 3794753, 3643922, 3643922, 2494876, 2165671]⟩,
⟨29424,153438646210,49072511452,0,0,0,0,[250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 219176752, 170456466, 250671240, 170456466, 202924353, 175893620, 175893620, 175893620, 170456466, 175893620, 175893620, 175893620, 250671240, 164563050, 115173298, 130165022, 142547171, 155933703, 181480840],[1445062, 1838276, 1445062, 1838276, 1445062, 1838276, 1704431, 2230441, 1445062, 2230441, 1838276, 2164768, 2164768, 2164768, 2230441, 2164768, 2164768, 2164768, 1445062, 2328588, 3404045, 2990502, 2718577, 2472300, 2097283]⟩,
⟨50208,105701459802,18227158122,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 129133695, 69945687, 94698049, 108274660, 108274660, 153463458, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 3013150, 5739892, 4185324, 3643922, 3643922, 2513438, 2165671]⟩,
⟨47855,117454871392,24386385295,0,0,0,0,[163673694, 163673694, 163673694, 163673694, 163673694, 163673694, 150539350, 150539350, 194372657, 170456466, 149286187, 94955776, 94955776, 94955776, 178774816, 94955776, 94955776, 94955776, 178774816, 88838993, 84667034, 115118235, 115118235, 152253262, 178962924],[2343400, 2343400, 2343400, 2343400, 2343400, 2343400, 2562136, 2562136, 1941568, 2230441, 2583006, 4174429, 4174429, 4174429, 2129967, 4174429, 4174429, 4174429, 2129967, 4481267, 4712624, 3405960, 3405960, 2533593, 2127695]⟩,
⟨67749,109774361795,26296317785,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 202924353, 202924353, 148247970, 100627164, 100627164, 100627164, 146945235, 100627164, 100627164, 100627164, 148247970, 94698049, 65889612, 110057596, 117240515, 149987853, 177413079],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3643347, 3643347, 1838276, 1838276, 2600296, 3934671, 3934671, 3934671, 2621991, 3934671, 3934671, 3934671, 2600296, 4185324, 6107105, 3581926, 3346163, 2571320, 2146415]⟩]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 114505317916082035 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 114505317916082035 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 114505317916082035 ≤ 116980526224508657 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![719701465236,88593175143,4574145480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964751782],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,489958023656,74609048464,1409576397],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,911726717258,60826078535,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460996,106576877567,21592802762,458659338]
  | some i => match i.val with
    | 1 => ![448875076696,125877440188,18228175428,401976818]
    | 3 => ![414177910152,120910976897,19351968086,437366520]
    | 4 => ![414177910152,125877440188,18228175421,437366520]
    | 5 => ![1379631211824,105702239805,18228175468,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476911397]
    | 9 => ![1353569994768,103690620202,20647662460,535429955]
    | 10 => ![1509145258740,105702239805,18228175468,477318138]
    | 12 => ![1289118834180,104936716643,20338341446,562498636]
    | 13 => ![1519429815210,105865194875,19200292506,473839315]
    | 15 => ![2543720921926,105702239805,18228175468,477318138]
    | 16 => ![3365393721660,132459048250,45418023110,332336399]
    | 17 => ![2175876738712,105702239805,18228175468,477318138]
    | 18 => ![2116460800118,108232294538,19903342286,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097009,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 108234743, 147760845, 175818840],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2520563, 2520563, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5739892, 8563181, 3854381, 3645310, 2608408, 2165671]⟩,
⟨67524,120910196894,19350889667,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109483402, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 3869149, 3601892, 2610129, 2165671]⟩,
⟨67524,125876660185,18227097002,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 108234743, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5739892, 8725351, 3869149, 3645310, 2610129, 2165671]⟩,
⟨52162,105701459802,18227153514,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 108234743, 149075332, 175818840],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 3689229, 3645310, 2586517, 2165671]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 108250860, 108250860, 149464469, 175834957],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2518942, 2518942, 3335750, 5353213, 5353213, 5353213, 2807737, 5353213, 5353213, 5353213, 2807737, 5736350, 6551208, 3644749, 3644749, 2580037, 2165477]⟩,
⟨51492,103689840199,20646643476,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 106709303, 110923062, 148997748, 176735714],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2250137, 2250137, 2998885, 4829953, 4829953, 4829953, 2998885, 4829953, 4829953, 4829953, 2998885, 5176240, 7006485, 3698352, 3551833, 2587809, 2154597]⟩,
⟨54930,105701459802,18227152050,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 129133695, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 108234743, 108234743, 149460894, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 3013150, 2520563, 3337843, 5356503, 5356503, 5356503, 2809201, 5356503, 5356503, 5356503, 2809201, 5739892, 6554625, 3645310, 3645310, 2580096, 2165671]⟩,
⟨51440,104935936640,20337315114,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 106060444, 110579372, 148805878, 176604449],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2284710, 2284710, 3095153, 4890274, 4890274, 4890274, 3095153, 4890274, 4890274, 4890274, 3095153, 5241878, 7211093, 3720914, 3563783, 2591005, 2156182]⟩,
⟨59598,105864414872,19199230518,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 108379088, 109314873, 149491511, 176898970],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2411910, 2411910, 3197536, 5136017, 5136017, 5136017, 2796662, 5136017, 5136017, 5136017, 2796662, 5502503, 6525567, 3640291, 3607752, 2579586, 2152625]⟩,
⟨49350,105701459802,18227165444,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 87050472, 108234743, 108234743, 152540813, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4571605, 3645310, 3645310, 2528804, 2165671]⟩,
⟨29424,132458268247,45417098880,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 163908661, 163908661, 163908661, 202924353, 163908661, 163908661, 163908661, 170456466, 153350128, 107325673, 126963242, 138445685, 154986923, 180833115],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 2339487, 2339487, 2339487, 1838276, 2339487, 2339487, 2339487, 2230441, 2515326, 3676920, 3073924, 2808650, 2488067, 2105106]⟩,
⟨50208,105701459802,18227158122,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77973727, 108234743, 108234743, 151445745, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5134298, 3645310, 3645310, 2547041, 2165671]⟩,
⟨47855,108231514535,19902334481,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 164278356, 164278356, 126172523, 80253970, 80253970, 80253970, 129133695, 80253970, 80253970, 80253970, 146945235, 75084235, 76507608, 110096040, 110096040, 151268865, 177680136],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2333330, 2333330, 3096064, 4976558, 4976558, 4976558, 3013150, 4976558, 4976558, 4976558, 2621991, 5334185, 5235720, 3580590, 3580590, 2549987, 2143190]⟩,
⟨60285,106576097564,21591714377,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 170456466, 134881082, 85793184, 85793184, 85793184, 141483622, 85793184, 85793184, 85793184, 141483622, 80266630, 62883161, 108830983, 111973218, 149625138, 177164933],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2230441, 2230441, 2886932, 4645643, 4645643, 4645643, 2741934, 4645643, 4645643, 4645643, 2741934, 4975682, 6411852, 3624578, 3515317, 2577361, 2149412]⟩]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 110426053312046939 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 110426053312046939 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 110426053312046939 ≤ 112817743172643579 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,56513638992,0,1306369748],
![0,0,0,0],
![35115407802,32476319506,1665079561,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11551049041,0,271966136],
![0,0,0,0],
![398282052052,1451391865316,136918276471,1623040705],
![7603866469980,0,0,0],
![39702979896128,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817339197592,86762116275,21176534883,577849510]
  | some i => match i.val with
    | 1 => ![448875089306,129322623564,17448614930,401976795]
    | 3 => ![414177905010,119440759369,19684638598,437366520]
    | 4 => ![414177904920,128106946598,17723692770,437366520]
    | 5 => ![762962030630,88524866340,17448614930,667130112]
    | 7 => ![836804010822,87053322035,18330795953,565419217]
    | 9 => ![749697955698,88524866340,17448614930,667130112]
    | 10 => ![822465020652,86734124830,18439441798,573821593]
    | 12 => ![725478090730,88524866340,17448614930,667130112]
    | 13 => ![850029486592,87200597195,23145100798,560353117]
    | 15 => ![1535295613046,86648604798,18330795953,565419090]
    | 16 => ![2047355125182,124517695930,33462793729,332336399]
    | 17 => ![1253272790030,86648604798,18330795953,565419090]
    | 18 => ![1196654373592,90644850204,19359120549,493374258]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129321843561,17447536511,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 91606920, 173368745, 145283841, 173368310],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 3037060, 3037060, 6624802, 6433963, 6433963, 6433963, 6624802, 6433963, 6433963, 6433963, 6624802, 6887928, 11063389, 4341458, 2195265, 2658477, 2195270]⟩,
⟨67524,119439979366,19683560179,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 91257608, 175853216, 145180548, 173368310],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2938265, 2938265, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6737950, 11330475, 4359102, 2165256, 2660746, 2195270]⟩,
⟨67524,128106166595,17722614351,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 130125934, 130125934, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59474706, 36044806, 91257608, 173674387, 145180548, 173368310],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2991360, 2991360, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6790643, 11330475, 4359102, 2191573, 2660746, 2195270]⟩,
⟨52162,88524086337,17447592976,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 93954649, 173368745, 145978074, 173368310],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 3037060, 3037060, 5428277, 6433963, 6433963, 6433963, 5428277, 6433963, 6433963, 6433963, 5428277, 6887928, 9544222, 4222873, 2195265, 2643231, 2195270]⟩,
⟨53724,87052542032,18329769821,0,0,0,0,[104391705, 104391705, 104391705, 104391705, 104391705, 104391705, 76010067, 76010067, 134200451, 134200451, 77959623, 65560191, 65560191, 65560191, 77959623, 65560191, 65560191, 65560191, 77959623, 61336986, 44477391, 94698049, 174348946, 146197901, 174064316],[3778938, 3778938, 3778938, 3778938, 3778938, 3778938, 5270139, 5270139, 2901879, 2901879, 5135274, 6137008, 6137008, 6137008, 5135274, 6137008, 6137008, 6137008, 5135274, 6575931, 9145418, 4185324, 2183425, 2638403, 2186863]⟩,
⟨51492,88524086337,17447595946,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 93821113, 173368745, 145938587, 173368310],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 3037060, 3037060, 5486901, 6433963, 6433963, 6433963, 5486901, 6433963, 6433963, 6433963, 5486901, 6887928, 9617598, 4229618, 2195265, 2644098, 2195270]⟩,
⟨54930,86733344827,18438418380,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 134929616, 134929616, 77163541, 65916406, 65916406, 65916406, 77163541, 65916406, 65916406, 65916406, 77163541, 61670254, 44123568, 94553691, 174469664, 146155214, 174035112],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2885866, 2885866, 5190345, 6104673, 6104673, 6104673, 5190345, 6104673, 6104673, 6104673, 5190345, 6537507, 9218459, 4192616, 2181967, 2639341, 2187216]⟩,
⟨51440,88524086337,17447588598,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 93577281, 170456466, 145866485, 173368310],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 3037060, 3037060, 5593947, 6433963, 6433963, 6433963, 5593947, 6433963, 6433963, 6433963, 5593947, 6887928, 9760115, 4241934, 2230441, 2645682, 2195270]⟩,
⟨59598,87199817192,23144038810,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 166511220, 166511220, 78693875, 81344796, 81344796, 81344796, 78693875, 81344796, 81344796, 81344796, 78693875, 76104791, 44803734, 94831194, 179698174, 146237272, 174091252],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2296144, 2296144, 5084481, 4910223, 4910223, 4910223, 5084481, 4910223, 4910223, 4910223, 5084481, 5263586, 9078050, 4179695, 2118815, 2637539, 2186538]⟩,
⟨49350,86647824795,18329785929,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 113152949, 113152949, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 116738864, 65560191, 65560191, 65560191, 116738864, 61336986, 61713035, 101730080, 174348946, 148277302, 174348511],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 3474296, 3474296, 2901879, 2901879, 3831340, 6137008, 6137008, 6137008, 3360209, 6137008, 6137008, 6137008, 3360209, 6575931, 6532574, 3888046, 2183425, 2599807, 2183431]⟩,
⟨29424,124516915927,33461869499,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 143218104, 143218104, 202924353, 202924353, 145167660, 115173298, 115173298, 115173298, 145167660, 115173298, 115173298, 115173298, 145167660, 107754157, 74348367, 106885214, 191162277, 149801697, 176529797],[2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 2703843, 2703843, 1838276, 1838276, 2661029, 3404045, 3404045, 3404045, 2661029, 3404045, 3404045, 3404045, 2661029, 3662021, 5389401, 3692235, 1980345, 2574420, 2157084]⟩,
⟨50208,86647824795,18329778607,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 99131810, 99131810, 134200451, 134200451, 101081366, 65560191, 65560191, 65560191, 101081366, 65560191, 65560191, 65560191, 101081366, 61336986, 54753975, 98890829, 174348946, 147437723, 174348511],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 3997887, 3997887, 2901879, 2901879, 3915470, 6137008, 6137008, 6137008, 3915470, 6137008, 6137008, 6137008, 3915470, 6575931, 7391603, 4008075, 2183425, 2613790, 2183431]⟩,
⟨47855,90644070201,19358112744,0,0,0,0,[118488011, 118488011, 118488011, 118488011, 118488011, 118488011, 95988432, 95988432, 141101959, 141101959, 97937988, 68931747, 68931747, 68931747, 97937988, 68931747, 68931747, 68931747, 97937988, 64491356, 53356884, 98320824, 170456466, 147269171, 174797209],[3311232, 3311232, 3311232, 3311232, 3311232, 3311232, 4130773, 4130773, 2750315, 2750315, 4048356, 5830964, 5830964, 5830964, 4048356, 5830964, 5830964, 5830964, 4048356, 6246742, 7591033, 4032172, 2230441, 2616597, 2178011]⟩,
⟨54277,86761336272,21175478040,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 74929402, 74929402, 153299371, 153299371, 76878958, 74890482, 74890482, 74890482, 76878958, 74890482, 74890482, 74890482, 76878958, 70066246, 43997084, 94502086, 177510878, 146139954, 174024673],[3878180, 3878180, 3878180, 3878180, 3878180, 3878180, 5344896, 5344896, 2516171, 2516171, 5210031, 5347588, 5347588, 5347588, 5210031, 5347588, 5347588, 5347588, 5210031, 5730295, 9244569, 4195222, 2145234, 2639676, 2187342]⟩]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 98645651094967122 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 98645651094967122 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 98645651094967122 ≤ 100970114423602008 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![719701465236,89568965889,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,488982232910,74046372845,1429141514],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,912702508004,61388754154,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244195312,105021936321,17709998146,491826744]
  | some i => match i.val with
    | 1 => ![448875076696,129162639614,17484815322,401976818]
    | 3 => ![414177910152,120910976897,19351967959,437366520]
    | 4 => ![414177910152,129162639614,17484815315,437366520]
    | 5 => ![1379631211824,104726449059,17484815362,524484564]
    | 7 => ![1510346136990,105721166681,18242680699,476912204]
    | 9 => ![1353569994768,103690620202,20647662499,535429955]
    | 10 => ![1509145258740,105702129349,18228175715,477317571]
    | 12 => ![1289118834180,104936716643,20338341499,562498636]
    | 13 => ![1519429815210,105865194875,19200292438,474050204]
    | 15 => ![1955314145816,104726449059,17484815388,498132404]
    | 16 => ![2675872674060,132459048250,36749432506,332336399]
    | 17 => ![1551191785260,104726449059,17484815362,498132404]
    | 18 => ![1612226968170,105631767939,18174577115,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161859611,17483736903,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 107609548, 147760845, 175818840],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2520563, 2520563, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5739892, 8563181, 3854381, 3667049, 2608408, 2165671]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109684162, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2621991, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 3869149, 3594911, 2610129, 2165671]⟩,
⟨67524,129161859611,17483736896,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 107609548, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5739892, 8725351, 3869149, 3667049, 2610129, 2165671]⟩,
⟨52162,104725669056,17483793408,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 107609548, 149075332, 175818840],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 3689229, 3667049, 2586517, 2165671]⟩,
⟨53724,105720386678,18241654567,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 108287638, 108451621, 149464469, 176660912],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2435857, 2435857, 3228459, 5184611, 5184611, 5184611, 2807737, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 3643471, 3637769, 2580037, 2155500]⟩,
⟨51492,103689840199,20646643515,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 106709303, 111123823, 148997748, 176735714],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2184466, 2184466, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 3698352, 3544852, 2587809, 2154597]⟩,
⟨54930,105701349346,18227152297,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 108275548, 108435504, 149460894, 176644796],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 3643891, 3638329, 2580096, 2155695]⟩,
⟨51440,104935936640,20337315167,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 106060444, 110780133, 148805878, 176604449],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2230441, 2230441, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 3720914, 3556803, 2591005, 2156182]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 108379088, 109515634, 149491511, 177073514],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 3640291, 3600771, 2579586, 2150517]⟩,
⟨49350,104725669056,17483805364,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 107609548, 107609548, 150789133, 175818840],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5534061, 3667049, 3667049, 2557976, 2165671]⟩,
⟨29424,132458268247,36748508276,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 163238826, 163238826, 250671240, 146945235, 202924353, 137924299, 137924299, 137924299, 202924353, 137924299, 137924299, 137924299, 203195603, 129039605, 90311385, 120021522, 129014678, 152934227, 179428795],[1838276, 2230441, 2230441, 1838276, 1838276, 2230441, 2350642, 2350642, 1445062, 2621991, 1838276, 2820100, 2820100, 2820100, 1838276, 2820100, 2820100, 2820100, 1836042, 3015785, 4406896, 3268294, 3016483, 2522252, 2122068]⟩,
⟨50208,104725669056,17483798016,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 107609548, 107609548, 149586066, 175818840],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3927442, 3927442, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 6445102, 3667049, 3667049, 2578012, 2165671]⟩,
⟨47855,105630987936,18173569310,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 108375950, 108375950, 149767767, 176585242],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2443469, 2443469, 3238289, 5200058, 5200058, 5200058, 2683519, 5200058, 5200058, 5200058, 2683519, 5571454, 6290477, 3640400, 3640400, 2574986, 2156414]⟩,
⟨54277,105021156318,17708941303,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 107843645, 107859751, 149333178, 176069043],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2495395, 2495395, 3305342, 5305429, 5305429, 5305429, 2861508, 5305429, 5305429, 5305429, 2861508, 5684903, 6676677, 3658909, 3658349, 2582223, 2162649]⟩]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 107830449069940922 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 107830449069940922 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 107830449069940922 ≤ 110154912398575808 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![719701465236,89568965889,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,488982232910,74046372845,1429141514],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,912560908580,61436207606,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1408249315680,104885132914,17437361930,512465330]
  | some i => match i.val with
    | 1 => ![448875076696,129372355003,17437361863,401976818]
    | 3 => ![414177910152,120910976897,19351967959,437366520]
    | 4 => ![414177910152,129372355003,17437361863,437366520]
    | 5 => ![1379631211824,104885132914,17437361930,524484564]
    | 7 => ![1510346136990,105721166681,18242680699,476912204]
    | 9 => ![1353569994768,103690620202,20647662499,535429955]
    | 10 => ![1509145258740,105702129349,18228175663,477317571]
    | 12 => ![1289118834180,104936716643,20338341499,562498636]
    | 13 => ![1519429815210,105865194875,19200292438,474050204]
    | 15 => ![1740316220004,104726377353,17484815388,498132404]
    | 16 => ![2422280381520,129885291120,33834686599,332336399]
    | 17 => ![1447600874712,104726377353,17484815362,498132404]
    | 18 => ![1409717914200,104200586473,18207201163,511848470]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129371575000,17436283444,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 152717147, 152717147, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69800124, 47430497, 102526396, 107556822, 147760845, 175818840],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2525867, 2525867, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5752140, 8563181, 3854381, 3668882, 2608408, 2165671]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109684162, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 3869149, 3594911, 2610129, 2165671]⟩,
⟨67524,129371575000,17436283444,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 152717147, 152717147, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69800124, 46574327, 102177084, 107556822, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2525867, 2525867, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5752140, 8725351, 3869149, 3668882, 2610129, 2165671]⟩,
⟨52162,104884352911,17436339976,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 152717147, 152717147, 117293037, 74606035, 74606035, 74606035, 131230166, 74606035, 74606035, 74606035, 131230166, 69800124, 58325957, 106971673, 107556822, 149075332, 175818840],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2525867, 2525867, 3344692, 5368889, 5368889, 5368889, 2967110, 5368889, 5368889, 5368889, 2967110, 5752140, 6923750, 3689229, 3668882, 2586517, 2165671]⟩,
⟨53724,105720386678,18241654567,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 108287638, 108451621, 149464469, 176713638],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2435857, 2435857, 3228459, 5184611, 5184611, 5184611, 2807737, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 3643471, 3637769, 2580037, 2154863]⟩,
⟨51492,103689840199,20646643515,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 106709303, 111123823, 148997748, 176735714],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2184466, 2184466, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 3698352, 3544852, 2587809, 2154597]⟩,
⟨54930,105701349346,18227152245,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 108275548, 108435504, 149460894, 176697522],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 3643891, 3638329, 2580096, 2155058]⟩,
⟨51440,104935936640,20337315167,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 106060444, 110780133, 148805878, 176604449],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2209541, 2209541, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 3720914, 3556803, 2591005, 2156182]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 108379088, 109515634, 149491511, 177073514],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 3640291, 3600771, 2579586, 2150517]⟩,
⟨49350,104725597350,17483805364,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 107609548, 107609548, 150149087, 175871566],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5985795, 3667049, 3667049, 2568635, 2165034]⟩,
⟨29424,129884511117,33833762369,0,0,0,0,[196358639, 170456466, 196358639, 170456466, 196358639, 196358639, 149159741, 149159741, 250671240, 250671240, 189116518, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 117468492, 125776072, 152179286, 178912314],[1917580, 2230441, 1917580, 2230441, 1917580, 1917580, 2585111, 2585111, 1445062, 1445062, 2005055, 3034597, 3034597, 3034597, 2005055, 3034597, 3034597, 3034597, 2005055, 3266134, 4749094, 3339779, 3107165, 2534825, 2128307]⟩,
⟨50208,104725597350,17483798016,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 107609548, 107609548, 149277677, 175871566],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2884238, 5356503, 5356503, 5356503, 2884238, 5739892, 6729716, 3667049, 3667049, 2583147, 2165034]⟩,
⟨47855,104199806470,18206193358,0,0,0,0,[114276732, 114276732, 114276732, 114276732, 114276732, 114276732, 92943752, 92943752, 157883852, 157883852, 121261279, 77130097, 77130097, 77130097, 132900529, 77130097, 77130097, 77130097, 132900529, 72161594, 59068359, 107274568, 108412199, 149164900, 176674217],[3435220, 3435220, 3435220, 3435220, 3435220, 3435220, 4273934, 4273934, 2439822, 2439822, 3233580, 5192658, 5192658, 5192658, 2930427, 5192658, 5192658, 5192658, 2930427, 5563487, 6837493, 3678697, 3639139, 2585026, 2155340]⟩,
⟨47901,104884352911,17436338561,0,0,0,0,[114157687, 114157687, 114157687, 114157687, 114157687, 114157687, 92862220, 92862220, 152717147, 152717147, 117293037, 74606035, 74606035, 74606035, 132818997, 74606035, 74606035, 74606035, 132818997, 69800124, 59032121, 107259784, 107556822, 149160528, 175818840],[3439360, 3439360, 3439360, 3439360, 3439360, 3439360, 4278052, 4278052, 2525867, 2525867, 3344692, 5368889, 5368889, 5368889, 2932218, 5368889, 5368889, 5368889, 2932218, 5752140, 6841671, 3679211, 3668882, 2585098, 2165671]⟩]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 106535410322328601 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 106535410322328601 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 106535410322328601 ≤ 108813862416038931 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43963354892,0,221389680],
![0,0,0,0],
![787106944284,83872456699,6690819204,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,868654644],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913169,0,237471636],
![0,0,0,0],
![0,489582934140,72687728177,1476383729],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,912017692992,62775587421,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1107891384964,96038342677,16083313156,545934484]
  | some i => match i.val with
    | 1 => ![448875076696,135356426771,16083313151,401976795]
    | 3 => ![414177910152,125026369209,18420752149,437366589]
    | 4 => ![414177910152,135356426771,16083313151,437366589]
    | 5 => ![1065610887334,96038342677,16083313156,568552074]
    | 7 => ![1158599397784,96822735319,16822394898,518972017]
    | 9 => ![1046187356944,94958419565,17789606617,578942592]
    | 10 => ![1158196348082,96815504895,16816542649,519175417]
    | 12 => ![1003426657944,94511901230,17355714649,604864212]
    | 13 => ![1179585768252,115674324409,17127108349,512359717]
    | 15 => ![1338290035684,95944286798,16111501998,543690517]
    | 16 => ![1951204587094,123314260854,28330694582,332336399]
    | 17 => ![1128507186574,95944286798,16111501998,543690517]
    | 18 => ![1070718634594,95245524997,16690240249,565819620]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135355646768,16082234732,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 152846456, 152846456, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69859219, 47430497, 102526396, 106068622, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2523714, 2523714, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5746776, 8563181, 3854381, 3720629, 2608408, 2165671]⟩,
⟨67524,125025589206,18419673730,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 168533965, 168533965, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 108665777, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2262458, 2262458, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 3869149, 3630322, 2610129, 2165671]⟩,
⟨67524,135355646768,16082234732,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 152846456, 152846456, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69859219, 46574327, 102177084, 106068622, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2523714, 2523714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5746776, 8725351, 3869149, 3720629, 2610129, 2165671]⟩,
⟨52162,96037562674,16082291202,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 152846456, 152846456, 117392341, 74669198, 74669198, 74669198, 125616208, 74669198, 74669198, 74669198, 125616208, 69859219, 55830803, 105953667, 106068622, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2523714, 2523714, 3341912, 5363860, 5363860, 5363860, 3111641, 5363860, 5363860, 5363860, 3111641, 5746776, 7244764, 3724626, 3720629, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368766,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 157806735, 157806735, 121202040, 77092417, 77092417, 77092417, 130778797, 77092417, 77092417, 77092417, 130778797, 72126341, 58125343, 106889824, 106889824, 149051129, 176640042],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2441107, 2441107, 3235239, 5195265, 5195265, 5195265, 2977022, 5195265, 5195265, 5195265, 2977022, 5566294, 6949560, 3692075, 3692075, 2586920, 2155752]⟩,
⟨51492,94957639562,17788587633,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 164298090, 164298090, 124537837, 80263603, 80263603, 80263603, 124537837, 80263603, 80263603, 80263603, 124537837, 75093248, 55351515, 105758120, 107964504, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2333001, 2333001, 3141836, 4975891, 4975891, 4975891, 3141836, 4975891, 4975891, 4975891, 3141836, 5333562, 7306426, 3731426, 3654706, 2592493, 2156921]⟩,
⟨54930,96814724892,16815519231,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 157767459, 157767459, 121171874, 77073229, 77073229, 77073229, 130756420, 77073229, 77073229, 77073229, 130756420, 72108389, 58115398, 106883322, 106883322, 149049929, 176633539],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2441761, 2441761, 3236084, 5196592, 5196592, 5196592, 2977514, 5196592, 5196592, 5196592, 2977514, 5567723, 6950839, 3692301, 3692301, 2586940, 2155831]⟩,
⟨51440,94511121227,17354688317,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 161386062, 161386062, 122163824, 78841006, 78841006, 78841006, 122163824, 78841006, 78841006, 78841006, 122163824, 73762291, 54296372, 105327629, 107482402, 148589181, 176456200],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2381497, 2381497, 3208309, 5074302, 5074302, 5074302, 3208309, 5074302, 5074302, 5074302, 3208309, 5436058, 7456924, 3746395, 3671470, 2594613, 2157973]⟩,
⟨59598,115673544406,17126046361,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 159851791, 159851791, 122772727, 78091477, 78091477, 78091477, 131943929, 78091477, 78091477, 78091477, 131943929, 73061044, 58643193, 107101103, 107228395, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2407049, 2407049, 3191259, 5126153, 5126153, 5126153, 2951435, 5126153, 5126153, 5126153, 2951435, 5491883, 6886512, 3684728, 3680302, 2585880, 2153639]⟩,
⟨49350,95943506795,16110491974,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 97055924, 97055924, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 106099943, 106099943, 149586066, 175850161],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4085645, 4085645, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 6445102, 3719540, 3719540, 2578012, 2165293]⟩,
⟨29424,123313480851,28329770352,0,0,0,0,[190138819, 190138819, 190138819, 190138819, 170456466, 190138819, 131084051, 131084051, 202924353, 202924353, 174783082, 114824547, 114824547, 114824547, 174783082, 114824547, 114824547, 114824547, 174783082, 107427874, 77683286, 114869339, 119676824, 151410705, 178386501],[1992707, 1992707, 1992707, 1992707, 2230441, 1992707, 2970319, 2970319, 1838276, 1838276, 2178182, 3416172, 3416172, 3416172, 2178182, 3416172, 3416172, 3416172, 2178182, 3673366, 5154390, 3414614, 3277945, 2547624, 2134658]⟩,
⟨50208,95943506795,16110484652,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 129108119, 74761620, 74761620, 74761620, 129108119, 69945687, 57382801, 106099943, 106099943, 148961545, 175850161],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4668488, 4668488, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3013867, 5356503, 5356503, 5356503, 3013867, 5739892, 7045092, 3719540, 3719540, 2588412, 2165293]⟩,
⟨47855,95244744994,16689232444,0,0,0,0,[104338198, 104338198, 104338198, 104338198, 104338198, 104338198, 82200752, 82200752, 156919791, 156919791, 120520830, 76659123, 76659123, 76659123, 125899783, 76659123, 76659123, 76659123, 125899783, 71720958, 55956839, 106005089, 106742986, 148789509, 176493203],[3780799, 3780799, 3780799, 3780799, 3780799, 3780799, 4859312, 4859312, 2455877, 2455877, 3254313, 5225239, 5225239, 5225239, 3103701, 5225239, 5225239, 5225239, 3103701, 5598565, 7228548, 3722838, 3697181, 2591277, 2157526]⟩,
⟨47901,96037562674,16082289787,0,0,0,0,[107941629, 107941629, 107941629, 107941629, 107941629, 107941629, 84264531, 84264531, 152846456, 152846456, 117392341, 74669198, 74669198, 74669198, 127963562, 74669198, 74669198, 74669198, 127963562, 69859219, 56874097, 106068622, 106068622, 148900172, 175818840],[3655502, 3655502, 3655502, 3655502, 3655502, 3655502, 4736564, 4736564, 2523714, 2523714, 3341912, 5363860, 5363860, 5363860, 3045915, 5363860, 5363860, 5363860, 3045915, 5746776, 7110539, 3720629, 3720629, 2589434, 2165671]⟩]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 103465946830183988 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 103465946830183988 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 103465946830183988 ≤ 105744398923894318 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,40452667117,1767336253,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1009676692],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986613747,0,271970729],
![0,0,0,0],
![292982103982,1453831613774,136036459226,1603116189],
![7391752204988,0,0,0],
![39915094161120,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592802751,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,125877440188,18228175421,401976795]
    | 3 => ![414177909924,120910976897,19351968351,437366666]
    | 4 => ![414177909036,125877440188,18228175421,437366666]
    | 5 => ![1379631217500,105702313544,18228175421,532771912]
    | 7 => ![1510346136990,105721166681,18242680551,476911612]
    | 9 => ![1353569987976,103690560373,20647662414,544698712]
    | 10 => ![1509145258740,105702313544,18228175421,477371512]
    | 12 => ![1289118834180,104936716643,20338341473,574195312]
    | 13 => ![1519429815210,105865194875,19200292441,473839315]
    | 15 => ![2543710100910,105701365166,18228539261,477334261]
    | 16 => ![3552299358690,134980238950,43050978051,332336399]
    | 17 => ![2175863830110,105701365166,18228539261,477334261]
    | 18 => ![2116460814900,108232294538,19903342551,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097002,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 65558998, 65558998, 65558998, 66759210, 65558998, 65558998, 65558998, 66759210, 61335870, 36900977, 89471470, 173368745, 145283841, 173368310],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6137130, 6137130, 6137130, 6028170, 6137130, 6137130, 6137130, 6028170, 6576059, 11063389, 4449320, 2195265, 2658477, 2195270]⟩,
⟨67524,120910196894,19350889932,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64783086, 36044806, 89122158, 174617404, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6216791, 11330475, 4466964, 2180183, 2660746, 2195270]⟩,
⟨67524,125876660185,18227097002,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 65558998, 65558998, 65558998, 64832874, 65558998, 65558998, 65558998, 64832874, 61335870, 36044806, 89122158, 173368745, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6137130, 6137130, 6137130, 6211680, 6137130, 6137130, 6137130, 6211680, 6576059, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨52162,105701533541,18227153467,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65558998, 65558998, 65558998, 91273389, 65558998, 65558998, 65558998, 91273389, 61335870, 47796436, 93916747, 173368745, 146598328, 173368310],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137130, 6137130, 6137130, 4358305, 6137130, 6137130, 6137130, 4358305, 6576059, 8493867, 4224788, 2195265, 2629610, 2195270]⟩,
⟨53724,105720386678,18241654419,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134295329, 134295329, 98530483, 65606555, 65606555, 65606555, 98530483, 65606555, 65606555, 65606555, 98530483, 61380363, 51021891, 95232712, 173384862, 146987465, 173368310],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2899796, 2899796, 4023308, 6132799, 6132799, 6132799, 4023308, 6132799, 6132799, 6132799, 4023308, 6570930, 7947887, 4162721, 2195070, 2621288, 2195270]⟩,
⟨51492,103689780370,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73491742, 73491742, 73491742, 89826508, 73491742, 73491742, 73491742, 89826508, 68757609, 47153362, 93654377, 176057064, 146520744, 174285184],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5457596, 5457596, 5457596, 4431387, 5457596, 5457596, 5457596, 4431387, 5846771, 8615674, 4238040, 2162794, 2631314, 2184196]⟩,
⟨54930,105701533541,18227152003,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134197981, 134197981, 98463812, 65558998, 65558998, 65558998, 98463812, 65558998, 65558998, 65558998, 98463812, 61335870, 50992258, 95220622, 173368745, 146983890, 173368310],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2901934, 2901934, 4026127, 6137130, 6137130, 6137130, 4026127, 6137130, 6137130, 6137130, 4026127, 6576059, 7952556, 4163232, 2195265, 2621348, 2195270]⟩,
⟨51440,104935936640,20337315141,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72477575, 72477575, 72477575, 86248273, 72477575, 72477575, 72477575, 86248273, 67808772, 45562996, 93005518, 146945235, 146328874, 174153919],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5538332, 5538332, 5538332, 4618575, 5538332, 5538332, 5538332, 4618575, 5932899, 8921313, 4270814, 2621991, 2635527, 2185781]⟩,
⟨59598,105864414872,19199230453,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140722256, 140722256, 99034800, 68746267, 68746267, 68746267, 99034800, 68746267, 68746267, 68746267, 99034800, 64317824, 51246037, 95324162, 174448875, 147014507, 174448440],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2758654, 2758654, 4001988, 5847801, 5847801, 5847801, 4001988, 5847801, 5847801, 5847801, 4001988, 6264559, 7912568, 4158855, 2182218, 2620838, 2182224]⟩,
⟨49350,105700585163,18227529237,0,0,0,0,[122332709, 122332709, 122332709, 122332709, 122332709, 122332709, 112521735, 112521735, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520683, 105636055, 173369149, 150063777, 173368714],[3203580, 3203580, 3203580, 3203580, 3203580, 3203580, 3496244, 3496244, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5234816, 3735670, 2195260, 2570056, 2195265]⟩,
⟨29424,134979458947,43050053821,0,0,0,0,[202924353, 208662045, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 146945235, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 129133695, 202924353, 137479435, 101408143, 115789978, 200949637, 153066335, 178763248],[1838276, 1791024, 2230441, 1838276, 2230441, 2230441, 1838276, 2230441, 1838276, 2230441, 2621991, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 3013150, 1838276, 2829870, 3901655, 3386778, 1862128, 2520052, 2130107]⟩,
⟨50208,105700585163,18227521915,0,0,0,0,[122332709, 122332709, 122332709, 122332709, 122332709, 122332709, 112521735, 112521735, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67443886, 101932781, 173369149, 148968703, 173368714],[3203580, 3203580, 3203580, 3203580, 3203580, 3203580, 3496244, 3496244, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5966021, 3879476, 2195260, 2588293, 2195265]⟩,
⟨47855,108231514535,19902334746,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145440711, 145440711, 111704434, 71051348, 71051348, 71051348, 132181094, 71051348, 71051348, 71051348, 132181094, 66474418, 65978087, 101334744, 175230042, 148791861, 175229606],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2655032, 2655032, 3524663, 5651872, 5651872, 5651872, 2946227, 5651872, 5651872, 5651872, 2946227, 6054021, 6099074, 3904758, 2172783, 2591238, 2172788]⟩,
⟨60285,106576097564,21591714366,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76590563, 76590563, 76590563, 101526845, 76590563, 76590563, 76590563, 101526845, 71656812, 52353640, 95776057, 177107220, 147148134, 174714403],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2600411, 2600411, 3896637, 5229982, 5229982, 5229982, 3896637, 5229982, 5229982, 5229982, 3896637, 5603672, 7738043, 4139751, 2150110, 2618612, 2179011]⟩]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 106978312076393760 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 106978312076393760 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 106978312076393760 ≤ 109370001936990400 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![307906875696,68023806750,4012973685,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047789089],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7297343264,0,251720046],
![0,0,0,0],
![78108537556,515116014043,69809929017,1520484242],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,908206062187,67272359186,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164886360,105748842788,17142186046,531820406]
  | some i => match i.val with
    | 1 => ![448875089306,130676852686,17142186012,401976818]
    | 3 => ![414177904920,120910976897,19351968228,437366520]
    | 4 => ![414177904920,130676852686,17142186012,437366520]
    | 5 => ![1379631218508,105748842788,17142186046,531820406]
    | 7 => ![1510346136990,105721166681,18242680428,476911397]
    | 9 => ![1353569987976,103690639268,20647662559,535429955]
    | 10 => ![1509145258740,105702129349,18228175512,477317571]
    | 12 => ![1289118834180,104936716643,20338341371,562498636]
    | 13 => ![1519429753440,105865194875,19200292418,473839315]
    | 15 => ![1740316222980,104726593043,17484815628,498132276]
    | 16 => ![2283196284520,125465646622,35596101592,332336399]
    | 17 => ![1447600903950,104726593043,17484815628,498132276]
    | 18 => ![1414696335520,104245820173,18079417212,510735876]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130676072683,17141107593,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64893059, 39196622, 96323350, 101072209, 147760845, 175818840],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6205501, 10401654, 4116615, 3915857, 2608408, 2165671]⟩,
⟨67524,120910196894,19350889809,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 103527523, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4131382, 3812059, 2610129, 2165671]⟩,
⟨67524,130676072683,17141107593,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64893059, 38340451, 95974038, 101072209, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6205501, 10640934, 4131382, 3915857, 2610129, 2165671]⟩,
⟨52162,105748062785,17141164092,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 141980854, 141980854, 108367931, 69361106, 69361106, 69361106, 108367931, 69361106, 69361106, 69361106, 108367931, 64893059, 50092081, 100768627, 101072209, 149075332, 175818840],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2731014, 2731014, 3640679, 5791991, 5791991, 5791991, 3640679, 5791991, 5791991, 5791991, 3640679, 6205501, 8095053, 3928691, 3915857, 2586517, 2165671]⟩,
⟨53724,105720386678,18241654296,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 102084592, 102294981, 149464469, 177041611],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2581664, 2581664, 3419815, 5499188, 5499188, 5499188, 3391397, 5499188, 5499188, 5499188, 3391397, 5891141, 7596650, 3873059, 3864164, 2580037, 2150902]⟩,
⟨51492,103689859265,20646643575,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 100506257, 104967183, 148997748, 176735714],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4939386, 4939386, 4939386, 3690989, 4939386, 4939386, 4939386, 3690989, 5295320, 8206386, 3939783, 3758928, 2587809, 2154597]⟩,
⟨54930,105701349346,18227152094,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 102072502, 102278864, 149460894, 177025495],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2583286, 2583286, 3422415, 5502974, 5502974, 5502974, 3393264, 5502974, 5502974, 5502974, 3393264, 5895180, 7600880, 3873570, 3864846, 2580096, 2151097]⟩,
⟨51440,104935936640,20337315039,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 99857398, 104623493, 148805878, 176604449],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5005174, 5005174, 5005174, 3819867, 5005174, 5005174, 5005174, 3819867, 5361630, 8482084, 3967213, 3770879, 2591005, 2156182]⟩,
⟨59598,105864414872,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 129133695, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 102176042, 103358994, 147657552, 177073514],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 3013150, 2474632, 3377276, 5263295, 5263295, 5263295, 3377276, 5263295, 5263295, 5263295, 3377276, 5639539, 7564654, 3869193, 3819183, 2610129, 2150517]⟩,
⟨49350,104725813040,17483805604,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 101452909, 101452909, 150149087, 176199539],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3033900, 5697000, 5697000, 5697000, 3033900, 6102162, 6846277, 3899763, 3899763, 2568635, 2161073]⟩,
⟨29424,125464866619,35595177362,0,0,0,0,[185083989, 185083989, 185083989, 185083989, 170456466, 185083989, 141437996, 141437996, 202924353, 231476010, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 109865224, 121576560, 151765234, 178629047],[2053762, 2053762, 2053762, 2053762, 2230441, 2053762, 2742936, 2742936, 1838276, 1603142, 2429019, 2997074, 2997074, 2997074, 2429019, 2997074, 2997074, 2997074, 2429019, 3226891, 5545462, 3588615, 3224752, 2541720, 2131728]⟩,
⟨50208,104725813040,17483798282,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 101452909, 101452909, 149277677, 176199539],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3509465, 5697000, 5697000, 5697000, 3509465, 6102162, 7830123, 3899763, 3899763, 2583147, 2161073]⟩,
⟨47855,104245040170,18078409407,0,0,0,0,[114680304, 114680304, 114680304, 114680304, 114680304, 114680304, 93220149, 93220149, 148270995, 148270995, 110314690, 72433995, 72433995, 72433995, 110314690, 72433995, 72433995, 72433995, 110314690, 67768001, 50957329, 101121643, 102113577, 149179720, 176860208],[3421188, 3421188, 3421188, 3421188, 3421188, 3421188, 4259973, 4259973, 2599912, 2599912, 3572987, 5541802, 5541802, 5541802, 3572987, 5541802, 5541802, 5541802, 3572987, 5936600, 7958060, 3913767, 3871833, 2584779, 2153093]⟩,
⟨47901,105748062785,17141162677,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 141980854, 141980854, 107398223, 69361106, 69361106, 69361106, 107398223, 69361106, 69361106, 69361106, 107398223, 64893059, 49661089, 100592786, 101072209, 149023335, 175818840],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2731014, 2731014, 3674397, 5791991, 5791991, 5791991, 3674397, 5791991, 5791991, 5791991, 3674397, 6205501, 8169669, 3936125, 3915857, 2587383, 2165671]⟩]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 105258100387291425 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 105258100387291425 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 105258100387291425 ≤ 107536552481001755 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,41427684269,2511060121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,988878911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![292982103982,1453832620205,136036095464,1623972412],
![7391752204988,0,0,0],
![39915094161120,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998239,493750764]
  | some i => match i.val with
    | 1 => ![448875089306,129162639614,17484815393,401976795]
    | 3 => ![414177909924,120910976897,19351967959,437366666]
    | 4 => ![414177909036,129162639614,17484815393,437366666]
    | 5 => ![1379631217500,104726522798,17484815393,532718064]
    | 7 => ![1510346136990,105721166681,18242680308,476911397]
    | 9 => ![1353569987976,103690560373,20647662645,544644864]
    | 10 => ![1509145258740,105702129349,18228175715,477317664]
    | 12 => ![1289118834180,104936716643,20338341645,574141464]
    | 13 => ![1519429815210,105865194875,19200292569,473839315]
    | 15 => ![1955314180020,104726522798,17484815393,498132044]
    | 16 => ![2665978653630,132459048250,36874734323,332336399]
    | 17 => ![1592137534710,104726522798,17484815393,498132044]
    | 18 => ![1612226968170,105631767939,18174577115,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161859611,17483736974,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 65560191, 65560191, 65560191, 66759210, 65560191, 65560191, 65560191, 66759210, 61336986, 36900977, 89471470, 173368745, 145283841, 173368310],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6137008, 6137008, 6137008, 6028170, 6137008, 6137008, 6137008, 6028170, 6575931, 11063389, 4449320, 2195265, 2658477, 2195270]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 89122158, 170456466, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6108751, 11330475, 4466964, 2230441, 2660746, 2195270]⟩,
⟨67524,129161859611,17483736974,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 65560191, 65560191, 65560191, 64832874, 65560191, 65560191, 65560191, 64832874, 61336986, 36044806, 89122158, 173368745, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6137008, 6137008, 6137008, 6211680, 6137008, 6137008, 6137008, 6211680, 6575931, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨52162,104725742795,17483793439,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93916747, 173368745, 146598328, 173368310],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4224788, 2195265, 2629610, 2195270]⟩,
⟨53724,105720386678,18241654176,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95232712, 146945235, 146987465, 173368310],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2790179, 2790179, 4023308, 5911457, 5911457, 5911457, 4023308, 5911457, 5911457, 5911457, 4023308, 6331919, 7947887, 4162721, 2621991, 2621288, 2195270]⟩,
⟨51492,103689780370,20646643661,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93654377, 176883020, 146520744, 174285184],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5275665, 5275665, 5275665, 4431387, 5275665, 5275665, 5275665, 4431387, 5652858, 8615674, 4238040, 2152818, 2631314, 2184196]⟩,
⟨54930,105701349346,18227152297,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95220622, 174194701, 146983890, 174194266],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2792317, 2792317, 4026127, 5915774, 5915774, 5915774, 4026127, 5915774, 5915774, 5915774, 4026127, 6336487, 7952556, 4163232, 2185289, 2621348, 2185294]⟩,
⟨51440,104935936640,20337315313,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 93005518, 176539330, 146328874, 174153919],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5345822, 5345822, 5345822, 4618575, 5345822, 5345822, 5345822, 4618575, 5728393, 8921313, 4270814, 2156969, 2635527, 2185781]⟩,
⟨59598,105864414872,19199230581,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95324162, 175274831, 147014507, 174622984],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2673443, 2673443, 4001988, 5641256, 5641256, 5641256, 4001988, 5641256, 5641256, 5641256, 4001988, 6042696, 7912568, 4158855, 2172242, 2620838, 2180115]⟩,
⟨49350,104725742795,17483805369,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 129133695, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 99712408, 173368745, 148312129, 173368310],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 3013150, 2901880, 3831340, 6137008, 6137008, 6137008, 3178330, 6137008, 6137008, 6137008, 3178330, 6575931, 6502349, 3973342, 2195265, 2599227, 2195270]⟩,
⟨29424,132458268247,36873810093,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 162689524, 162689524, 237545697, 202924353, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 106866988, 194913099, 150427769, 173368310],[1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 2359790, 2359790, 1553156, 1838276, 2359790, 3013150, 3013150, 3013150, 2359790, 3013150, 3013150, 3013150, 2359790, 3246069, 5026106, 3692869, 1935040, 2563994, 2195270]⟩,
⟨50208,104725742795,17483798047,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 96056144, 173368745, 147230957, 173368310],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3831340, 3831340, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3831340, 6137008, 6137008, 6137008, 3831340, 6575931, 7636247, 4127911, 2195265, 2617233, 2195270]⟩,
⟨47855,105630987936,18173569310,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 138829695, 138829695, 104186761, 67821704, 67821704, 67821704, 104186761, 67821704, 67821704, 67821704, 104186761, 63452819, 53535854, 96258393, 174135147, 147290763, 174134712],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2800217, 2800217, 3786065, 5931725, 5931725, 5931725, 3786065, 5931725, 5931725, 5931725, 3786065, 6353367, 7565486, 4119361, 2186008, 2616237, 2186013]⟩,
⟨54277,105021156318,17708941396,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 94788719, 173618948, 146856174, 173618513],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2868691, 2868691, 4126817, 6069990, 6069990, 6069990, 4126817, 6069990, 6069990, 6069990, 4126817, 6499677, 8122481, 4181491, 2192243, 2623947, 2192248]⟩]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 104386350582858213 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 104386350582858213 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 104386350582858213 ≤ 106710813911493099 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,41427684269,2511060121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,988878911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![292982103982,1452820655482,136375229750,1623040706],
![7401389202270,0,0,0],
![39905457163838,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164885678,105738487521,17145681155,537232670]
  | some i => match i.val with
    | 1 => ![448875089306,130661406838,17145681155,401976795]
    | 3 => ![414177909924,120910976897,19351967959,437366666]
    | 4 => ![414177909036,130661406838,17145681155,437366666]
    | 5 => ![1379631211824,105738487521,17145681155,537232484]
    | 7 => ![1510346136990,105721166681,18242680308,476911397]
    | 9 => ![1353569987976,103690560373,20647662759,541166570]
    | 10 => ![1509145258740,105702129349,18228175829,477317571]
    | 12 => ![1289118834180,104936716643,20338341759,570663170]
    | 13 => ![1519429815210,105865194875,19200292659,473839315]
    | 15 => ![1679665337196,104726714441,17484815429,498132044]
    | 16 => ![2503274934660,132459048250,32808938018,332336399]
    | 17 => ![1447600903268,104726714441,17484815429,498132170]
    | 18 => ![1420777830068,104301053879,17843141429,510408170]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130660626835,17144602736,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64448275, 64448275, 64448275, 66759210, 64448275, 64448275, 64448275, 66759210, 60296697, 36900977, 89568490, 173368745, 145283841, 173368310],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6251165, 6251165, 6251165, 6028170, 6251165, 6251165, 6251165, 6028170, 6695871, 11063389, 4444420, 2195265, 2658477, 2195270]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 89219178, 175820175, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6108751, 11330475, 4462063, 2165655, 2660746, 2195270]⟩,
⟨67524,130660626835,17144602736,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64448275, 64448275, 64448275, 64832874, 64448275, 64448275, 64448275, 64832874, 60296697, 36044806, 89219178, 173368745, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6251165, 6251165, 6251165, 6211680, 6251165, 6251165, 6251165, 6211680, 6695871, 11330475, 4462063, 2195265, 2660746, 2195270]⟩,
⟨52162,105737707518,17144659201,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 131924353, 131924353, 91273389, 64448275, 64448275, 64448275, 91273389, 64448275, 64448275, 64448275, 91273389, 60296697, 47796436, 94013767, 173368745, 146598328, 173368310],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2951865, 2951865, 4358305, 6251165, 6251165, 6251165, 4358305, 6251165, 6251165, 6251165, 4358305, 6695871, 8493867, 4219887, 2195265, 2629610, 2195270]⟩,
⟨53724,105720386678,18241654176,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95329732, 174587633, 146987465, 174587198],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2790179, 2790179, 4023308, 5911457, 5911457, 5911457, 4023308, 5911457, 5911457, 5911457, 4023308, 6331919, 7947887, 4158620, 2180542, 2621288, 2180548]⟩,
⟨51492,103689780370,20646643775,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93751397, 177259836, 146520744, 174285184],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5275665, 5275665, 5275665, 4431387, 5275665, 5275665, 5275665, 4431387, 5652858, 8615674, 4233140, 2148266, 2631314, 2184196]⟩,
⟨54930,105701349346,18227152411,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95317642, 174571517, 146983890, 174571082],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2792317, 2792317, 4026127, 5915774, 5915774, 5915774, 4026127, 5915774, 5915774, 5915774, 4026127, 6336487, 7952556, 4159131, 2180737, 2621348, 2180742]⟩,
⟨51440,104935936640,20337315427,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 93102538, 176916146, 146328874, 174153919],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5345822, 5345822, 5345822, 4618575, 5345822, 5345822, 5345822, 4618575, 5728393, 8921313, 4265914, 2152417, 2635527, 2185781]⟩,
⟨59598,105864414872,19199230671,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95421182, 175651647, 147014507, 174622984],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2673443, 2673443, 4001988, 5641256, 5641256, 5641256, 4001988, 5641256, 5641256, 5641256, 4001988, 6042696, 7912568, 4154754, 2167691, 2620838, 2180115]⟩,
⟨49350,104725934438,17483805405,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 97034346, 173745561, 147491526, 173745126],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3655877, 6137008, 6137008, 6137008, 3655877, 6575931, 7327944, 4086557, 2190713, 2612894, 2190719]⟩,
⟨29424,132458268247,32808013788,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 153656446, 153656446, 224356349, 202924353, 153656446, 115803216, 115803216, 115803216, 153656446, 115803216, 115803216, 115803216, 153656446, 108343497, 75522923, 105325996, 146945235, 149943402, 176626742],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2510224, 2510224, 1661775, 1838276, 2510224, 3386407, 3386407, 3386407, 2510224, 3386407, 3386407, 3386407, 2510224, 3641528, 5303838, 3746452, 2621991, 2572061, 2155913]⟩,
⟨50208,104725934438,17483798083,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 94698049, 146945235, 146800673, 173745126],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2901880, 2901880, 4170574, 6137008, 6137008, 6137008, 4170574, 6137008, 6137008, 6137008, 4170574, 6575931, 8202124, 4185324, 2621991, 2625166, 2190719]⟩,
⟨47855,104300273876,17842133624,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 93557789, 93557789, 136605294, 136605294, 93557789, 66735030, 66735030, 66735030, 93557789, 66735030, 66735030, 66735030, 93557789, 62436145, 48811750, 94428009, 174143701, 146720821, 174143266],[3404045, 3404045, 3404045, 3404045, 3404045, 3404045, 4242919, 4242919, 2849067, 2849067, 4242919, 6030365, 6030365, 6030365, 4242919, 6030365, 6030365, 6030365, 4242919, 6457746, 8316712, 4198964, 2185905, 2626920, 2185910]⟩,
⟨47901,105737707518,17144657786,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 131853918, 131853918, 90303682, 64448275, 64448275, 64448275, 90303682, 64448275, 64448275, 64448275, 90303682, 60296697, 47365444, 93837926, 173368745, 146546331, 173368310],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2953412, 2953412, 4407285, 6251165, 6251165, 6251165, 4407285, 6251165, 6251165, 6251165, 4407285, 6695871, 8575503, 4228769, 2195265, 2630752, 2195270]⟩]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 103091480157477743 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 103091480157477743 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 103091480157477743 ≤ 105369932251188073 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11414407021,0,228520089],
![0,0,0,0],
![831275928040,106757614829,4545956881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930141001],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471636],
![0,0,0,0],
![0,487823736399,74637237063,1407332342],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,913777087777,60826078535,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592802793,458659338]
  | some i => match i.val with
    | 1 => ![448875076696,125877440188,18228175465,401976795]
    | 3 => ![414177910492,119491548003,19673147486,437366530]
    | 4 => ![414177910492,125877440188,18228175465,437366530]
    | 5 => ![1379631227662,105702239805,18228175465,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476911397]
    | 9 => ![1353569983864,105740990721,20647662414,535429955]
    | 10 => ![1509145258740,105702239805,18228175465,477318138]
    | 12 => ![1289118838222,106357191259,20338341427,562498636]
    | 13 => ![1519429815210,105865194875,19200292437,473839315]
    | 15 => ![2427176875530,105702239805,18228175465,477318138]
    | 16 => ![3436930061460,135788690911,44512059386,332336399]
    | 17 => ![2175876718938,105702239805,18228175465,477318138]
    | 18 => ![2116460797350,108232294538,19903342286,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097046,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 108234743, 147760845, 175818840],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3341911, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 3854381, 3645310, 2608408, 2165671]⟩,
⟨67524,119490768000,19672069067,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 109840268, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3589483, 2610129, 2165671]⟩,
⟨67524,125876660185,18227097046,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 108234743, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3341911, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3645310, 2610129, 2165671]⟩,
⟨52162,105701459802,18227153511,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 106971673, 108234743, 149075332, 175818840],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7419967, 3689229, 3645310, 2586517, 2165671]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 108250860, 108250860, 149464469, 175834957],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2522093, 2522093, 3339818, 5360074, 5360074, 5360074, 2759791, 5360074, 5360074, 5360074, 2759791, 5743234, 6993896, 3644749, 3644749, 2580037, 2165477]⟩,
⟨51492,105740210718,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 106709303, 110923062, 148997748, 176735714],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2253288, 2253288, 2997114, 4851318, 4851318, 4851318, 2560848, 4851318, 4851318, 4851318, 2560848, 5182222, 7511763, 3698352, 3551833, 2587809, 2154597]⟩,
⟨54930,105701459802,18227152047,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 108234743, 108234743, 149460894, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6997708, 3645310, 3645310, 2580096, 2165671]⟩,
⟨51440,106356411256,20337315095,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 106060444, 110579372, 148805878, 176604449],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2287860, 2287860, 3037348, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5247860, 7743055, 3720914, 3563783, 2591005, 2156182]⟩,
⟨59598,105864414872,19199230449,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 108379088, 109314873, 149491511, 176898970],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2415060, 2415060, 3201604, 5142410, 5142410, 5142410, 2629975, 5142410, 5142410, 5142410, 2629975, 5509387, 6965058, 3640291, 3607752, 2579586, 2152625]⟩,
⟨49350,105701459802,18227165441,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 107634735, 107634735, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 108234743, 108234743, 152193863, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3666173, 3666173, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4966179, 3645310, 3645310, 2534582, 2165671]⟩,
⟨29424,135787910908,44511135156,0,0,0,0,[202924353, 210501909, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 160845866, 160845866, 160845866, 202924353, 160845866, 160845866, 160845866, 250671240, 150484629, 105320187, 127683430, 137439059, 155199886, 180978810],[1838276, 1775872, 1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2390494, 2390494, 2390494, 1838276, 2390494, 2390494, 2390494, 1445062, 2563047, 3746654, 3053758, 2830756, 2484520, 2103346]⟩,
⟨50208,105701459802,18227158119,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 107634735, 107634735, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 108234743, 108234743, 151445745, 175818840],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3666173, 3666173, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 5400970, 3645310, 3645310, 2547041, 2165671]⟩,
⟨47855,108231514535,19902334481,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 110096040, 110096040, 151268865, 177680136],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2336480, 2336480, 3100132, 4982951, 4982951, 4982951, 2555771, 4982951, 4982951, 4982951, 2555771, 5340167, 5517686, 3580590, 3580590, 2549987, 2143190]⟩,
⟨60285,106576097564,21591714408,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 170456466, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 108830983, 111973218, 149625138, 177164933],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 2230441, 2170394, 2890123, 4651140, 4651140, 4651140, 2382093, 4651140, 4651140, 4651140, 2382093, 4981663, 6832406, 3624578, 3515317, 2577361, 2149412]⟩]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 109650572125582879 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 109650572125582879 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 109650572125582879 ≤ 112042261986179519 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78364060470,0,0,540594727],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250822459512,34346862051,0,303894172],
![0,0,0,0],
![221473797424,55151099986,2666011995,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1132118209],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11604341710,0,288490571],
![0,0,0,0],
![495913627716,1450663943742,137168282283,1507396816],
![7557763811345,0,0,0],
![39749082554763,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![853896273404,88855650956,16197676679,552015311]
  | some i => match i.val with
    | 1 => ![448875089306,134851009574,16197676622,401976795]
    | 3 => ![414177916623,124558494607,18526620852,437366569]
    | 4 => ![414177916623,133876640337,16418152497,437366569]
    | 5 => ![762961992434,93251484539,16197676679,626722712]
    | 7 => ![853896273404,96825870164,16197676679,552015311]
    | 9 => ![749697954212,91152848339,16197676679,640118168]
    | 10 => ![822465039900,88196144307,18109474019,573821612]
    | 12 => ![725478088824,93791157290,16348830722,664670402]
    | 13 => ![850029266614,115394021190,17186350954,554514620]
    | 15 => ![1046662188608,90631028744,17648212961,493556634]
    | 16 => ![1458678244830,115210589067,27113660743,313386238]
    | 17 => ![880383649830,88193847836,16364423375,534896038]
    | 18 => ![841460802830,87543034965,16837242722,560052652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134850229571,16196598203,140361184,2766584,103142248,3828346,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 91142784, 173368745, 145283841, 173368310],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7551015, 7551015, 3137504, 3137504, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4364902, 2195265, 2658477, 2195270]⟩,
⟨67524,124557714604,18525542433,129511539,3004853,95169554,4165391,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 90793472, 175956461, 145180548, 173368310],[6563494, 6563494, 6563494, 6563494, 6563494, 6563494, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4382545, 2164009, 2660746, 2195270]⟩,
⟨67524,133875860334,16417074078,129511539,3004853,95169554,4165391,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 90793472, 173613718, 145180548, 173368310],[6563494, 6563494, 6563494, 6563494, 6563494, 6563494, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4382545, 2192306, 2660746, 2195270]⟩,
⟨52162,93250704536,16196654725,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69887249, 69887249, 126601882, 126601882, 85154986, 61848103, 61848103, 61848103, 85154986, 61848103, 61848103, 61848103, 85154986, 57864020, 42717560, 93515912, 173368745, 145985585, 173368310],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5744544, 5744544, 3084042, 3084042, 4683601, 6518119, 6518119, 6518119, 4683601, 6518119, 6518119, 6518119, 4683601, 6983180, 9530265, 4245034, 2195265, 2643066, 2195270]⟩,
⟨53724,96825090161,16196650547,0,0,0,0,[106523985, 106523985, 106523985, 106523985, 106523985, 106523985, 76155985, 76155985, 126601882, 126601882, 91423722, 61848103, 61848103, 61848103, 91423722, 61848103, 61848103, 61848103, 91423722, 57864020, 44961410, 94431389, 173368745, 146256295, 173368310],[3704796, 3704796, 3704796, 3704796, 3704796, 3704796, 5260044, 5260044, 3084042, 3084042, 4350711, 6518119, 6518119, 6518119, 4350711, 6518119, 6518119, 6518119, 4350711, 6983180, 9045500, 4198793, 2195265, 2637121, 2195270]⟩,
⟨51492,91152068336,16196657695,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68972866, 68972866, 126601882, 126601882, 84240603, 61848103, 61848103, 61848103, 84240603, 61848103, 61848103, 61848103, 84240603, 57864020, 42390263, 93382377, 173368745, 145946098, 173368310],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5827232, 5827232, 3084042, 3084042, 4737987, 6518119, 6518119, 6518119, 4737987, 6518119, 6518119, 6518119, 4737987, 6983180, 9603641, 4251779, 2195265, 2643933, 2195270]⟩,
⟨54930,88195364304,18108450601,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73989200, 73989200, 139432737, 139432737, 89256937, 68116291, 68116291, 68116291, 89256937, 68116291, 68116291, 68116291, 89256937, 63728429, 44185825, 94114955, 175492964, 146162725, 174040251],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5417994, 5417994, 2786973, 2786973, 4460156, 5904985, 5904985, 5904985, 4460156, 5904985, 5904985, 5904985, 4460156, 6325070, 9205607, 4214776, 2169607, 2639176, 2187154]⟩,
⟨51440,93790377287,16347804390,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67303221, 67303221, 127616338, 127616338, 82570959, 62343689, 62343689, 62343689, 82570959, 62343689, 62343689, 62343689, 82570959, 58327682, 41792625, 93138545, 173536694, 145873996, 173536259],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5978789, 5978789, 3055637, 3055637, 4837293, 6467238, 6467238, 6467238, 4837293, 6467238, 6467238, 6467238, 4837293, 6923528, 9745008, 4264095, 2193236, 2645517, 2193242]⟩,
⟨59598,115393241187,17185288966,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75889405, 75889405, 133237279, 133237279, 91157142, 65089658, 65089658, 65089658, 91157142, 65089658, 65089658, 65089658, 91157142, 60896763, 44865990, 94392458, 174467272, 146244783, 174096390],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5278486, 5278486, 2923032, 2923032, 4364176, 6185316, 6185316, 6185316, 4364176, 6185316, 6185316, 6185316, 4364176, 6626686, 9065198, 4200760, 2181996, 2637374, 2186476]⟩,
⟨49350,90630248741,17647202937,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89444686, 89444686, 136337025, 136337025, 104712424, 66603959, 66603959, 66603959, 104712424, 66603959, 66603959, 66603959, 104712424, 62313518, 49718009, 96372050, 174980452, 146830157, 174496864],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4450673, 4450673, 2854958, 2854958, 3767786, 6042263, 6042263, 6042263, 3767786, 6042263, 6042263, 6042263, 3767786, 6470336, 8159815, 4114556, 2175798, 2624519, 2181639]⟩,
⟨29424,115209809064,27112736513,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 117847826, 117847826, 199863520, 199863520, 133115563, 97638214, 97638214, 97638214, 133115563, 97638214, 97638214, 97638214, 133115563, 91348634, 59884715, 100520001, 185497616, 148056724, 175336001],[2091364, 2091364, 2091364, 2091364, 2091364, 2091364, 3329158, 3329158, 1875246, 1875246, 2925705, 4061029, 4061029, 4061029, 2925705, 4061029, 4061029, 4061029, 2925705, 4354504, 6743371, 3939202, 2048766, 2603481, 2171503]⟩,
⟨50208,88193067833,16363406029,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77981940, 77981940, 127720987, 127720987, 93249677, 62394813, 62394813, 62394813, 93249677, 62394813, 62394813, 62394813, 93249677, 58375513, 45614998, 94698049, 173554019, 146335148, 173553584],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5133730, 5133730, 3052707, 3052707, 4258482, 6461990, 6461990, 6461990, 4258482, 6461990, 6461990, 6461990, 4258482, 6917374, 8910578, 4185324, 2193027, 2635389, 2193032]⟩,
⟨47855,87542254962,16836234917,0,0,0,0,[104972636, 104972636, 104972636, 104972636, 104972636, 104972636, 75298711, 75298711, 130894270, 130894270, 90566448, 63945040, 63945040, 63945040, 90566448, 63945040, 63945040, 63945040, 90566448, 59825879, 44654555, 94306194, 174079374, 146219275, 174078939],[3758738, 3758738, 3758738, 3758738, 3758738, 3758738, 5319348, 5319348, 2974486, 2974486, 4394012, 6302831, 6302831, 6302831, 4394012, 6302831, 6302831, 6302831, 4394012, 6750154, 9108845, 4205117, 2186681, 2637934, 2186687]⟩,
⟨47901,88854870953,16196653310,0,0,0,0,[106523985, 106523985, 106523985, 106523985, 106523985, 106523985, 76155985, 76155985, 126601882, 126601882, 91423722, 61848103, 61848103, 61848103, 91423722, 61848103, 61848103, 61848103, 91423722, 57864020, 44961410, 94431389, 173368745, 146256295, 173368310],[3704796, 3704796, 3704796, 3704796, 3704796, 3704796, 5260044, 5260044, 3084042, 3084042, 4350711, 6518119, 6518119, 6518119, 4350711, 6518119, 6518119, 6518119, 4350711, 6983180, 9045500, 4198793, 2195265, 2637121, 2195270]⟩]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 96890531254986438 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 96890531254986438 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 96890531254986438 ≤ 99168983348696768 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![546893098834,81622217027,5195582434,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,915315260],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7480842755,0,254628857],
![0,0,0,0],
![204728986164,515320205634,68726399341,1556261839],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907797543849,68415604821,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1066600317214,96575661822,15899861412,565419033]
  | some i => match i.val with
    | 1 => ![448875089306,136167172094,15899861304,401976795]
    | 3 => ![414177904920,125776892037,18250927255,437366651]
    | 4 => ![414177904920,136167172094,15899861304,437366651]
    | 5 => ![1065610887334,96575661822,15899861412,566026211]
    | 7 => ![1158599395358,96822735319,16822395055,518971750]
    | 9 => ![1046187356944,94958487596,17789606556,577948744]
    | 10 => ![1158196380334,96815504895,16816542704,519174949]
    | 12 => ![1003426657944,96165497884,17355714494,604195839]
    | 13 => ![1179585761624,115674324409,17127108082,510932950]
    | 15 => ![1378921089206,95944303042,16111501756,543691150]
    | 16 => ![1850415405944,119218158478,29607129055,314589903]
    | 17 => ![1128507186574,95944303042,16111501736,543691150]
    | 18 => ![1094030439714,95663900923,16639561855,551570231]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136166392091,15898782885,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 96323350, 99801936, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2887780, 2887780, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4116615, 3969558, 2608408, 2165671]⟩,
⟨67524,125776112034,18249848836,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 102414232, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4131382, 3859123, 2610129, 2165671]⟩,
⟨67524,136166392091,15898782885,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 58649697, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 99801936, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6885762, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4131382, 3969558, 2610129, 2165671]⟩,
⟨52162,96574881819,15898839458,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 141580089, 141580089, 108739325, 69165316, 69165316, 69165316, 118860066, 69165316, 69165316, 69165316, 118860066, 64709882, 47596927, 99750621, 99801936, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2739815, 2739815, 3627765, 5809763, 5809763, 5809763, 3300815, 5809763, 5809763, 5809763, 3300815, 6224307, 8531657, 3971727, 3969558, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368923,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 147771589, 147771589, 113494652, 72190016, 72190016, 72190016, 125270416, 72190016, 72190016, 72190016, 125270416, 67539739, 49891467, 100686778, 100826974, 149051129, 176772234],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2608229, 2608229, 3462415, 5561224, 5561224, 5561224, 3121323, 5561224, 5561224, 5561224, 3121323, 5957320, 8129785, 3932151, 3926224, 2586920, 2154156]⟩,
⟨51492,94957707593,17788587572,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 154262943, 154262943, 117521059, 75361202, 75361202, 75361202, 117521059, 75361202, 75361202, 75361202, 117521059, 70506646, 47117639, 99555074, 101901653, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2500124, 2500124, 3338307, 5315025, 5315025, 5315025, 3338307, 5315025, 5315025, 5315025, 3338307, 5695235, 8622440, 3979994, 3880792, 2592493, 2156921]⟩,
⟨54930,96814724892,16815519286,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 147732313, 147732313, 113464486, 72170829, 72170829, 72170829, 125242631, 72170829, 72170829, 72170829, 125242631, 67521787, 49881522, 100682721, 100820471, 149049929, 176771413],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2608883, 2608883, 3463463, 5562752, 5562752, 5562752, 3122101, 5562752, 5562752, 5562752, 3122101, 5958950, 8131507, 3932323, 3926499, 2586940, 2154166]⟩,
⟨51440,96164717881,17354688162,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 151350916, 151350916, 114573263, 73938605, 73938605, 73938605, 114573263, 73938605, 73938605, 73938605, 114573263, 69175689, 46062496, 99124583, 101419551, 148589181, 176456200],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2548620, 2548620, 3424910, 5422022, 5422022, 5422022, 3424910, 5422022, 5422022, 5422022, 3424910, 5808821, 8822299, 3998193, 3901173, 2594613, 2157973]⟩,
⟨59598,115673544406,17126046094,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 149816645, 149816645, 115065339, 73189076, 73189076, 73189076, 126717152, 73189076, 73189076, 73189076, 126717152, 68474442, 50409317, 100898057, 101165544, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2574172, 2574172, 3407799, 5481691, 5481691, 5481691, 3080814, 5481691, 5481691, 5481691, 3080814, 5872475, 8044410, 3923219, 3911911, 2585880, 2153639]⟩,
⟨49350,95943523039,16110491732,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55328019, 100037092, 100037092, 149707024, 176053996],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 7309660, 3959617, 3959617, 2575997, 2162831]⟩,
⟨29424,119217378475,29606204825,0,0,0,0,[180317223, 180317223, 180317223, 180317223, 180317223, 180317223, 135260962, 135260962, 202924353, 202924353, 172962127, 114107177, 114107177, 114107177, 172962127, 114107177, 114107177, 114107177, 172962127, 106756715, 66962384, 107651602, 115032234, 151110657, 178181228],[2111337, 2111337, 2111337, 2111337, 2111337, 2111337, 2878590, 2878590, 1838276, 1838276, 2200176, 3441116, 3441116, 3441116, 2200176, 3441116, 3441116, 3441116, 2200176, 3696703, 6009728, 3665587, 3408950, 2552621, 2137137]⟩,
⟨50208,95943523039,16110484390,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 123195946, 69859219, 69859219, 69859219, 123195946, 65359085, 49148926, 100037092, 100037092, 148961545, 176053996],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3179409, 5746776, 5746776, 5746776, 3179409, 6157655, 8258338, 3959617, 3959617, 2588412, 2162831]⟩,
⟨47855,95663120920,16638554050,0,0,0,0,[106609864, 106609864, 106609864, 106609864, 106609864, 106609864, 83118061, 83118061, 146544520, 146544520, 112552212, 71590563, 71590563, 71590563, 120819226, 71590563, 71590563, 71590563, 120819226, 66978901, 48298195, 100036733, 100623826, 148858908, 176640729],[3701809, 3701809, 3701809, 3701809, 3701809, 3701809, 4804753, 4804753, 2630791, 2630791, 3495185, 5608946, 5608946, 5608946, 3245958, 5608946, 5608946, 5608946, 3245958, 6008228, 8405621, 3959632, 3934812, 2590121, 2155744]⟩,
⟨47901,96574881819,15898838043,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 81227109, 81227109, 141580089, 141580089, 108739325, 69165316, 69165316, 69165316, 118928274, 69165316, 69165316, 69165316, 118928274, 64709882, 47621342, 99760582, 99801936, 148777249, 175818840],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 4917222, 4917222, 2739815, 2739815, 3627765, 5809763, 5809763, 5809763, 3298905, 5809763, 5809763, 5809763, 3298905, 6224307, 8527032, 3971306, 3969558, 2591481, 2165671]⟩]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 101511318547585072 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 101511318547585072 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 101511318547585072 ≤ 103789770641295402 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![162675148012,55796072149,2213892717,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1157970802],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11604341709,0,284157297],
![0,0,0,0],
![495913627716,1451161509941,137001535604,1511933578],
![7477488931992,0,0,0],
![39829357434116,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491431364,104834488575,17633241109,530133154]
  | some i => match i.val with
    | 1 => ![448875089306,132115998546,16816542579,401976795]
    | 3 => ![414177909986,122026641317,19099516818,437366651]
    | 4 => ![414177909986,132115998546,16816542579,437366651]
    | 5 => ![1065610857602,96815686438,16816542579,566026211]
    | 7 => ![1158599423970,96822735319,16822395109,518971729]
    | 9 => ![1046187356944,94958425188,17789606609,577948744]
    | 10 => ![1158196345492,96815686438,16816542671,519175145]
    | 12 => ![1003426503288,96165497884,17355714579,604195839]
    | 13 => ![1179585767040,97199379795,21031832809,510932929]
    | 15 => ![1660534591146,96815686438,16816542671,519175145]
    | 16 => ![1934228638504,122624349052,37171901809,332336399]
    | 17 => ![1380147108964,96815686438,16816542671,519175145]
    | 18 => ![1346213282424,97715717603,17439641209,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218543,16815464160,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 90334620, 173368745, 145283841, 173368310],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 4071031, 4071031, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4405722, 2195265, 2658477, 2195270]⟩,
⟨67524,122025861314,19098438399,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89985308, 175905383, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4423366, 2164626, 2660746, 2195270]⟩,
⟨67524,132115218543,16815464160,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89985308, 173368745, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4423366, 2195265, 2660746, 2195270]⟩,
⟨52162,96814906435,16815520625,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93761891, 173368745, 146297299, 173368310],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 3052707, 3052707, 4302751, 6461990, 6461990, 6461990, 4302751, 6461990, 6461990, 6461990, 4302751, 6917374, 8975339, 4232610, 2195265, 2636221, 2195270]⟩,
⟨53724,96821955316,16821368977,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94698049, 173375248, 146574125, 173374812],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 3051607, 3051607, 4040445, 6460020, 6460020, 6460020, 4012608, 6460020, 6460020, 6460020, 4012608, 6915305, 8531866, 4185324, 2195186, 2630141, 2195192]⟩,
⟨51492,94957645185,17788587625,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93566345, 170456466, 146239475, 174092759],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 3025777, 3025777, 4370385, 6134739, 6134739, 6134739, 4370385, 6134739, 6134739, 6134739, 4370385, 6573234, 9074280, 4242487, 2230441, 2637490, 2186520]⟩,
⟨54930,96814906435,16815519253,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94693991, 173368745, 146572925, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 4013783, 6461990, 6461990, 6461990, 4013783, 6917374, 8533750, 4185529, 2195265, 2630168, 2195270]⟩,
⟨51440,96164717881,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 93135853, 173967825, 146112177, 173967390],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 3142451, 3142451, 4519279, 6280496, 6280496, 6280496, 4519279, 6280496, 6280496, 6280496, 4519279, 6726688, 9295030, 4264231, 2188029, 2640286, 2188034]⟩,
⟨59598,97198599792,21030770821,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94909328, 178052401, 146636601, 174364446],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2737576, 2737576, 3951448, 5255932, 5255932, 5255932, 3951448, 5255932, 5255932, 5255932, 3951448, 5631612, 8437567, 4176392, 2138693, 2628769, 2183238]⟩,
⟨49350,96814906435,16815532647,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 99751257, 173368745, 148068380, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 6732231, 3971700, 2195265, 2603287, 2195270]⟩,
⟨29424,122623569049,37170977579,0,0,0,0,[188484555, 188484555, 170456466, 188484555, 170456466, 170456466, 141038789, 141038789, 170456466, 202924353, 152253124, 129133695, 129133695, 129133695, 152253124, 129133695, 129133695, 129133695, 152253124, 120815265, 66734872, 102506658, 195985811, 148883164, 175901397],[2012688, 2012688, 2230441, 2012688, 2230441, 2230441, 2751703, 2751703, 2230441, 1838276, 2533595, 3013150, 3013150, 3013150, 2533595, 3013150, 3013150, 3013150, 2533595, 3246069, 6030379, 3855216, 1922083, 2589718, 2164674]⟩,
⟨50208,96814906435,16815525325,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 96928468, 173368745, 147233670, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3841036, 3841036, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3442881, 6461990, 6461990, 6461990, 3442881, 6917374, 7633038, 4091033, 2195265, 2617188, 2195270]⟩,
⟨47855,97714937600,17438633404,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 96586842, 174061077, 147132649, 174060641],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3939929, 3939929, 2952337, 2952337, 3905940, 6252245, 6252245, 6252245, 3524222, 6252245, 6252245, 6252245, 3524222, 6697006, 7758267, 4105476, 2186902, 2618870, 2186908]⟩,
⟨54277,104833708572,17632184266,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 94475477, 174276188, 146508310, 174275752],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2923803, 2923803, 4077038, 6187077, 6187077, 6187077, 4077038, 6187077, 6187077, 6187077, 4077038, 6628536, 8635196, 4196566, 2184304, 2631587, 2184310]⟩]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 100596268066184806 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 100596268066184806 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 100596268066184806 ≤ 102920731394819692 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6248317223,0,277215612],
![0,0,0,0],
![334787140532,86313660721,1534697036,23698895],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1263086595],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12601635931,0,303728863],
![0,0,0,0],
![638222129870,1446752535145,138249361550,1364169803],
![7552964425595,0,0,0],
![39753881940513,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![854651360610,88690029039,16247912428,551527319]
  | some i => match i.val with
    | 1 => ![448875089306,134628998376,16247912314,401976795]
    | 3 => ![414177907548,124352974491,18573124642,437366777]
    | 4 => ![414177907548,133592214709,16482511045,437366777]
    | 5 => ![762962038830,93018469590,16247912428,620578836]
    | 7 => ![854651360610,96595723293,16247912428,551527319]
    | 9 => ![749697960660,90919692297,16247912428,632440875]
    | 10 => ![822464886676,88193745535,18110015277,573821593]
    | 12 => ![725478177840,93789401004,16349197414,655180361]
    | 13 => ![850029383080,115394021190,17186351144,554514620]
    | 15 => ![1071287445540,90631030217,17648213144,493556634]
    | 16 => ![1366379222080,110096163703,28282572644,348740038]
    | 17 => ![880383610503,88193754140,16364423614,534896038]
    | 18 => ![849522686730,88829020143,16630315184,554842122]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134628218373,16246833895,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 91194348, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 91094466, 173368745, 145283841, 173368310],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3690348, 3690348, 4362297, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4367342, 2195265, 2658477, 2195270]⟩,
⟨67524,124352194488,18572046223,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90745154, 175952314, 145180548, 173368310],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4384986, 2164059, 2660746, 2195270]⟩,
⟨67524,133591434706,16481432626,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90745154, 173629410, 145180548, 173368310],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4384986, 2192116, 2660746, 2195270]⟩,
⟨52162,93017689587,16246890474,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 42835987, 93515912, 173368745, 145999873, 173368310],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3287200, 3287200, 4338631, 6926629, 6926629, 6926629, 3591957, 6926629, 6926629, 6926629, 3591957, 7421030, 9503716, 4245034, 2195265, 2642752, 2195270]⟩,
⟨53724,96594943290,16246886296,0,0,0,0,[106618168, 106618168, 106618168, 106618168, 106618168, 106618168, 90920344, 90920344, 119346317, 119346317, 91662885, 58229542, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 45098467, 94438990, 173368745, 146272831, 173368310],[3701521, 3701521, 3701521, 3701521, 3701521, 3701521, 4376137, 4376137, 3287200, 3287200, 4338631, 6936154, 6926629, 6926629, 3591957, 6926629, 6926629, 6926629, 3591957, 7421030, 9017207, 4198409, 2195265, 2636758, 2195270]⟩,
⟨51492,90918912294,16246893444,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 42508690, 93382377, 173368745, 145960386, 173368310],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3287200, 3287200, 4338631, 6926629, 6926629, 6926629, 3591957, 6926629, 6926629, 6926629, 3591957, 7421030, 9577091, 4251779, 2195265, 2643620, 2195270]⟩,
⟨54930,88192965532,18108991859,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 131843652, 131843652, 101261354, 64408836, 64408836, 64408836, 121263597, 64408836, 64408836, 64408836, 121263597, 60259798, 44304252, 94114955, 175437748, 146177012, 174050025],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 2953637, 2953637, 3907861, 6255215, 6255215, 6255215, 3233515, 6255215, 6255215, 6255215, 3233515, 6700125, 9181159, 4214776, 2170274, 2638862, 2187036]⟩,
⟨51440,93788621001,16348171082,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 120026081, 120026081, 92184973, 58635662, 58635662, 58635662, 110394350, 58635662, 58635662, 58635662, 110394350, 54858516, 41911053, 93138545, 173481284, 145888284, 173480849],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3268166, 3268166, 4312260, 6887380, 6887380, 6887380, 3570217, 6887380, 6887380, 6887380, 3570217, 7376680, 9716269, 4264095, 2193906, 2645203, 2193911]⟩,
⟨59598,115393241187,17185289156,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 125644562, 125644562, 96500197, 61380428, 61380428, 61380428, 115561965, 61380428, 61380428, 61380428, 115561965, 57426472, 44984417, 94392458, 174411455, 146259071, 174106165],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 3110847, 3110847, 4109138, 6570922, 6570922, 6570922, 3393163, 6570922, 6570922, 6570922, 3393163, 7039473, 9040751, 4200760, 2182670, 2637060, 2186358]⟩,
⟨49350,90630250214,17647203120,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 128744307, 128744307, 98880930, 62894730, 62894730, 62894730, 118412965, 62894730, 62894730, 62894730, 118412965, 58843227, 50444074, 96619963, 174924635, 146917754, 174556792],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 3908677, 3908677, 3024053, 3024053, 4008493, 6410664, 6410664, 6410664, 3313334, 6410664, 6410664, 6410664, 3313334, 6863449, 8038934, 4104075, 2176472, 2622595, 2180915]⟩,
⟨29424,110095383700,28281648414,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 200115848, 200115848, 153697216, 97761483, 97761483, 97761483, 170456466, 97761483, 97761483, 97761483, 180975124, 91463962, 57725615, 99590785, 186740590, 147796238, 175157794],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2656816, 2656816, 1872199, 1872199, 2509545, 4055818, 4055818, 4055818, 2230441, 4055818, 4055818, 4055818, 2103391, 4348679, 7000987, 3978484, 2033752, 2607819, 2173656]⟩,
⟨50208,88192974137,16363406268,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 120128270, 120128270, 92263457, 58685584, 58685584, 58685584, 110488338, 58685584, 58685584, 58685584, 110488338, 54905222, 45733426, 94698049, 173498202, 146349435, 173497767],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 4966179, 4966179, 3265305, 3265305, 4308296, 6881625, 6881625, 6881625, 3566949, 6881625, 6881625, 6881625, 3566949, 7370013, 8886130, 4185324, 2193701, 2635076, 2193706]⟩,
⟨47855,88828240140,16629307379,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 121912778, 121912778, 93634033, 59557360, 59557360, 59557360, 112129645, 59557360, 59557360, 59557360, 112129645, 55720841, 44971914, 94387357, 173793637, 146257563, 173793202],[3723768, 3723768, 3723768, 3723768, 3723768, 3723768, 4403696, 4403696, 3215338, 3215338, 4239068, 6781113, 6781113, 6781113, 3509878, 6781113, 6781113, 6781113, 3509878, 7258911, 9043332, 4201017, 2190133, 2637093, 2190138]⟩,
⟨47901,88689249036,16246889059,0,0,0,0,[106618168, 106618168, 106618168, 106618168, 106618168, 106618168, 80404006, 89208722, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 45098467, 94438990, 173368745, 146272831, 173368310],[3701521, 3701521, 3701521, 3701521, 3701521, 3701521, 4966179, 4462592, 3287200, 3287200, 4338631, 6926629, 6926629, 6926629, 3591957, 6926629, 6926629, 6926629, 3591957, 7421030, 9017207, 4198409, 2195265, 2636758, 2195270]⟩]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 96054101896113756 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 96054101896113756 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 96054101896113756 ≤ 98332553989824086 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277215612],
![0,0,0,0],
![676750697120,115987024000,2773551873,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1156093515],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7802389000,193739150,262012674],
![0,0,0,0],
![389291882552,506573974951,70813465358,1329640518],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,908538456890,68393542986,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817339094080,94670608670,19625969849,577849510]
  | some i => match i.val with
    | 1 => ![448875089306,135445541880,16063148849,401976795]
    | 3 => ![414177904920,125108864811,18402085227,437366620]
    | 4 => ![414177904920,135445541880,16063148849,437366620]
    | 5 => ![762962038830,94974755204,16063148849,620578836]
    | 7 => ![850029284400,97234409568,16108502233,554514687]
    | 9 => ![749697960660,94974755204,16063148849,632440875]
    | 10 => ![822464911410,94442062758,16699989347,573821593]
    | 12 => ![725478177840,95159200959,16063148849,655180361]
    | 13 => ![850029383080,94442062758,21614599949,554514687]
    | 15 => ![1501516314518,94442339134,16241631449,539166087]
    | 16 => ![1885470806280,132588702628,32767561961,273903814]
    | 17 => ![1239501432150,94442339134,16241631449,539166087]
    | 18 => ![1124593675260,94749704156,18894021449,458673648]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135444761877,16062070430,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 126420753, 126420753, 97096344, 54538404, 54538404, 54538404, 116275869, 54538404, 54538404, 54538404, 117471790, 54538404, 39196622, 96323350, 99826450, 147760845, 175818840],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3089114, 3089114, 4083936, 7422375, 7422375, 7422375, 3373173, 7422375, 7422375, 7422375, 3339687, 7422375, 10401654, 4116615, 3968521, 2608408, 2165671]⟩,
⟨67524,125108084808,18401006808,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 142118315, 142118315, 109152719, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 95974038, 102425268, 147657552, 175818840],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 2727995, 2727995, 3613390, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4131382, 3858657, 2610129, 2165671]⟩,
⟨67524,135444761877,16062070430,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 126420753, 126420753, 97096344, 52960399, 52960399, 52960399, 116275869, 52960399, 52960399, 52960399, 117471790, 52960399, 38340451, 95974038, 99826450, 147657552, 175818840],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3089114, 3089114, 4083936, 7647630, 7647630, 7647630, 3373173, 7647630, 7647630, 7647630, 3339687, 7647630, 10640934, 4131382, 3968521, 2610129, 2165671]⟩,
⟨52162,94973975201,16062126895,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 45131632, 98744796, 99826450, 148476877, 175818840],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3089114, 3089114, 4083936, 6527205, 6527205, 6527205, 3373173, 6527205, 6527205, 6527205, 3339687, 6917374, 9010361, 4014248, 3968521, 2596484, 2165671]⟩,
⟨53724,97233629565,16107476101,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 126725139, 126725139, 97330125, 61908300, 61908300, 61908300, 116555829, 61908300, 61908300, 61908300, 117751750, 58514634, 47280062, 99621342, 99876842, 148736075, 175869233],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 3080591, 3080591, 4074053, 6511939, 6511939, 6511939, 3365334, 6511939, 6511939, 6511939, 3331848, 6901334, 8591675, 3977192, 3966391, 2592167, 2165063]⟩,
⟨51492,94973975201,16062129865,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 44804335, 98611261, 99826450, 148437390, 175818840],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3089114, 3089114, 4083936, 6527205, 6527205, 6527205, 3373173, 6527205, 6527205, 6527205, 3339687, 6917374, 9077926, 4019893, 3968521, 2597141, 2165671]⟩,
⟨54930,94441282755,16698965929,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 130694852, 130694852, 100379029, 63847603, 63847603, 63847603, 120206985, 63847603, 63847603, 63847603, 121402906, 60329012, 46599897, 99343839, 100534050, 148654016, 176500555],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 2978866, 2978866, 3945161, 6312835, 6312835, 6312835, 3263101, 6312835, 6312835, 6312835, 3229615, 6692145, 8720507, 3988924, 3938608, 2593534, 2157437]⟩,
⟨51440,95158420956,16062122517,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 44206698, 98367429, 99826450, 148365288, 175818840],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3089114, 3089114, 4083936, 6527205, 6527205, 6527205, 3373173, 6527205, 6527205, 6527205, 3339687, 6917374, 9201298, 4030201, 3968521, 2598342, 2165671]⟩,
⟨59598,94441282755,21613537961,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 163678814, 163678814, 125712072, 69436963, 69436963, 69436963, 150544086, 69436963, 69436963, 69436963, 151740007, 69436963, 47280062, 99621342, 105994729, 148736075, 176556695],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4966179, 4966179, 2343314, 2343314, 3108957, 5785105, 5785105, 5785105, 2562057, 5785105, 5785105, 5785105, 2542140, 5785105, 8591675, 3977192, 3723199, 2592167, 2156759]⟩,
⟨49350,94441559131,16240621425,0,0,0,0,[109004182, 109004182, 109004182, 109004182, 109004182, 109004182, 80404006, 80404006, 127618624, 127618624, 98016359, 62344790, 62344790, 62344790, 117377615, 62344790, 62344790, 62344790, 118573535, 58923006, 63355842, 100024764, 100024764, 150675544, 176017154],[3618555, 3618555, 3618555, 3618555, 3618555, 3618555, 4966179, 4966179, 3055573, 3055573, 4045043, 6467125, 6467125, 6467125, 3342324, 6467125, 6467125, 6467125, 3308838, 6854251, 6363323, 3960138, 3960138, 2559868, 2163276]⟩,
⟨29424,132587922625,32766637731,0,0,0,0,[202924353, 219916467, 202924353, 219916467, 202924353, 202924353, 192042816, 192042816, 202924353, 202924353, 183201567, 116528168, 116528168, 116528168, 202924353, 116528168, 116528168, 116528168, 202924353, 109616045, 72830115, 110045599, 118386909, 151818572, 178665537],[1838276, 1698340, 1838276, 1698340, 1838276, 1838276, 1969709, 1969709, 1838276, 1838276, 2076499, 3366109, 3366109, 3366109, 1838276, 3366109, 3366109, 3366109, 1838276, 3597280, 5510267, 3582344, 3314063, 2540832, 2131287]⟩,
⟨50208,94441559131,16240614103,0,0,0,0,[109004182, 109004182, 109004182, 109004182, 109004182, 109004182, 80404006, 80404006, 127618624, 127618624, 98016359, 62344790, 62344790, 62344790, 117377615, 62344790, 62344790, 62344790, 118573535, 58923006, 56890489, 100024764, 100024764, 149895529, 176017154],[3618555, 3618555, 3618555, 3618555, 3618555, 3618555, 4966179, 4966179, 3055573, 3055573, 4045043, 6467125, 6467125, 6467125, 3342324, 6467125, 6467125, 6467125, 3308838, 6854251, 7108430, 3960138, 3960138, 2572858, 2163276]⟩,
⟨47855,94748924153,18893013644,0,0,0,0,[126805456, 126805456, 126805456, 126805456, 126805456, 126805456, 87626273, 87626273, 145419898, 145419898, 111688471, 71041150, 71041150, 71041150, 133750391, 71041150, 71041150, 71041150, 134946312, 67059171, 54055080, 102385505, 102971864, 149553450, 177115889],[3078342, 3078342, 3078342, 3078342, 3078342, 3078342, 4542521, 4542521, 2655489, 2655489, 3525218, 5652684, 5652684, 5652684, 2911763, 5652684, 5652684, 5652684, 2885500, 6000942, 7491368, 3860338, 3835549, 2578555, 2150005]⟩,
⟨54277,94669828667,19624913006,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 86950954, 86950954, 150332303, 150332303, 115461400, 67950230, 67950230, 67950230, 138268591, 67950230, 67950230, 67950230, 139464511, 67950230, 46473412, 99292234, 103785140, 148638756, 176490116],[3878180, 3878180, 3878180, 3878180, 3878180, 3878180, 4576781, 4576781, 2565584, 2565584, 3395978, 5920059, 5920059, 5920059, 2812539, 5920059, 5920059, 5920059, 2786275, 5920059, 8744465, 3991105, 3801168, 2593788, 2157563]⟩]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 99409487775641495 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 99409487775641495 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 99409487775641495 ≤ 101733951104276381 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![932497502806,101978519998,5957589723,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823041361],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514215,0,237471635],
![0,0,0,0],
![0,489860256170,73420957658,1449624293],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,911740568006,62042357940,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491431364,104834488575,17633240785,530133154]
  | some i => match i.val with
    | 1 => ![448875076696,132115998545,16816542649,401976795]
    | 3 => ![414177910492,122026641315,19099516849,437366651]
    | 4 => ![414177910492,132115998545,16816542649,437366651]
    | 5 => ![1065610887334,96815612698,16816542649,566026211]
    | 7 => ![1158599395122,96822735319,16822394848,518972017]
    | 9 => ![1046187356944,94958473265,17789606578,577948744]
    | 10 => ![1158196345492,96815612698,16816542649,519175417]
    | 12 => ![1003426532794,96165497884,17355714649,604195839]
    | 13 => ![1179585761624,97199379795,21031832721,512359717]
    | 15 => ![1660534575157,96815612698,16816542649,519175417]
    | 16 => ![2302476159944,128646463826,32508270656,273903814]
    | 17 => ![1380147108964,96815612698,16816542649,519175417]
    | 18 => ![1346213296342,97715717603,17439641003,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464230,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 152846456, 152846456, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 106883322, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2523714, 2523714, 3341911, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 3854381, 3692301, 2608408, 2165671]⟩,
⟨67524,122025861312,19098438430,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 168168430, 168168430, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 109419960, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2268545, 2268545, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3604098, 2610129, 2165671]⟩,
⟨67524,132115218542,16815464230,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 152846456, 152846456, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106883322, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2523714, 2523714, 3341911, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3692301, 2610129, 2165671]⟩,
⟨52162,96814832695,16815520695,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 105953667, 106883322, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 3724626, 3692301, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368716,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 152885732, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69867060, 54354662, 106889824, 106889824, 149051129, 175825342],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2523060, 2523060, 3341066, 5362333, 5362333, 5362333, 2760964, 5362333, 5362333, 5362333, 2760964, 5746152, 7448604, 3692075, 3692075, 2586920, 2165593]⟩,
⟨51492,94957693262,17788587594,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 105758120, 107964504, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2414954, 2414954, 3201467, 5142195, 5142195, 5142195, 2684399, 5142195, 5142195, 5142195, 2684399, 5509155, 7859814, 3731426, 3654706, 2592493, 2156921]⟩,
⟨54930,96814832695,16815519231,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 106883322, 106883322, 149049929, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7450023, 3692301, 3692301, 2586940, 2165671]⟩,
⟨51440,96164717881,17354688317,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 105327629, 107482402, 148589181, 176417920],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2463450, 2463450, 3264092, 5240606, 5240606, 5240606, 2749136, 5240606, 5240606, 5240606, 2749136, 5615111, 8026073, 3746395, 3671470, 2594613, 2158435]⟩,
⟨59598,97198599792,21030770733,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 170456466, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 107101103, 111566977, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2101436, 2230441, 2793827, 4764088, 4764088, 4764088, 2516168, 4764088, 4764088, 4764088, 2516168, 4824292, 7374683, 3684728, 3529443, 2585880, 2153639]⟩,
⟨49350,96814832695,16815532625,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66740172, 106883322, 106883322, 150545384, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6029898, 3692301, 3692301, 2562035, 2165671]⟩,
⟨29424,128645683823,32507346426,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166424662, 166424662, 202924353, 202924353, 198277555, 126117487, 126117487, 126117487, 202924353, 126117487, 126117487, 126117487, 202924353, 117993354, 82580408, 118405747, 124318575, 152456436, 179101922],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2297586, 2297586, 1838276, 1838276, 1894403, 3097605, 3097605, 3097605, 1838276, 3097605, 3097605, 3097605, 1838276, 3325083, 4836731, 3313536, 3147975, 2530209, 2126016]⟩,
⟨50208,96814832695,16815525303,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59821462, 106883322, 106883322, 149710674, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3841036, 3841036, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6750663, 3692301, 3692301, 2575936, 2165671]⟩,
⟨47855,97714937600,17438633198,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 157028323, 157028323, 120604206, 76712143, 76712143, 76712143, 144427259, 76712143, 76712143, 76712143, 144427259, 71770564, 58984132, 107575653, 107575653, 149609653, 176511171],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3939929, 3939929, 2454070, 2454070, 3251978, 5221571, 5221571, 5221571, 2677289, 5221571, 5221571, 5221571, 2677289, 5594616, 6847204, 3668227, 3668227, 2577619, 2157309]⟩,
⟨54277,104833708572,17632183942,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158327651, 158327651, 121602143, 77346897, 77346897, 77346897, 145622320, 77346897, 77346897, 77346897, 145622320, 72364428, 53809135, 106667253, 107790764, 148985314, 176726282],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2432431, 2432431, 3224036, 5177661, 5177661, 5177661, 2651044, 5177661, 5177661, 5177661, 2651044, 5547340, 7526476, 3699814, 3660748, 2588016, 2154711]⟩]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 103955254370464144 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 103955254370464144 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 103955254370464144 ≤ 106279717699099030 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![932497502806,102849998327,6662630605,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798525979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471635],
![0,0,0,0],
![0,488988777842,72715916776,1474139675],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,912612046334,62747398822,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1109638450054,95944134370,16111501750,543690517]
  | some i => match i.val with
    | 1 => ![448875076696,135231850314,16111501750,401976795]
    | 3 => ![414177910492,124911046341,18446846749,437366651]
    | 4 => ![414177910492,135231850314,16111501750,437366651]
    | 5 => ![1065610887334,95944134370,16111501750,566026211]
    | 7 => ![1158599395122,96822735319,16822394855,518972017]
    | 9 => ![1046187356944,94958473265,17789606591,577948744]
    | 10 => ![1158196345492,96815504895,16816542797,519175417]
    | 12 => ![1003426657944,96165497884,17355714649,604195839]
    | 13 => ![1179585761624,115674324409,17127108349,512359717]
    | 15 => ![1378921101474,95944134370,16111501756,543690517]
    | 16 => ![1974588560914,122485350204,28034550684,332336399]
    | 17 => ![1128507186574,95944134370,16111501750,543690517]
    | 18 => ![1090899038884,95607705937,16719937151,553151270]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135231070311,16110423331,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 146945235, 152846456, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 106099943, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2621991, 2523714, 3341911, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 3854381, 3719540, 2608408, 2165671]⟩,
⟨67524,124910266338,18445768330,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 168519912, 168519912, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 108694771, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2262692, 2262692, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3629314, 2610129, 2165671]⟩,
⟨67524,135231070311,16110423331,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 152846456, 152846456, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106099943, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2523714, 2523714, 3341911, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3719540, 2610129, 2165671]⟩,
⟨52162,95943354367,16110479796,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 105953667, 106099943, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 3724626, 3719540, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368723,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 106889824, 106889824, 149051129, 176608721],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2444257, 2444257, 3239307, 5201658, 5201658, 5201658, 2665387, 5201658, 5201658, 5201658, 2665387, 5573177, 7448604, 3692075, 3692075, 2586920, 2156131]⟩,
⟨51492,94957693262,17788587607,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 105758120, 107964504, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2336152, 2336152, 3099708, 5078891, 5078891, 5078891, 2684399, 5078891, 5078891, 5078891, 2684399, 5339543, 7859814, 3731426, 3654706, 2592493, 2156921]⟩,
⟨54930,96814724892,16815519379,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 106883322, 106883322, 149049929, 176602219],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2444911, 2444911, 3240152, 5202986, 5202986, 5202986, 2666180, 5202986, 5202986, 5202986, 2666180, 5574606, 7450023, 3692301, 3692301, 2586940, 2156209]⟩,
⟨51440,96164717881,17354688317,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 105327629, 107482402, 148589181, 176456200],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2384648, 2384648, 3162332, 5190364, 5190364, 5190364, 2749136, 5190364, 5190364, 5190364, 2749136, 5442941, 8026073, 3746395, 3671470, 2594613, 2157973]⟩,
⟨59598,115673544406,17126046361,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 107101103, 107228395, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2410199, 2410199, 3195327, 5132546, 5132546, 5132546, 2624080, 5132546, 5132546, 5132546, 2624080, 5498767, 7374683, 3684728, 3680302, 2585880, 2153639]⟩,
⟨49350,95943354367,16110491732,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 106099943, 106099943, 149707024, 175818840],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6754151, 3719540, 3719540, 2575997, 2165671]⟩,
⟨29424,122484570201,28033626454,0,0,0,0,[188151277, 188151277, 188151277, 188151277, 188151277, 170456466, 143821088, 143821088, 202924353, 202924353, 178851374, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 115104756, 119347775, 151480319, 178434126],[2016713, 2016713, 2016713, 2016713, 2016713, 2230441, 2690601, 2690601, 1838276, 1838276, 2129043, 3453148, 3453148, 3453148, 1838276, 3453148, 3453148, 3453148, 1838276, 3707960, 5378157, 3406429, 3287159, 2546465, 2134082]⟩,
⟨50208,95943354367,16110484404,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 106099943, 106099943, 148961545, 175818840],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7554599, 3719540, 3719540, 2588412, 2165671]⟩,
⟨47855,95606925934,16718929346,0,0,0,0,[106304716, 106304716, 106304716, 106304716, 106304716, 106304716, 82902190, 82902190, 156929915, 156929915, 120528624, 76664068, 76664068, 76664068, 144336747, 76664068, 76664068, 76664068, 144336747, 71725585, 52684120, 106208254, 106775982, 148849586, 176494879],[3712420, 3712420, 3712420, 3712420, 3712420, 3712420, 4817592, 4817592, 2455709, 2455709, 3254095, 5224897, 5224897, 5224897, 2679276, 5224897, 5224897, 5224897, 2679276, 5598197, 7687068, 3715774, 3696033, 2590277, 2157506]⟩,
⟨47901,95943354367,16110478381,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 84194029, 84194029, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53146525, 106099943, 106099943, 148905373, 175818840],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4740757, 4740757, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7621061, 3719540, 3719540, 2589348, 2165671]⟩]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 102705889286052508 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 102705889286052508 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 102705889286052508 ≤ 104984341379762838 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78786113327,0,0,539690231],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250400406655,36107002346,0,304798668],
![0,0,0,0],
![991296152218,100758366174,5044391812,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,768163275],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8789503518,0,237471635],
![0,0,0,0],
![0,487632739435,72301417446,1488552469],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,911435282538,63880677746,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817338978291,87379797079,21055483172,577849530]
  | some i => match i.val with
    | 1 => ![448875076696,131256787862,17010960956,401976795]
    | 3 => ![414177910492,121231253152,19279493704,437366635]
    | 4 => ![414177910492,129271968267,17460076921,437366635]
    | 5 => ![762962092397,89479119019,17010960974,628261854]
    | 7 => ![836874726973,89806962121,17729740534,563016866]
    | 9 => ![749698014227,89413738540,17010960974,639641514]
    | 10 => ![822464897153,87351808879,18300111022,573821593]
    | 12 => ![725478231407,90620452672,17010960974,664193748]
    | 13 => ![850029292577,87201081934,23145100472,558873159]
    | 15 => ![1545774818237,87009119814,17729740534,563016866]
    | 16 => ![2067599246387,124517695930,32992083272,332336399]
    | 17 => ![1267772447197,87009119814,17729740534,563016866]
    | 18 => ![1184949029897,89595579479,19478856872,507203395]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131256007859,17009882537,140361184,2766584,103142248,3828346,[65825995, 65825995, 65825995, 65825995, 65825995, 65825995, 53637224, 53637224, 148022447, 148022447, 113687309, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 104840744, 147760845, 175818840],[6112880, 6112880, 6112880, 6112880, 6112880, 6112880, 7551015, 7551015, 2604052, 2604052, 3455716, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 3854381, 3763325, 2608408, 2165671]⟩,
⟨67524,121230473149,19278415285,129511539,3004853,95169554,4165391,[61497506, 61497506, 61497506, 61497506, 61497506, 61497506, 51245306, 51245306, 163247499, 163247499, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 107361336, 147657552, 175818840],[6557424, 6557424, 6557424, 6557424, 6557424, 6557424, 7912683, 7912683, 2350497, 2350497, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3675680, 2610129, 2165671]⟩,
⟨67524,129271188264,17458998502,129511539,3004853,95169554,4165391,[61497506, 61497506, 61497506, 61497506, 61497506, 61497506, 51245306, 51245306, 151036648, 151036648, 116002340, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 105339762, 147657552, 175818840],[6557424, 6557424, 6557424, 6557424, 6557424, 6557424, 7912683, 7912683, 2553854, 2553854, 3380832, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3745973, 2610129, 2165671]⟩,
⟨52162,89478339016,17009939020,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69858154, 69858154, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 136144062, 72312544, 72312544, 72312544, 136144062, 67654374, 49465985, 104840744, 104840744, 148461333, 175818840],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5746873, 5746873, 2604052, 2604052, 3455716, 5551470, 5551470, 5551470, 2859196, 5551470, 5551470, 5551470, 2859196, 5946914, 8203447, 3763325, 3763325, 2596743, 2165671]⟩,
⟨53724,89806182118,17728714402,0,0,0,0,[104400536, 104400536, 104400536, 104400536, 104400536, 104400536, 74953474, 74953474, 146945235, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 51289820, 105639388, 105639388, 148681370, 176519269],[3778631, 3778631, 3778631, 3778631, 3778631, 3778631, 5343231, 5343231, 2621991, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7905669, 3735554, 3735554, 2593078, 2157211]⟩,
⟨51492,89412958537,17009941990,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68943771, 68943771, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 136144062, 72312544, 72312544, 72312544, 136144062, 67654374, 49138688, 104761741, 104840744, 148421846, 175818840],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5829873, 5829873, 2604052, 2604052, 3455716, 5551470, 5551470, 5551470, 2859196, 5551470, 5551470, 5551470, 2859196, 5946914, 8260110, 3766072, 3763325, 2597400, 2165671]⟩,
⟨54930,87351028876,18299087604,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73960105, 73960105, 156674460, 156674460, 120332412, 76539265, 76539265, 76539265, 142297079, 76539265, 76539265, 76539265, 142297079, 71608822, 50934250, 105494318, 106273133, 148638472, 176489921],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5420310, 5420310, 2459963, 2459963, 3259589, 5233530, 5233530, 5233530, 2724069, 5233530, 5233530, 5233530, 2724069, 5607492, 7961697, 3740599, 3713518, 2593793, 2157566]⟩,
⟨51440,90619672669,17009934642,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67274126, 67274126, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 135611101, 72312544, 72312544, 72312544, 135611101, 67654374, 48541050, 104517908, 104840744, 148349744, 175818840],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5981430, 5981430, 2604052, 2604052, 3455716, 5551470, 5551470, 5551470, 2870900, 5551470, 5551470, 5551470, 2870900, 5946914, 8363577, 3774550, 3763325, 2598601, 2165671]⟩,
⟨59598,87200301931,23144038484,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75860310, 75860310, 189191168, 189191168, 144197285, 78825965, 78825965, 78825965, 144197285, 78825965, 78825965, 78825965, 144197285, 78825965, 51614415, 105771821, 111656455, 148720531, 176546060],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5280498, 5280498, 2004153, 2004153, 2682339, 5075343, 5075343, 5075343, 2682339, 5075343, 5075343, 5075343, 2682339, 5075343, 7854523, 3730950, 3526332, 2592426, 2156888]⟩,
⟨49350,87008339811,17728730510,0,0,0,0,[105310221, 105310221, 105310221, 105310221, 105310221, 105310221, 109442752, 109442752, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68782293, 105639388, 105639388, 150791757, 176617484],[3747000, 3747000, 3747000, 3747000, 3747000, 3747000, 3603305, 3603305, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 5844531, 3735554, 3735554, 2557932, 2156025]⟩,
⟨29424,124516915927,32991159042,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 159795916, 159795916, 202924353, 202924353, 196064228, 124709666, 124709666, 124709666, 202924353, 124709666, 124709666, 124709666, 170456466, 116676221, 81658582, 118029648, 122597547, 152345222, 179025836],[2230441, 1838276, 2230441, 2230441, 1838276, 2230441, 2407979, 2407979, 1838276, 1838276, 1921136, 3137024, 3137024, 3137024, 1838276, 3137024, 3137024, 3137024, 2230441, 3361963, 4891559, 3324067, 3196164, 2532061, 2126935]⟩,
⟨50208,87008339811,17728723188,0,0,0,0,[105310221, 105310221, 105310221, 105310221, 105310221, 105310221, 104658267, 104658267, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61922444, 105639388, 105639388, 149964147, 176617484],[3747000, 3747000, 3747000, 3747000, 3747000, 3747000, 3769670, 3769670, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6510487, 3735554, 3735554, 2571715, 2156025]⟩,
⟨47855,89594799476,19477849067,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 98948665, 98948665, 164585506, 164585506, 126408422, 80404006, 80404006, 80404006, 151377987, 80404006, 80404006, 80404006, 151377987, 75224606, 59878731, 107582851, 107582851, 149717583, 177228178],[3404045, 3404045, 3404045, 3404045, 3404045, 3404045, 4005630, 4005630, 2328215, 2328215, 3089459, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 6744061, 3667977, 3667977, 2575821, 2148649]⟩,
⟨54277,87379017076,21054426329,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 73606740, 73606740, 175166891, 175166891, 134535362, 77594042, 77594042, 77594042, 141943714, 77594042, 77594042, 77594042, 141943714, 77594042, 50807765, 105442713, 109334658, 148623212, 176479481],[3878180, 3878180, 3878180, 3878180, 3878180, 3878180, 5448441, 5448441, 2173546, 2173546, 2894524, 5160564, 5160564, 5160564, 2731830, 5160564, 5160564, 5160564, 2731830, 5160564, 7981627, 3742393, 3607064, 2594047, 2157692]⟩]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 101555681682814537 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 101555681682814537 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 101555681682814537 ≤ 103880145011449423 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13464777541,0,228520089],
![0,0,0,0],
![61453573246,58524994193,802259875,124991918],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1140028577],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11604143976,0,284153396],
![0,0,0,0],
![495913627716,1451161509941,137001535604,1491847514],
![7391752204988,0,0,0],
![39915094161120,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592802751,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,125877440188,18228175421,401976795]
    | 3 => ![414177909986,117441177483,20137095951,437366533]
    | 4 => ![414177909986,125877440188,18228175421,437366533]
    | 5 => ![1379631216054,105702313544,18228175513,532771912]
    | 7 => ![1510346136990,105721166681,18242680721,476911612]
    | 9 => ![1353569987976,103690560373,20647662414,544698712]
    | 10 => ![1509145258740,105702313544,18228175513,477371512]
    | 12 => ![1289118834180,104306820739,20338341469,574195312]
    | 13 => ![1519429815210,105865194875,19200292441,473839315]
    | 15 => ![2543711780460,105701462579,18228484465,477336043]
    | 16 => ![2967081712950,141119357951,47101905051,332336399]
    | 17 => ![2175865809030,105701462579,18228484465,477336043]
    | 18 => ![2116460814900,108232294538,19903342551,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097002,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89471470, 173368745, 145283841, 173368310],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4449320, 2195265, 2658477, 2195270]⟩,
⟨67524,117440397480,20136017532,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 53389890, 66513043, 56909178, 56909178, 53389890, 66513043, 54424538, 36044806, 89122158, 175489768, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7586321, 6050515, 7106025, 7106025, 7586321, 6050515, 7438629, 11330475, 4466964, 2169646, 2660746, 2195270]⟩,
⟨67524,125876660185,18227097002,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 173368745, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨52162,105701533541,18227153559,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93916747, 173368745, 146598328, 173368310],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4224788, 2195265, 2629610, 2195270]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 95232712, 173384862, 146987465, 173384427],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 4038560, 6457107, 6457107, 6457107, 3641124, 6457107, 6457107, 6457107, 3641124, 6912245, 7947887, 4162721, 2195070, 2621288, 2195075]⟩,
⟨51492,103689780370,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93654377, 176057064, 146520744, 174285184],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5709492, 5709492, 5709492, 4064865, 5709492, 5709492, 5709492, 4064865, 6115489, 8615674, 4238040, 2162794, 2631314, 2184196]⟩,
⟨54930,105701533541,18227152095,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 95220622, 173368745, 146983890, 173368310],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 4041720, 6461990, 6461990, 6461990, 3644002, 6461990, 6461990, 6461990, 3644002, 6917374, 7952556, 4163232, 2195265, 2621348, 2195270]⟩,
⟨51440,104306040736,20337315137,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 93005518, 175713374, 146328874, 174153919],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5796322, 5796322, 5796322, 4265820, 5796322, 5796322, 5796322, 4265820, 6210084, 8921313, 4270814, 2166945, 2635527, 2185781]⟩,
⟨59598,105864414872,19199230453,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95324162, 174448875, 147014507, 174448440],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3829884, 6135021, 6135021, 6135021, 3619350, 6135021, 6135021, 6135021, 3619350, 6573569, 7912568, 4158855, 2182218, 2620838, 2182224]⟩,
⟨49350,105700682576,18227474441,0,0,0,0,[122332294, 122332294, 122332294, 122332294, 122332294, 122332294, 112521418, 112521418, 127723032, 127723032, 98096544, 62395826, 62395826, 62395826, 117473639, 62395826, 62395826, 62395826, 117473639, 58376461, 76520723, 105636071, 173369088, 150063782, 173368653],[3203592, 3203592, 3203592, 3203592, 3203592, 3203592, 3496255, 3496255, 3052649, 3052649, 4041653, 6461886, 6461886, 6461886, 3339635, 6461886, 6461886, 6461886, 3339635, 6917265, 5234813, 3735670, 2195261, 2570056, 2195266]⟩,
⟨29424,141118577948,47100980821,0,0,0,0,[170456466, 222633370, 202924353, 202924353, 222633370, 202924353, 202924353, 170456466, 245503829, 170456466, 170456466, 157062778, 157062778, 157062778, 170456466, 157062778, 157062778, 157062778, 202924353, 146945235, 86967597, 109898329, 205450667, 151324149, 177571359],[2230441, 1675965, 1838276, 1838276, 1675965, 1838276, 1838276, 2230441, 1487618, 2230441, 2230441, 2453496, 2453496, 2453496, 2230441, 2453496, 2453496, 2453496, 1838276, 2621991, 4575791, 3587464, 1817471, 2549066, 2144503]⟩,
⟨50208,105700682576,18227467119,0,0,0,0,[122332294, 122332294, 122332294, 122332294, 122332294, 122332294, 112521418, 112521418, 127723032, 127723032, 98096544, 62395826, 62395826, 62395826, 117473639, 62395826, 62395826, 62395826, 117473639, 58376461, 67443935, 101932800, 173369088, 148968709, 173368653],[3203592, 3203592, 3203592, 3203592, 3203592, 3203592, 3496255, 3496255, 3052649, 3052649, 4041653, 6461886, 6461886, 6461886, 3339635, 6461886, 6461886, 6461886, 3339635, 6917265, 5966016, 3879476, 2195261, 2588293, 2195266]⟩,
⟨47855,108231514535,19902334746,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 101334744, 175230042, 148791861, 175229606],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2797274, 2797274, 3697638, 5925784, 5925784, 5925784, 3050151, 5925784, 5925784, 5925784, 3050151, 6347079, 6099074, 3904758, 2172783, 2591238, 2172788]⟩,
⟨60285,106576097564,21591714366,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 95776057, 177107220, 147148134, 174714403],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 2954800, 2954800, 3511754, 5462799, 5462799, 5462799, 3511754, 5462799, 5462799, 5462799, 3511754, 5852322, 7738043, 4139751, 2150110, 2618612, 2179011]⟩]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 106303900911091416 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 106303900911091416 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 106303900911091416 ≤ 108695590771688056 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13464777541,0,228520089],
![0,0,0,0],
![61453573246,59500587206,1545619981,124991918],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119264241],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11604341709,0,284157297],
![0,0,0,0],
![495913627716,1451161509941,137001535604,1512661797],
![7391752204988,0,0,0],
![39915094161120,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244198784,105021936321,17709998268,493750764]
  | some i => match i.val with
    | 1 => ![448875089306,129162639614,17484815315,401976795]
    | 3 => ![414177909986,119292659094,19718149982,437366533]
    | 4 => ![414177909986,129162639614,17484815315,437366533]
    | 5 => ![1379631216054,104726522798,17484815407,532718064]
    | 7 => ![1510346136990,105721166681,18242680287,476911397]
    | 9 => ![1353569987976,103690560373,20647662645,544644864]
    | 10 => ![1509145258740,105702129349,18228175715,477317664]
    | 12 => ![1289118834180,104306820739,20338341318,574141464]
    | 13 => ![1519429815210,105865194875,19200292511,473839315]
    | 15 => ![1955314180020,104726522798,17484815407,498132099]
    | 16 => ![2503274934660,132459048250,38935279245,332336399]
    | 17 => ![1565645320740,104726522798,17484815407,498132099]
    | 18 => ![1571218888706,105631767939,18174577115,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161859611,17483736896,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89471470, 173368745, 145283841, 173368310],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4449320, 2195265, 2658477, 2195270]⟩,
⟨67524,119291879091,19717071563,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 175850228, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4466964, 2165292, 2660746, 2195270]⟩,
⟨67524,129161859611,17483736896,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 170456466, 145180548, 173368310],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4466964, 2230441, 2660746, 2195270]⟩,
⟨52162,104725742795,17483793453,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93916747, 173368745, 146598328, 173368310],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4224788, 2195265, 2629610, 2195270]⟩,
⟨53724,105720386678,18241654155,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 95232712, 174210817, 146987465, 174210382],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 3876573, 6206881, 6206881, 6206881, 3641124, 6206881, 6206881, 6206881, 3641124, 6649343, 7947887, 4162721, 2185094, 2621288, 2185099]⟩,
⟨51492,103689780370,20646643661,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 93654377, 176883020, 146520744, 174285184],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5515466, 5515466, 5515466, 4064865, 5515466, 5515466, 5515466, 4064865, 5908506, 8615674, 4238040, 2152818, 2631314, 2184196]⟩,
⟨54930,105701349346,18227152297,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 95220622, 174194701, 146983890, 174194266],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 3879733, 6211763, 6211763, 6211763, 3644002, 6211763, 6211763, 6211763, 3644002, 6654473, 7952556, 4163232, 2185289, 2621348, 2185294]⟩,
⟨51440,104306040736,20337314986,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 93005518, 170456466, 146328874, 174153919],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5596203, 5596203, 5596203, 4265820, 5596203, 5596203, 5596203, 4265820, 5994634, 8921313, 4270814, 2230441, 2635527, 2185781]⟩,
⟨59598,105864414872,19199230523,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 95324162, 146945235, 147014507, 174622984],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3690413, 5913787, 5913787, 5913787, 3619350, 5913787, 5913787, 5913787, 3619350, 6334384, 7912568, 4158855, 2621991, 2620838, 2180115]⟩,
⟨49350,104725742795,17483805383,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 99712408, 173368745, 148312129, 173368310],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655876, 3655876, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 6502349, 3973342, 2195265, 2599227, 2195270]⟩,
⟨29424,132458268247,38934355015,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 176804659, 132724203, 132724203, 132724203, 176804659, 132724203, 132724203, 132724203, 176804659, 124174482, 75522923, 105228976, 197202594, 149943402, 176626742],[1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 1838276, 2153764, 2934299, 2934299, 2934299, 2153764, 2934299, 2934299, 2934299, 2153764, 3152010, 5303838, 3749825, 1907387, 2572061, 2155913]⟩,
⟨50208,104725742795,17483798061,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 112167293, 62394813, 62394813, 62394813, 112167293, 58375513, 52386427, 95789434, 173368745, 147152090, 173368310],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655876, 3655876, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3508569, 6461990, 6461990, 6461990, 3508569, 6917374, 7732877, 4139186, 2195265, 2618546, 2195270]⟩,
⟨47855,105630987936,18173569310,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 95845547, 174135147, 147168682, 174134712],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3642516, 3642516, 2942512, 2942512, 3891413, 6229805, 6229805, 6229805, 3495208, 6229805, 6229805, 6229805, 3495208, 6673429, 7711206, 4136814, 2186008, 2618270, 2186013]⟩,
⟨54277,105021156318,17708941425,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 94788719, 173618948, 146856174, 173618513],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 3915593, 3915593, 3161358, 3161358, 3992650, 6386190, 6386190, 6386190, 3746838, 6386190, 6386190, 6386190, 3746838, 6837735, 8122481, 4181491, 2192243, 2623947, 2192248]⟩]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 103704028707277221 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 103704028707277221 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 103704028707277221 ≤ 106028492035912107 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13733810345,0,200503988],
![0,0,0,0],
![1304465680226,118696857374,6619982149,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773476519],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9086756264,0,207683758],
![0,0,0,0],
![0,396692775250,70621746431,1671376559],
![5962724447242,0,0,0],
![39101504130282,0,0,0],
![0,990799294783,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083925097,24482944633,389738202]
  | some i => match i.val with
    | 1 => ![448875083390,131948351696,16854477089,401976915]
    | 3 => ![414177904920,131948360581,16854477089,437366520]
    | 4 => ![414177904920,131948360581,16854477089,437366520]
    | 5 => ![1841742202754,119732577501,18226608367,531748541]
    | 7 => ![2031583372408,116447683673,20105349957,429977082]
    | 9 => ![1827129396360,118248623885,24442180879,481410899]
    | 10 => ![2028971149360,116411235041,20079497352,430876182]
    | 12 => ![1706045917540,117941440499,23251292447,516839821]
    | 13 => ![2016829210360,116241700699,19959336173,442064982]
    | 15 => ![3336405257140,115992813733,19285882752,458471082]
    | 16 => ![3628431145360,139914283243,39016310092,332336399]
    | 17 => ![2193340834582,115992813733,19285882752,458471082]
    | 18 => ![2538684845500,119881631181,23072579967,382918919]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131947571693,16853398670,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 104551248, 104551248, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,131947580578,16853398670,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 129133695, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 3013150, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨67524,131947580578,16853398670,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,119731797498,18225586413,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 166755538, 166755538, 128075115, 81464121, 81464121, 81464121, 153373903, 81464121, 81464121, 81464121, 153373903, 76216432, 78291719, 106075838, 106075838, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2292075, 2292075, 3042791, 4903125, 4903125, 4903125, 2514930, 4903125, 4903125, 4903125, 2514930, 5255863, 5112301, 3720378, 3720378, 2695430, 2221136]⟩,
⟨53724,116446903670,20104323825,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 170456466, 179364542, 137759350, 87623930, 87623930, 87623930, 164971073, 87623930, 87623930, 87623930, 164971073, 81979443, 82976148, 108163329, 108163329, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2230441, 2122844, 2823722, 4542640, 4542640, 4542640, 2321793, 4542640, 4542640, 4542640, 2321793, 4872475, 4813194, 3647793, 3647793, 2683018, 2216466]⟩,
⟨51492,118247843882,24441161895,0,0,0,0,[121355554, 121355554, 121355554, 121355554, 121355554, 121355554, 102918698, 102918698, 170456466, 170456466, 160114148, 95282606, 95282606, 95282606, 170456466, 95282606, 95282606, 95282606, 175340732, 95282606, 77931137, 112007094, 112007094, 143557696, 171197052],[3230941, 3230941, 3230941, 3230941, 3230941, 3230941, 3837797, 3837797, 2230441, 2230441, 2402679, 4160612, 4160612, 4160612, 2230441, 4160612, 4160612, 4160612, 2171446, 4160612, 5137245, 3514139, 3514139, 2696385, 2221496]⟩,
⟨54930,116410455038,20078473934,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179191034, 179191034, 137626088, 87539167, 87539167, 87539167, 164811489, 87539167, 87539167, 87539167, 164811489, 81900141, 82911687, 108134604, 108134604, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2124940, 2124940, 2826649, 4546921, 4546921, 4546921, 2324451, 4546921, 4546921, 4546921, 2324451, 4877192, 4817028, 3648792, 3648792, 2683189, 2216530]⟩,
⟨51440,117940660496,23250266115,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 110520167, 111359634, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2230441, 2230441, 2504910, 4340314, 4340314, 4340314, 2261052, 4340314, 4340314, 4340314, 2261052, 4340314, 5343932, 3565842, 3536652, 2704301, 2224474]⟩,
⟨59598,116240920696,19958274185,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178384584, 178384584, 137006701, 87145196, 87145196, 87145196, 164069754, 87145196, 87145196, 87145196, 164069754, 81531548, 82612079, 107777074, 107777074, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2134681, 2134681, 2840251, 4566821, 4566821, 4566821, 2336804, 4566821, 4566821, 4566821, 2336804, 4899115, 4834848, 3661224, 3661224, 2683983, 2216829]⟩,
⟨49350,115992033730,19284872728,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173864760, 133535290, 84937151, 84937151, 84937151, 159912632, 84937151, 84937151, 84937151, 159912632, 79465739, 115173298, 107252810, 107252810, 148050792, 172662067],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2230441, 2189274, 2916487, 4696558, 4696558, 4696558, 2406035, 4696558, 4696558, 4696558, 2406035, 5031085, 3404045, 3679453, 3679453, 2603580, 2203801]⟩,
⟨29424,139913503240,39015385862,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 208811822, 202924353, 170456466, 202924353, 170456466, 146945235, 235238525, 149627078, 149627078, 149627078, 202924353, 149627078, 149627078, 149627078, 202924353, 139988523, 122379191, 129175507, 129175507, 148920149, 174865691],[2230441, 2230441, 1838276, 1838276, 1789790, 1838276, 2230441, 1838276, 2230441, 2621991, 1572157, 2577329, 2577329, 2577329, 1838276, 2577329, 2577329, 2577329, 1838276, 2774768, 3202278, 3012232, 3012232, 2589102, 2177184]⟩,
⟨50208,115992033730,19284865406,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 173864760, 173864760, 133535290, 84937151, 84937151, 84937151, 159912632, 84937151, 84937151, 84937151, 159912632, 79465739, 86967597, 107252810, 107252810, 144647903, 171942900],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2189274, 2189274, 2916487, 4696558, 4696558, 4696558, 2406035, 4696558, 4696558, 4696558, 2406035, 5031085, 4575791, 3679453, 3679453, 2672443, 2212487]⟩,
⟨47855,119880851178,23071572162,0,0,0,0,[150071904, 150071904, 150071904, 150071904, 150071904, 150071904, 142423220, 142423220, 146945235, 170456466, 153054350, 97352553, 97352553, 97352553, 170456466, 97352553, 97352553, 97352553, 183287308, 91081376, 95489135, 111460251, 111460251, 145675988, 172646248],[2569921, 2569921, 2569921, 2569921, 2569921, 2569921, 2721299, 2721299, 2621991, 2230441, 2520252, 4073105, 4073105, 4073105, 2230441, 4073105, 4073105, 4073105, 2075463, 4368003, 4151881, 3533154, 3533154, 2649865, 2203992]⟩,
⟨67749,119083145094,24481817062,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 208744373, 160324271, 101976699, 101976699, 101976699, 191993263, 101976699, 101976699, 101976699, 170456466, 95407648, 87578684, 113027323, 113027323, 144721628, 171993338],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 1838276, 1790346, 2399180, 3877620, 3877620, 3877620, 1970308, 3877620, 3877620, 3877620, 2230441, 4155326, 4544925, 3478664, 3478664, 2670824, 2211878]⟩]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 118335669039867044 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 118335669039867044 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 118335669039867044 ≤ 120810877348293666 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13694247580,0,200503988],
![0,0,0,0],
![1304465680226,118671044629,6628934233,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,766795328],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9080963622,0,207596928],
![0,0,0,0],
![0,343637546072,66174249839,1837241874],
![4226344390714,0,0,0],
![39362061586350,0,0,0],
![0,1064553786485,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083941263,24482944566,389738202]
  | some i => match i.val with
    | 1 => ![448875083390,131987914461,16845525005,401976915]
    | 3 => ![414177904920,131987923346,16845525005,437366520]
    | 4 => ![414177904920,131987923346,16845525005,437366520]
    | 5 => ![1841742202754,119772128715,18226608357,537897162]
    | 7 => ![2031583372408,116447683673,20105350068,429977288]
    | 9 => ![1866104485360,116358366083,23872545405,470610783]
    | 10 => ![2028971149360,116411206001,20079497568,431069888]
    | 12 => ![1706045917540,117691702102,23242340363,516839821]
    | 13 => ![2016829210360,116241564113,19959336209,446093588]
    | 15 => ![2506625278360,116032386851,19285882439,464620088]
    | 16 => ![3539538770962,138709782875,38189396027,332336399]
    | 17 => ![2047859199880,116032386851,19285882439,464620088]
    | 18 => ![2520717481470,120953558167,22910982703,373755121]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131987134458,16844446586,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 99609600, 99609600, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,131987143343,16844446586,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨67524,131987143343,16844446586,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,119771348712,18225586403,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 166815619, 166815619, 128121259, 81493472, 81493472, 81493472, 153429163, 81493472, 81493472, 81493472, 153429163, 76243893, 78291719, 101144137, 101144137, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2291075, 2291075, 3041499, 4901380, 4901380, 4901380, 2514010, 4901380, 4901380, 4901380, 2514010, 5253963, 5112301, 3912816, 3912816, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323936,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 179424623, 179424623, 137805494, 87653281, 87653281, 87653281, 165026333, 87653281, 87653281, 87653281, 165026333, 82006904, 82976148, 103231628, 103231628, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2122119, 2122119, 2822709, 4541157, 4541157, 4541157, 2320873, 4541157, 4541157, 4541157, 2320873, 4870842, 4813194, 3824568, 3824568, 2779504, 2283731]⟩,
⟨51492,116357586080,23871526421,0,0,0,0,[123944227, 123944227, 123944227, 123944227, 123944227, 123944227, 105082536, 105082536, 170456466, 170456466, 157224028, 96458466, 96458466, 96458466, 170456466, 96458466, 96458466, 96458466, 129133695, 93562718, 78892866, 103079900, 103079900, 139280218, 166919586],[3158457, 3158457, 3158457, 3158457, 3158457, 3158457, 3754917, 3754917, 2230441, 2230441, 2450811, 4110903, 4110903, 4110903, 2230441, 4110903, 4110903, 4110903, 3013150, 4242670, 5070715, 3830982, 3830982, 2790323, 2289343]⟩,
⟨54930,116410425998,20078474150,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179251115, 179251115, 137672233, 87568518, 87568518, 87568518, 164866748, 87568518, 87568518, 87568518, 146945235, 81927601, 82911687, 103202903, 103202903, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2124214, 2124214, 2825636, 4545439, 4545439, 4545439, 2323531, 4545439, 4545439, 4545439, 2621991, 4875559, 4817028, 3825782, 3825782, 2779675, 2283819]⟩,
⟨51440,117690922099,23241314031,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 104963364, 104963364, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 1867821, 2230441, 2621991, 4340314, 4340314, 4340314, 2261052, 4340314, 4340314, 4340314, 2261052, 4340314, 5343932, 3759061, 3759061, 2800787, 2294772]⟩,
⟨59598,116240784110,19958274221,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178444665, 178444665, 137052846, 87174547, 87174547, 87174547, 164125014, 87174547, 87174547, 87174547, 164125014, 81559009, 82612079, 102808035, 102808035, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2133955, 2133955, 2839238, 4565338, 4565338, 4565338, 2335883, 4565338, 4565338, 4565338, 2335883, 4897482, 4834848, 3842475, 3842475, 2780469, 2284231]⟩,
⟨49350,116031606848,19284872415,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173924841, 133581435, 84966502, 84966502, 84966502, 159967891, 84966502, 84966502, 84966502, 159967891, 79493200, 94698049, 102321108, 102321108, 141187041, 168224109],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2230441, 2188548, 2915474, 4694812, 4694812, 4694812, 2405115, 4694812, 4694812, 4694812, 2405115, 5029186, 4185324, 3863060, 3863060, 2748447, 2267618]⟩,
⟨29424,138709002872,38188471797,0,0,0,0,[170456466, 205923357, 205923357, 170456466, 202924353, 202924353, 146945235, 197989179, 202924353, 170456466, 231022226, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479438, 120185727, 123325012, 123325012, 144262012, 170327802],[2230441, 1813578, 1813578, 2230441, 1838276, 1838276, 2621991, 1897886, 1838276, 2230441, 1606879, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 2621991, 2230441, 2829870, 3263696, 3175795, 3175795, 2680918, 2232584]⟩,
⟨50208,116031606848,19284865093,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173924841, 133581435, 84966502, 84966502, 84966502, 159967891, 84966502, 84966502, 84966502, 146945235, 79493200, 83377760, 102321108, 102321108, 139821300, 167289758],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2230441, 2188548, 2915474, 4694812, 4694812, 4694812, 2405115, 4694812, 4694812, 4694812, 2621991, 5029186, 4789307, 3863060, 3863060, 2778440, 2283179]⟩,
⟨47855,120952778164,22909974898,0,0,0,0,[153764882, 153764882, 153764882, 153764882, 153764882, 153764882, 141425706, 141425706, 170456466, 198254373, 152267519, 96852077, 96852077, 96852077, 182345053, 96852077, 96852077, 96852077, 182345053, 90613139, 95045785, 106348997, 106348997, 141228993, 168252810],[2508419, 2508419, 2508419, 2508419, 2508419, 2508419, 2743206, 2743206, 2230441, 1894683, 2533355, 4094263, 4094263, 4094263, 2086844, 4094263, 4094263, 4094263, 2086844, 4391654, 4170624, 3710880, 3710880, 2747526, 2267140]⟩,
⟨67749,119083161260,24481816995,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 170456466, 160370415, 102006050, 102006050, 102006050, 170456466, 102006050, 102006050, 102006050, 192048522, 95435108, 87578684, 106444390, 106444390, 140328122, 167636493],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 1838276, 2230441, 2398412, 3876379, 3876379, 3876379, 2230441, 3876379, 3876379, 3876379, 1969640, 4154165, 4544925, 3707563, 3707563, 2767310, 2277404]⟩]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 116605141605306024 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 116605141605306024 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 116605141605306024 ≤ 119080349913732646 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![1304465680226,119154887325,6461133391,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793422329],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9189542821,0,209224501],
![0,0,0,0],
![0,396048213475,70621746431,1665911280],
![5962724447242,0,0,0],
![39101504130282,0,0,0],
![0,990181025176,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479613805,421757557]
  | some i => match i.val with
    | 1 => ![448875083390,131246336823,17013325847,401976915]
    | 3 => ![414177904920,131246345707,17013325847,437366520]
    | 4 => ![414177904920,131246345707,17013325847,437366520]
    | 5 => ![1841742202754,119030573715,18226608510,521250796]
    | 7 => ![2031583372408,116447683673,20105349963,429976695]
    | 9 => ![1820632544470,118059287420,24537132717,483211117]
    | 10 => ![2028971149360,116411194261,20079497331,430544534]
    | 12 => ![1706045917540,117941440499,23410141410,516839821]
    | 13 => ![2016829210360,116241700699,19959336265,433183324]
    | 15 => ![2506625259190,115290801478,19285882410,447973255]
    | 16 => ![3902164144406,145985148355,41693971765,273903814]
    | 17 => ![2496031352252,115290801478,19285882410,447973255]
    | 18 => ![2477244329360,116364409008,20046368010,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247428,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 146945235, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 104551248, 104551248, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 2445439, 2621991, 3240832, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,131245565704,17012247428,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨67524,131245565704,17012247428,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,119029793712,18225586556,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 105899340, 105899340, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2309830, 2309830, 3065718, 4934102, 4934102, 4934102, 2531260, 4934102, 4934102, 4934102, 2531260, 5289571, 5112301, 3726515, 3726515, 2695430, 2221136]⟩,
⟨53724,116446903670,20104323831,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 170456466, 170456466, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 107986830, 107986830, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2230441, 2230441, 2841704, 4568946, 4568946, 4568946, 2338123, 4568946, 4568946, 4568946, 2338123, 4901457, 4813194, 3653930, 3653930, 2683018, 2216466]⟩,
⟨51492,118058507417,24536113733,0,0,0,0,[120924051, 120924051, 120924051, 120924051, 120924051, 120924051, 102558010, 102558010, 208041952, 170456466, 159784783, 95086603, 95086603, 95086603, 174980044, 95086603, 95086603, 95086603, 129133695, 95086603, 77770827, 111927313, 112911033, 143538355, 171183820],[3243023, 3243023, 3243023, 3243023, 3243023, 3243023, 3853045, 3853045, 1796131, 2230441, 2408165, 4168898, 4168898, 4168898, 2175803, 4168898, 4168898, 4168898, 3013150, 4168898, 5148334, 3516913, 3482708, 2696810, 2221656]⟩,
⟨54930,116410414258,20078473913,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 107958105, 107958105, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2137817, 2137817, 2844631, 4573228, 4573228, 4573228, 2340781, 4573228, 4573228, 4573228, 2340781, 4906173, 4817028, 3654929, 3654929, 2683189, 2216530]⟩,
⟨51440,117940660496,23409115078,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 110520167, 111658821, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 1867821, 2230441, 2504910, 4340314, 4340314, 4340314, 2261052, 4340314, 4340314, 4340314, 2261052, 4340314, 5343932, 3565842, 3526249, 2704301, 2224474]⟩,
⟨59598,116240920696,19958274277,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 177318485, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 163089206, 81044282, 82612079, 107824593, 107824593, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2230441, 2147558, 2858233, 4596205, 4596205, 4596205, 2353134, 4596205, 4596205, 4596205, 2353134, 4928096, 4834848, 3659571, 3659571, 2683983, 2216829]⟩,
⟨49350,115290021475,19284872386,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94698049, 107076311, 107076311, 145580547, 172485568],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2230441, 2230441, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 4185324, 3685590, 3685590, 2651961, 2205932]⟩,
⟨29424,145984368352,41693047535,0,0,0,0,[223369960, 202924353, 223369960, 202924353, 202924353, 223369960, 202924353, 218121612, 250671240, 250671240, 202924353, 146945235, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 170456466, 147714943, 129133695, 131974188, 131974188, 149735049, 175423192],[1669899, 1838276, 1669899, 1838276, 1838276, 1669899, 1838276, 1713121, 1445062, 1445062, 1838276, 2621991, 2439795, 2439795, 1838276, 2439795, 2439795, 2439795, 2230441, 2609173, 3013150, 2950770, 2950770, 2575530, 2170450]⟩,
⟨50208,115290021475,19284865064,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94436642, 107076311, 107076311, 145549009, 172485568],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2202151, 2202151, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 4198528, 3685590, 3685590, 2652654, 2205932]⟩,
⟨47855,116363629005,20045360205,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 115173298, 86909730, 86909730, 86909730, 163626438, 81311251, 93973061, 107921295, 107921295, 145493080, 172521115],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2140503, 2140503, 2848381, 4579233, 4579233, 4579233, 3404045, 4579233, 4579233, 4579233, 2344187, 4912218, 4221943, 3656209, 3656209, 2653882, 2205503]⟩,
⟨60285,116975288956,20478525420,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 108402679, 108402679, 144278937, 171690478],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2105382, 2105382, 2799337, 4506965, 4506965, 4506965, 2299648, 4506965, 4506965, 4506965, 2299648, 4833173, 4757690, 3639470, 3639470, 2680546, 2215536]⟩]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 114634941177317837 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 114634941177317837 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 114634941177317837 ≤ 117026631037914477 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![1304465680226,119154887325,6461133391,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793422329],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9189542821,0,209224501],
![0,0,0,0],
![0,342965024458,66174249839,1832727660],
![4226344390714,0,0,0],
![39362061586350,0,0,0],
![0,1064633886203,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479613805,421757557]
  | some i => match i.val with
    | 1 => ![448875083390,131246336823,17013325847,401976915]
    | 3 => ![414177904920,131246345707,17013325847,437366520]
    | 4 => ![414177904920,131246345707,17013325847,437366520]
    | 5 => ![1841742202754,119030573715,18226608510,521250796]
    | 7 => ![2031583372408,116447683673,20105349963,429976695]
    | 9 => ![1872805162360,115604798243,23774610509,468753945]
    | 10 => ![2028971149360,116411194261,20079497331,430544534]
    | 12 => ![1706045917540,116950124464,23410141205,516839821]
    | 13 => ![2016829210360,116241546571,19959336265,433183324]
    | 15 => ![2881038040442,115290813041,19285882410,447973528]
    | 16 => ![4271651092462,157369994853,45093884845,332336399]
    | 17 => ![2193340834582,115290813041,19285882410,447973528]
    | 18 => ![2202214883530,116364409008,20046368010,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247428,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 99609600, 99609600, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,131245565704,17012247428,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨67524,131245565704,17012247428,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,119029793712,18225586556,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 100957692, 100957692, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2309830, 2309830, 3065718, 4934102, 4934102, 4934102, 2531260, 4934102, 4934102, 4934102, 2531260, 5289571, 5112301, 3920698, 3920698, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323831,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 146945235, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 103045182, 103045182, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2135721, 2621991, 2841704, 4568946, 4568946, 4568946, 2338123, 4568946, 4568946, 4568946, 2338123, 4901457, 4813194, 3832450, 3832450, 2779504, 2283731]⟩,
⟨51492,115604018240,23773591525,0,0,0,0,[124389286, 124389286, 124389286, 124389286, 124389286, 124389286, 105454555, 105454555, 170456466, 202924353, 155854256, 96660626, 96660626, 96660626, 170456466, 96660626, 96660626, 96660626, 170456466, 92747578, 79058212, 102865480, 102865480, 139300166, 166933233],[3145995, 3145995, 3145995, 3145995, 3145995, 3145995, 3741981, 3741981, 2230441, 1838276, 2473623, 4102356, 4102356, 4102356, 2230441, 4102356, 4102356, 4102356, 2230441, 4283843, 5059277, 3840047, 3840047, 2789885, 2289116]⟩,
⟨54930,116410414258,20078473913,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 103016457, 103016457, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2137817, 2137817, 2844631, 4573228, 4573228, 4573228, 2340781, 4573228, 4573228, 4573228, 2340781, 4906173, 4817028, 3833664, 3833664, 2779675, 2283819]⟩,
⟨51440,116949344461,23409114873,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 104878164, 104878164, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 1867821, 2230441, 2504910, 4340314, 4340314, 4340314, 2261052, 4340314, 4340314, 4340314, 2261052, 4340314, 5343932, 3762023, 3762023, 2800787, 2294772]⟩,
⟨59598,116240766568,19958274277,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 146945235, 81044282, 82612079, 102882945, 102882945, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2230441, 2230441, 2858233, 4596205, 4596205, 4596205, 2353134, 4596205, 4596205, 4596205, 2621991, 4928096, 4834848, 3839308, 3839308, 2780469, 2284231]⟩,
⟨49350,115290033038,19284872386,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 103936881, 102134663, 102134663, 142301663, 168128723],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2202151, 2230441, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 3794753, 3870942, 3870942, 2723969, 2269207]⟩,
⟨29424,157369214850,45092960615,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 250671240, 250671240, 170456466, 202924353, 202924353, 146945235, 202924353, 169032737, 169032737, 169032737, 202924353, 169032737, 146945235, 169032737, 170456466, 158144125, 138250977, 130810221, 130810221, 146441501, 171818866],[1838276, 1838276, 1445062, 2230441, 1445062, 1445062, 2230441, 1838276, 1838276, 2621991, 1838276, 2254151, 2254151, 2254151, 1838276, 2254151, 2621991, 2254151, 2230441, 2435488, 2812926, 2976332, 2976332, 2633054, 2213985]⟩,
⟨50208,115290033038,19284865064,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86967597, 102134663, 102134663, 140254397, 167586055],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2202151, 2202151, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 4575791, 3870942, 3870942, 2768929, 2278244]⟩,
⟨47855,116363629005,20045360205,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 163626438, 86909730, 86909730, 86909730, 163626438, 81311251, 87186565, 102979647, 102979647, 140280815, 167604128],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2140503, 2140503, 2848381, 4579233, 4579233, 4579233, 2344187, 4579233, 4579233, 4579233, 2344187, 4912218, 4564731, 3835220, 3835220, 2768349, 2277943]⟩,
⟨60285,116975288956,20478525420,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 103461031, 103461031, 139885431, 167333633],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2105382, 2105382, 2799337, 4506965, 4506965, 4506965, 2299648, 4506965, 4506965, 4506965, 2299648, 4833173, 4757690, 3814870, 3814870, 2777032, 2282448]⟩]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 112906871467302865 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 112906871467302865 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 112906871467302865 ≤ 115298561327899505 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![1304465680226,119154887325,6461133391,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793422329],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9189542821,0,209224501],
![0,0,0,0],
![0,296639630145,62512504213,1987527172],
![2896082111772,0,0,0],
![38993232636952,0,0,0],
![0,1135701889648,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479613998,421757557]
  | some i => match i.val with
    | 1 => ![448875083390,131246336823,17013326098,401976915]
    | 3 => ![414177904920,131246345707,17013326098,437366520]
    | 4 => ![414177904920,131246345707,17013326098,437366520]
    | 5 => ![1841742202754,119030573715,18226608510,521250796]
    | 7 => ![2031583372408,116447683673,20105349963,429976695]
    | 9 => ![1872805162360,115604749222,23774610509,468753945]
    | 10 => ![2028971149360,116411194261,20079497398,430544534]
    | 12 => ![1706045917540,116950213357,23595731698,516839821]
    | 13 => ![2016829210360,116241546571,19959336265,433183324]
    | 15 => ![2881038040442,115290801478,19285882798,447973255]
    | 16 => ![4271651092462,157369994853,45093884998,332336399]
    | 17 => ![2193340834582,115290801478,19285882798,447973255]
    | 18 => ![2202214883530,116364409008,20046368010,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247679,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 115173298, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 95541006, 95541011, 132401847, 160586905],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 2445439, 2445439, 3404045, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,131245565704,17012247679,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 95541006, 95541011, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨67524,131245565704,17012247679,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 146945235, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 129133695, 72007441, 62949534, 95541006, 95541011, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2621991, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 3013150, 5575759, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,119029793712,18225586556,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 96889098, 96889102, 134149518, 161853213],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2309830, 2309830, 3065718, 4934102, 4934102, 4934102, 2531260, 4934102, 4934102, 4934102, 2531260, 5289571, 5112301, 4092698, 4092698, 2902998, 2373717]⟩,
⟨53724,116446903670,20104323831,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 146945235, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 98976588, 98976593, 134714673, 162239855],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2135721, 2621991, 2841704, 4568946, 4568946, 4568946, 2338123, 4568946, 4568946, 4568946, 2338123, 4901457, 4813194, 4004449, 4004449, 2890587, 2367278]⟩,
⟨51492,115603969219,23773591525,0,0,0,0,[124389286, 124389286, 124389286, 124389286, 124389286, 124389286, 105454555, 105454555, 170456466, 202924353, 155854256, 96660626, 96660626, 96660626, 170456466, 96660626, 96660626, 96660626, 170456466, 92747578, 79058212, 98416584, 103053549, 134241992, 161916478],[3145995, 3145995, 3145995, 3145995, 3145995, 3145995, 3741981, 3741981, 2230441, 1838276, 2473623, 4102356, 4102356, 4102356, 2230441, 4102356, 4102356, 4102356, 2230441, 4283843, 5059277, 4028123, 3832096, 2900967, 2372664]⟩,
⟨54930,116410414258,20078473980,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 98947863, 98947868, 134706896, 162234535],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2137817, 2137817, 2844631, 4573228, 4573228, 4573228, 2340781, 4573228, 4573228, 4573228, 2340781, 4906173, 4817028, 4005664, 4005663, 2890757, 2367367]⟩,
⟨51440,116949433354,23594705366,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 201723822, 154932199, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 99918396, 102854795, 133745552, 161576846],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2230441, 1852777, 2488978, 4340314, 4340314, 4340314, 2261052, 4340314, 4340314, 4340314, 2261052, 4340314, 5343932, 3964634, 3840498, 2911869, 2378320]⟩,
⟨59598,116240766568,19958274277,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 146945235, 81044282, 82612079, 98814351, 98814355, 134670750, 162209806],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2230441, 2230441, 2858233, 4596205, 4596205, 4596205, 2353134, 4596205, 4596205, 4596205, 2621991, 4928096, 4834848, 4011308, 4011308, 2891551, 2367779]⟩,
⟨49350,115290021475,19284872774,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 103936881, 98066069, 98066074, 137243489, 163111968],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2202151, 2230441, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 3794753, 4042941, 4042941, 2835051, 2352754]⟩,
⟨29424,157369214850,45092960768,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 250671240, 250671240, 170456466, 202924353, 202924353, 146945235, 202924353, 169032737, 169032737, 169032737, 202924353, 169032737, 169032737, 169032737, 170456466, 158144125, 138250977, 126741627, 126741632, 141383327, 166802111],[1838276, 1838276, 1445062, 2230441, 1445062, 1445062, 2230441, 1838276, 1838276, 2621991, 1838276, 2254151, 2254151, 2254151, 1838276, 2254151, 2254151, 2254151, 2230441, 2435488, 2812926, 3080129, 3080129, 2744136, 2291300]⟩,
⟨50208,115290021475,19284865452,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86967597, 98066069, 98066074, 135196223, 162569300],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2202151, 2202151, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 4575791, 4042941, 4042941, 2880011, 2361792]⟩,
⟨47855,116363629005,20045360205,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 163626438, 86909730, 86909730, 86909730, 163626438, 81311251, 87186565, 98911053, 98911057, 135222641, 162587373],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2140503, 2140503, 2848381, 4579233, 4579233, 4579233, 2344187, 4579233, 4579233, 4579233, 2344187, 4912218, 4564731, 4007220, 4007220, 2879431, 2361491]⟩,
⟨60285,116975288956,20478525613,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 99392437, 99392442, 134827257, 162316878],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2105382, 2105382, 2799337, 4506965, 4506965, 4506965, 2299648, 4506965, 4506965, 4506965, 2299648, 4833173, 4757690, 3986869, 3986869, 2888114, 2365996]⟩]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 110970182510965833 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 110970182510965833 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 110970182510965833 ≤ 113361872371562473 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,27472954683,0,191665253],
![0,0,0,0],
![1383323116826,119235036057,6295079711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845495906],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094290],
![0,0,0,0],
![0,290057340734,61463708182,1998943065],
![2896082111772,0,0,0],
![38993232636952,0,0,0],
![0,1144505268349,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,113090118357,25651285421,424248241]
  | some i => match i.val with
    | 1 => ![448875083390,125877440188,18228175809,401976818]
    | 3 => ![414177904920,122922553227,18896797631,437366520]
    | 4 => ![414177904920,125877440188,18228175809,437366520]
    | 5 => ![1379631211824,105702252310,18228175809,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476911992]
    | 9 => ![1353569983128,105702145463,20647662557,535429955]
    | 10 => ![1509145258740,105702252310,18228175809,477524892]
    | 12 => ![1289118834180,106948324647,20338341403,562498636]
    | 13 => ![1519429815210,105865206489,19200292809,473839315]
    | 15 => ![1876740662742,105702252310,18228175809,477524892]
    | 16 => ![4002241841376,133960095027,45694176009,332336399]
    | 17 => ![2564437868602,105702252310,18228175809,477524892]
    | 18 => ![2564437868602,117570232374,24438272219,348319927]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097390,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,122921773224,18895719212,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 96283924, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2253482, 2253482, 2997311, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 4149688, 4118281, 2943647, 2394806]⟩,
⟨67524,125876660185,18227097390,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,105701472307,18227153855,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5361315, 4149688, 4149688, 2912511, 2394806]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 95557123, 95557127, 134105471, 160603022],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2326593, 2326593, 3087365, 4963350, 4963350, 4963350, 2546678, 4963350, 4963350, 4963350, 2546678, 5321397, 5137557, 4149007, 4149007, 2903965, 2394538]⟩,
⟨51492,105701365460,20646643573,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 180823689, 180823689, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 95541006, 98229329, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2105220, 2105220, 2799111, 4506635, 4506635, 4506635, 2299443, 4506635, 4506635, 4506635, 2299443, 4832809, 5412510, 4149688, 4036040, 2914215, 2379537]⟩,
⟨54930,105701472307,18227152391,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 95541006, 95541011, 134101896, 160586905],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5139607, 4149688, 4149688, 2904044, 2394806]⟩,
⟨51440,106947544644,20337315071,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 178747708, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 96932217, 97885639, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2230441, 2130295, 2834127, 4557861, 4557861, 4557861, 2353814, 4557861, 4557861, 4557861, 2353814, 4889244, 5539116, 4090875, 4050569, 2918429, 2381723]⟩,
⟨59598,105864426486,19199230821,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 171109796, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 95723051, 96621141, 134132513, 161667035],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2222550, 2621991, 2962955, 4776607, 4776607, 4776607, 2448234, 4776607, 4776607, 4776607, 2448234, 5118192, 5122051, 4141992, 4104026, 2903371, 2376818]⟩,
⟨49350,105701472307,18227165785,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 95541006, 95541011, 135196223, 160586905],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4575791, 4149688, 4149688, 2880011, 2394806]⟩,
⟨29424,133959315024,45693251779,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 118604318, 126058789, 141523814, 166898223],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 2787353, 3307976, 3099249, 2741051, 2289699]⟩,
⟨50208,105701472307,18227158463,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 146945235, 80404006, 80404006, 80404006, 151378006, 75224606, 103936881, 95541006, 95541011, 137243489, 160586905],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2621991, 4966179, 4966179, 4966179, 2548169, 5324475, 3794753, 4149688, 4149688, 2835051, 2394806]⟩,
⟨47855,117569452371,24437264414,0,0,0,0,[164015165, 164015165, 164015165, 164015165, 164015165, 164015165, 150853419, 150853419, 202924353, 206264022, 158419245, 100764978, 100764978, 100764978, 189711936, 100764978, 100764978, 100764978, 189711936, 94273983, 103936881, 102441113, 102441118, 137243489, 163969905],[2337713, 2337713, 2337713, 2337713, 2337713, 2337713, 2556905, 2556905, 1838276, 1810773, 2430906, 3928845, 3928845, 3928845, 1997863, 3928845, 3928845, 3928845, 1997863, 4206744, 3794753, 3857987, 3857987, 2835051, 2338467]⟩,
⟨67749,113089338354,25650157850,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 214405049, 202924353, 164671889, 100581188, 100581188, 100581188, 185091277, 100581188, 100581188, 100581188, 185091277, 97994881, 82264819, 103788906, 103788910, 134628855, 162181144],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3643347, 3643347, 1743728, 1838276, 2326776, 3936615, 3936615, 3936615, 2053674, 3936615, 3936615, 3936615, 2053674, 4045951, 4855502, 3801009, 3801009, 2892471, 2368256]⟩]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 110437624989433891 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 110437624989433891 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 110437624989433891 ≤ 112912833297860513 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,27472954683,0,191665253],
![0,0,0,0],
![1383323116826,119235036057,6295079711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845604741],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094290],
![0,0,0,0],
![0,390529624454,69572950400,1660275411],
![5962724447242,0,0,0],
![39101504130282,0,0,0],
![0,997802438996,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,107391982377,21433463321,458658599]
  | some i => match i.val with
    | 1 => ![448875083390,125877440188,18228175467,401976818]
    | 3 => ![414177904920,122922553227,18896797631,437366520]
    | 4 => ![414177904920,125877440188,18228175467,437366520]
    | 5 => ![1379631211824,105702574943,18228175570,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476911511]
    | 9 => ![1353569983128,105702186075,20647662557,535429955]
    | 10 => ![1509145258740,105702574943,18228175570,477416411]
    | 12 => ![1289118834180,106948292973,20338341521,562498636]
    | 13 => ![1519429815210,105865243389,19200292421,473839315]
    | 15 => ![1876740662742,105702574943,18228175570,477416411]
    | 16 => ![3585563972566,132459048250,41860025445,332336399]
    | 17 => ![2164957131780,105702574943,18228175570,477416411]
    | 18 => ![1950089277090,108257059641,19917009221,434112786]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097048,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,122921773224,18895719212,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 105294161, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2253482, 2253482, 2997311, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3773391, 3747558, 2736079, 2238701]⟩,
⟨67524,125876660185,18227097048,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,105701794940,18227153616,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 104551248, 104551248, 143168014, 169960505],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5361315, 3773391, 3773391, 2704943, 2238701]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 129133695, 75269100, 77926619, 104567365, 104567365, 143557151, 169976622],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2326593, 2326593, 3087365, 4963350, 4963350, 4963350, 2546678, 4963350, 4963350, 4963350, 3013150, 5321397, 5137557, 3772830, 3772830, 2696397, 2238432]⟩,
⟨51492,105701406072,20646643573,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 180823689, 180823689, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 146945235, 82646346, 74058090, 104551248, 104551248, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2105220, 2105220, 2799111, 4506635, 4506635, 4506635, 2299443, 4506635, 4506635, 4506635, 2621991, 4832809, 5412510, 3773391, 3773391, 2706647, 2225357]⟩,
⟨54930,105701794940,18227152152,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 129133695, 75224606, 77896986, 104551248, 104551248, 143553576, 169960505],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2621991, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 3013150, 5324475, 5139607, 3773391, 3773391, 2696476, 2238701]⟩,
⟨51440,106947512970,20337315189,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 146945235, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 106895877, 106895877, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2130295, 2621991, 2834127, 4557861, 4557861, 4557861, 2353814, 4557861, 4557861, 4557861, 2353814, 4889244, 5539116, 3691864, 3691864, 2710860, 2226942]⟩,
⟨59598,105864463386,19199230433,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 171109796, 171109796, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 104894917, 104894917, 143584193, 171040635],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2222550, 2222550, 2962955, 4776607, 4776607, 4776607, 2448234, 4776607, 4776607, 4776607, 2448234, 5118192, 5122051, 3761441, 3761441, 2695803, 2223385]⟩,
⟨49350,105701794940,18227165546,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 104551248, 104551248, 144647903, 169960505],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4575791, 3773391, 3773391, 2672443, 2238701]⟩,
⟨29424,132458268247,41859101215,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 248222097, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 170456466, 147714943, 129133695, 130808859, 130808859, 149735049, 175423192],[2230441, 2230441, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 1465232, 2439795, 2439795, 2439795, 2230441, 2439795, 2439795, 2439795, 2230441, 2609173, 3013150, 2976362, 2976362, 2575530, 2170450]⟩,
⟨50208,105701794940,18227158224,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94079483, 104551248, 104551248, 145505920, 169960505],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4216568, 3773391, 3773391, 2653600, 2238701]⟩,
⟨47855,108256279638,19916001416,0,0,0,0,[133671116, 133671116, 133671116, 133671116, 133671116, 133671116, 122944386, 122944386, 175919973, 175919973, 135113764, 85941164, 85941164, 85941164, 161802903, 85941164, 85941164, 85941164, 161802903, 80405077, 88777510, 106427730, 106427730, 144866261, 171836987],[2913504, 2913504, 2913504, 2913504, 2913504, 2913504, 3186453, 3186453, 2164450, 2164450, 2881822, 4636841, 4636841, 4636841, 2374555, 4636841, 4636841, 4636841, 2374555, 4966115, 4484372, 3708143, 3708143, 2667648, 2213766]⟩,
⟨60285,107391202374,21432374936,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 129133695, 170456466, 142930539, 90913145, 90913145, 90913145, 171163732, 90913145, 90913145, 90913145, 171163732, 85056777, 79258368, 108112679, 108112679, 143717820, 171306598],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 3013150, 2230441, 2710158, 4376501, 4376501, 4376501, 2221898, 4376501, 4376501, 4376501, 2221898, 4689443, 5045431, 3649554, 3649554, 2692869, 2220173]⟩]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 110025392250614043 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 110025392250614043 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 110025392250614043 ≤ 112417082111210683 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,27472954683,0,191665253],
![0,0,0,0],
![1383323116826,119235036057,6295079711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845495906],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094290],
![0,0,0,0],
![0,337559725436,65125453808,1844143554],
![4226344390714,0,0,0],
![39362061586350,0,0,0],
![0,1072260274515,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,107245808229,21462033821,458658599]
  | some i => match i.val with
    | 1 => ![448875083390,125877440188,18228175467,401976818]
    | 3 => ![414177904920,122922553227,18896797631,437366520]
    | 4 => ![414177904920,125877440188,18228175467,437366520]
    | 5 => ![1379631211824,105702180453,18228175570,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476911503]
    | 9 => ![1353569983128,105702180453,20647662557,535429955]
    | 10 => ![1509145258740,105702180453,18228175570,477525303]
    | 12 => ![1289118834180,106948292973,20338341521,562498636]
    | 13 => ![1519429815210,105865232667,19200292421,473839315]
    | 15 => ![1762315960124,105702180453,18228175570,477525303]
    | 16 => ![3540413658384,132459048250,41444565521,332336399]
    | 17 => ![1876740662742,105702180453,18228175570,477525303]
    | 18 => ![1949816854080,108252615651,19914558521,434166575]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097048,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 115173298, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 99609600, 99609600, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 3404045, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,122921773224,18895719212,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 146945235, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 100352513, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2621991, 2621991, 2997311, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3977689, 3946282, 2832564, 2311258]⟩,
⟨67524,125876660185,18227097048,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 99609600, 99609600, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,105701400450,18227153616,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 99609600, 99609600, 138774508, 165603660],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5361315, 3977689, 3977689, 2801429, 2311258]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 146945235, 146945235, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 99625717, 99625717, 139163645, 165619777],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2621991, 2621991, 3087365, 4963350, 4963350, 4963350, 2546678, 4963350, 4963350, 4963350, 2546678, 5321397, 5137557, 3977007, 3977007, 2792883, 2310990]⟩,
⟨51492,105701400450,20646643573,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 170456466, 129133695, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 99609600, 99609600, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2230441, 2230441, 3013150, 4506635, 4506635, 4506635, 2299443, 4506635, 4506635, 4506635, 2299443, 4832809, 5412510, 3977689, 3977689, 2803132, 2295989]⟩,
⟨54930,105701400450,18227152152,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 146945235, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 99609600, 99609600, 139160070, 165603660],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2621991, 4966179, 4966179, 4966179, 2548169, 5324475, 5139607, 3977689, 3977689, 2792961, 2311258]⟩,
⟨51440,106947512970,20337315189,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 170456466, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 101954229, 101954229, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2130295, 2230441, 2834127, 4557861, 4557861, 4557861, 2353814, 4557861, 4557861, 4557861, 2353814, 4889244, 5539116, 3878570, 3878570, 2807346, 2298175]⟩,
⟨59598,105864452664,19199230433,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 99989159, 99989159, 139190687, 166683790],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2230441, 2621991, 2962955, 4776607, 4776607, 4776607, 2448234, 4776607, 4776607, 4776607, 2448234, 5118192, 5122051, 3961643, 3961643, 2792289, 2293270]⟩,
⟨49350,105701400450,18227165546,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 84144108, 99609600, 99609600, 139913756, 165603660],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4743726, 3977689, 3977689, 2776410, 2311258]⟩,
⟨29424,132458268247,41443641291,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 211236883, 146945235, 202924353, 170456466, 170456466, 156523316, 156523316, 156523316, 170456466, 156523316, 156523316, 156523316, 202924353, 146440526, 128019588, 125405589, 125405589, 145207131, 170974391],[2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1769819, 2621991, 1838276, 2230441, 2230441, 2462480, 2462480, 2462480, 2230441, 2462480, 2462480, 2462480, 1838276, 2633075, 3044346, 3117538, 3117538, 2660162, 2224185]⟩,
⟨50208,105701400450,18227158224,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 99609600, 99609600, 140254397, 165603660],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4575791, 3977689, 3977689, 2768929, 2311258]⟩,
⟨47855,108251835648,19913550716,0,0,0,0,[133654670, 133654670, 133654670, 133654670, 133654670, 133654670, 122929260, 122929260, 175903527, 175903527, 135101133, 85933130, 85933130, 85933130, 161787777, 85933130, 85933130, 85933130, 161787777, 80397560, 88770787, 101483359, 101483359, 140471944, 167477419],[2913865, 2913865, 2913865, 2913865, 2913865, 2913865, 3186876, 3186876, 2164648, 2164648, 2882100, 4637319, 4637319, 4637319, 2374807, 4637319, 4637319, 4637319, 2374807, 4966625, 4484712, 3898476, 3898476, 2764151, 2280053]⟩,
⟨60285,107245028226,21460945436,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 186289267, 143077810, 91006819, 91006819, 91006819, 171340094, 91006819, 91006819, 91006819, 171340094, 85144417, 79258368, 103202776, 103202776, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2230441, 2039204, 2706924, 4371769, 4371769, 4371769, 2219768, 4371769, 4371769, 4371769, 2219768, 4684230, 5045431, 3825787, 3825787, 2789354, 2288841]⟩]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 108305541377962174 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 108305541377962174 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 108305541377962174 ≤ 110697231238558814 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,27472954683,0,191665253],
![0,0,0,0],
![1383323116826,119235036057,6295079711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845495906],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094290],
![0,0,0,0],
![0,290057340734,61463708182,1998943065],
![2896082111772,0,0,0],
![38993232636952,0,0,0],
![0,1144505268349,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576909989,21592802735,458658599]
  | some i => match i.val with
    | 1 => ![448875083390,125877440188,18228175809,401976818]
    | 3 => ![414177904920,122922553227,18896797631,437366520]
    | 4 => ![414177904920,125877440188,18228175809,437366520]
    | 5 => ![1379631211824,105702252310,18228175809,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476911992]
    | 9 => ![1353569983128,105702145463,20647662557,535429955]
    | 10 => ![1509145258740,105702252310,18228175809,477524892]
    | 12 => ![1289118834180,106948324647,20338341403,562498636]
    | 13 => ![1519429815210,105865206489,19200292809,473839315]
    | 15 => ![1762315960124,105702252310,18228175809,477524892]
    | 16 => ![3585563972566,139421050287,41860025709,332336399]
    | 17 => ![1876740662742,105702252310,18228175809,477524892]
    | 18 => ![1948569678325,108232294538,19903342209,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097390,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,122921773224,18895719212,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 96283924, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2253482, 2253482, 2997311, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 4149688, 4118281, 2943647, 2394806]⟩,
⟨67524,125876660185,18227097390,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,105701472307,18227153855,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5361315, 4149688, 4149688, 2912511, 2394806]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 95557123, 95557127, 134105471, 160603022],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2326593, 2326593, 3087365, 4963350, 4963350, 4963350, 2546678, 4963350, 4963350, 4963350, 2546678, 5321397, 5137557, 4149007, 4149007, 2903965, 2394538]⟩,
⟨51492,105701365460,20646643573,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 170456466, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 95541006, 98229329, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2230441, 2230441, 2799111, 4506635, 4506635, 4506635, 2299443, 4506635, 4506635, 4506635, 2299443, 4832809, 5412510, 4149688, 4036040, 2914215, 2379537]⟩,
⟨54930,105701472307,18227152391,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 95541006, 95541011, 134101896, 160586905],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5139607, 4149688, 4149688, 2904044, 2394806]⟩,
⟨51440,106947544644,20337315071,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 170456466, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 96932217, 97885639, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2130295, 2230441, 2834127, 4557861, 4557861, 4557861, 2353814, 4557861, 4557861, 4557861, 2353814, 4889244, 5539116, 4090875, 4050569, 2918429, 2381723]⟩,
⟨59598,105864426486,19199230821,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 95723051, 96621141, 134132513, 161667035],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2230441, 2621991, 2962955, 4776607, 4776607, 4776607, 2448234, 4776607, 4776607, 4776607, 2448234, 5118192, 5122051, 4141992, 4104026, 2903371, 2376818]⟩,
⟨49350,105701472307,18227165785,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 84144108, 95541006, 95541011, 134855582, 160586905],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4743726, 4149688, 4149688, 2887492, 2394806]⟩,
⟨29424,139420270284,41859101479,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 218768290, 202924353, 213743562, 146945235, 202924353, 170456466, 170456466, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 121798617, 121798622, 140283369, 166049592],[2230441, 1838276, 1838276, 2230441, 1707795, 1838276, 1749176, 2621991, 1838276, 2230441, 2230441, 2439795, 2439795, 2439795, 2230441, 2439795, 2439795, 2439795, 1838276, 2609173, 3013150, 3218535, 3218534, 2768293, 2303832]⟩,
⟨50208,105701472307,18227158463,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 95541006, 95541011, 135196223, 160586905],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4575791, 4149688, 4149688, 2880011, 2394806]⟩,
⟨47855,108231514535,19902334404,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 175828251, 175828251, 135043318, 85896355, 85896355, 85896355, 161718541, 85896355, 85896355, 85896355, 161718541, 80363154, 88740015, 97402302, 97402307, 135410057, 162448201],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2165558, 2165558, 2883369, 4639506, 4639506, 4639506, 2375960, 4639506, 4639506, 4639506, 2375960, 4969005, 4486266, 4071002, 4071002, 2875315, 2363809]⟩,
⟨60285,106576129986,21591714350,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 187166912, 143751877, 91435570, 91435570, 91435570, 172147310, 91435570, 91435570, 91435570, 172147310, 85545549, 79258368, 96517573, 99279485, 134266140, 161932998],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2230441, 2028603, 2692121, 4350113, 4350113, 4350113, 2210018, 4350113, 4350113, 4350113, 2210018, 4660372, 5045431, 4108404, 3991644, 2900437, 2372389]⟩]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 106358215333090013 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 106358215333090013 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 106358215333090013 ≤ 108749905193686653 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28448745429,0,191665253],
![0,0,0,0],
![1383323116826,119235036057,7038439817,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,824888674],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094291],
![0,0,0,0],
![0,337559725436,65125453808,1844143553],
![4226344390714,0,0,0],
![39362061586350,0,0,0],
![0,1072260274515,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998184,491826744]
  | some i => match i.val with
    | 1 => ![448875083390,129162639614,17484815361,401976818]
    | 3 => ![414177904920,121946762481,19117595315,437366520]
    | 4 => ![414177904920,129162639614,17484815361,437366520]
    | 5 => ![1379631211824,104726389707,17484815464,524484564]
    | 7 => ![1510346136990,105721166681,18242680379,476911397]
    | 9 => ![1353569983128,104726389707,20647662435,535429955]
    | 10 => ![1509145258740,105702129349,18228175715,477317571]
    | 12 => ![1289118836008,105972520383,20338341459,562498636]
    | 13 => ![1519429815210,105865194875,19200292715,473839315]
    | 15 => ![1955314142071,104726389707,17484815464,498132535]
    | 16 => ![2858963651370,121723169709,34430696843,390677349]
    | 17 => ![1644122407595,104726389707,17484815464,498132535]
    | 18 => ![1612226968170,105631767939,18174577115,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161859611,17483736942,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 99609600, 99609600, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,121945982478,19116516896,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 146945235, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 101423800, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2168994, 2621991, 2888168, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3977689, 3900994, 2832564, 2311258]⟩,
⟨67524,129161859611,17483736942,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 99609600, 99609600, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,104725609704,17483793510,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 74701164, 99609600, 99609600, 138774508, 165603660],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2621991, 5324475, 5361315, 3977689, 3977689, 2801429, 2311258]⟩,
⟨53724,105720386678,18241654247,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 100451672, 100451672, 139163645, 166445732],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2243508, 2243508, 2987209, 4818388, 4818388, 4818388, 2470260, 4818388, 4818388, 4818388, 2470260, 5163656, 5137557, 3942090, 3942090, 2792883, 2297235]⟩,
⟨51492,104725609704,20646643451,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 99609600, 99609600, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2044960, 2044960, 2714962, 4394984, 4394984, 4394984, 2294223, 4394984, 4394984, 4394984, 2294223, 4697186, 5412510, 3977689, 3977689, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152297,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 100435556, 100435556, 139160070, 166429616],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2245129, 2245129, 2988851, 4821217, 4821217, 4821217, 2471751, 4821217, 4821217, 4821217, 2471751, 5166734, 5139607, 3942771, 3942771, 2792961, 2297503]⟩,
⟨51440,105971740380,20337315127,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 102510246, 102510246, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2070035, 2070035, 2749978, 4493199, 4493199, 4493199, 2353814, 4493199, 4493199, 4493199, 2353814, 4753620, 5539116, 3855064, 3855064, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230727,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 170456466, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 101515686, 101515686, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2162290, 2230441, 2878806, 4631645, 4631645, 4631645, 2371816, 4631645, 4631645, 4631645, 2371816, 4961254, 5122051, 3897109, 3897109, 2792289, 2290363]⟩,
⟨49350,104725609704,17483805440,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 99609600, 99609600, 140488309, 165603660],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4477860, 3977689, 3977689, 2763792, 2311258]⟩,
⟨29424,121722389706,34429772613,0,0,0,0,[146945235, 170456466, 146945235, 170456466, 175536736, 170456466, 173403768, 173403768, 250671240, 202924353, 170456466, 135964272, 135964272, 135964272, 250203852, 135964272, 135964272, 135964272, 170456466, 127205838, 111204456, 118438357, 118438357, 143178463, 169586509],[2621991, 2230441, 2621991, 2230441, 2169079, 2230441, 2194842, 2194842, 1445062, 1838276, 2230441, 2863144, 2863144, 2863144, 1448911, 2863144, 2863144, 2863144, 2230441, 3067131, 3542048, 3312623, 3312623, 2704713, 2244929]⟩,
⟨50208,104725609704,17483798118,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 99609600, 99609600, 139561895, 165603660],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3724491, 3724491, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4917192, 3977689, 3977689, 2784137, 2311258]⟩,
⟨47855,105630987936,18173569310,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 100376002, 100376002, 139466943, 166370062],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2251119, 2251119, 2994918, 4831669, 4831669, 4831669, 2477261, 4831669, 4831669, 4831669, 2477261, 5178107, 4964003, 3945289, 3945289, 2786222, 2298495]⟩,
⟨54277,105021156318,17708941341,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 99859803, 99859803, 139032354, 165853863],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2303046, 2303046, 3056957, 4922266, 4922266, 4922266, 2525020, 4922266, 4922266, 4922266, 2525020, 5276691, 5212838, 3967111, 3967111, 2795766, 2307092]⟩]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 105706433555195401 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 105706433555195401 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 105706433555195401 ≤ 108030896883830287 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28448745429,0,191665253],
![0,0,0,0],
![1383323116826,119235036057,7038439817,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,824888674],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094291],
![0,0,0,0],
![0,290057340733,61463708182,1998943064],
![2896082111772,0,0,0],
![38993232636952,0,0,0],
![0,1144505268350,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998403,491826744]
  | some i => match i.val with
    | 1 => ![448875083390,129162639614,17484815703,401976818]
    | 3 => ![414177904920,121946762481,19117595143,437366520]
    | 4 => ![414177904920,129162639614,17484815703,437366520]
    | 5 => ![1379631211824,104726461564,17484815703,524484564]
    | 7 => ![1510346136990,105721166681,18242680503,476911397]
    | 9 => ![1353569983128,104726354718,20647662435,535429955]
    | 10 => ![1509145258740,105702129349,18228175715,477317571]
    | 12 => ![1289118836008,105972533902,20338341459,562498636]
    | 13 => ![1519429815210,105865207222,19200292539,473839315]
    | 15 => ![1955314142071,104726461564,17484815703,498132124]
    | 16 => ![2858963651370,126055163532,34430697003,332336399]
    | 17 => ![1644122407595,104726461564,17484815703,498132124]
    | 18 => ![1612226968170,105631767939,18174577115,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161859611,17483737284,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,121945982478,19116516724,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 146945235, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 97355210, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2168994, 2621991, 2888168, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 4149688, 4072993, 2943647, 2394806]⟩,
⟨67524,129161859611,17483737284,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,104725681561,17483793749,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2621991, 5324475, 5361315, 4149688, 4149688, 2912511, 2394806]⟩,
⟨53724,105720386678,18241654371,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 96383078, 96383083, 134105471, 161428977],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2243508, 2243508, 2987209, 4818388, 4818388, 4818388, 2470260, 4818388, 4818388, 4818388, 2470260, 5163656, 5137557, 4114090, 4114089, 2903965, 2380783]⟩,
⟨51492,104725574715,20646643451,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 95541006, 99055285, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2044960, 2044960, 2714962, 4394984, 4394984, 4394984, 2294223, 4394984, 4394984, 4394984, 2294223, 4697186, 5412510, 4149688, 4001122, 2914215, 2379537]⟩,
⟨54930,105701349346,18227152297,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 146945235, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 96366962, 96366966, 134101896, 161412861],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2245129, 2245129, 2988851, 4821217, 4821217, 4821217, 2621991, 4821217, 4821217, 4821217, 2471751, 5166734, 5139607, 4114771, 4114771, 2904044, 2381051]⟩,
⟨51440,105971753899,20337315127,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 96932217, 98711595, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2070035, 2070035, 2749978, 4493199, 4493199, 4493199, 2353814, 4493199, 4493199, 4493199, 2353814, 4753620, 5539116, 4090875, 4015652, 2918429, 2381723]⟩,
⟨59598,105864427219,19199230551,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 170456466, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 96812421, 97447096, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2162290, 2230441, 2878806, 4631645, 4631645, 4631645, 2371816, 4631645, 4631645, 4631645, 2371816, 4961254, 5122051, 4095939, 4069108, 2903371, 2373911]⟩,
⟨49350,104725681561,17483805679,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 95541006, 95541011, 135430135, 160586905],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4477860, 4149688, 4149688, 2874874, 2394806]⟩,
⟨29424,126054383529,34429772773,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 186587746, 173403768, 173403768, 250671240, 202924353, 213758342, 135964272, 135964272, 135964272, 250203852, 135964272, 135964272, 135964272, 170456466, 127205838, 111204456, 114369763, 114369768, 138120289, 164569754],[2230441, 2230441, 2230441, 2230441, 2230441, 2035598, 2194842, 2194842, 1445062, 1838276, 1749054, 2863144, 2863144, 2863144, 1448911, 2863144, 2863144, 2863144, 2230441, 3067131, 3542048, 3431986, 3431985, 2815796, 2328477]⟩,
⟨50208,104725681561,17483798357,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 95541006, 95541011, 134503721, 160586905],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3724491, 3724491, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4917192, 4149688, 4149688, 2895219, 2394806]⟩,
⟨47855,105630987936,18173569310,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 146945235, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 96307408, 96307412, 134408769, 161353307],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2251119, 2251119, 2994918, 4831669, 4831669, 4831669, 2621991, 4831669, 4831669, 4831669, 2477261, 5178107, 4964003, 4117289, 4117288, 2897305, 2382043]⟩,
⟨54277,105021156318,17708941560,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 95791209, 95791214, 133974180, 160837108],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2303046, 2303046, 3056957, 4922266, 4922266, 4922266, 2525020, 4922266, 4922266, 4922266, 2525020, 5276691, 5212838, 4139111, 4139111, 2906849, 2390639]⟩]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 103759106571697728 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 103759106571697728 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 103759106571697728 ≤ 106083569900332614 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43214931930,0,221891599],
![0,0,0,0],
![1450728595874,112380910918,7706489012,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773590835],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403838,0,221094291],
![0,0,0,0],
![0,291611362812,61463931723,1998927601],
![2896082111772,0,0,0],
![38993232636952,0,0,0],
![0,1142950021269,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491431364,104846027513,17630978679,530133154]
  | some i => match i.val with
    | 1 => ![448875083390,132115998545,16816542967,401976795]
    | 3 => ![414177904920,122026641315,19099517167,437366589]
    | 4 => ![414177904920,132115998545,16816542967,437366589]
    | 5 => ![1065610860640,96814465963,16816766269,568050155]
    | 7 => ![1158599406970,96822735319,16822394767,518971580]
    | 9 => ![1046187356944,95260271276,17789606767,578440673]
    | 10 => ![1158196341172,96815625203,16816542967,519219080]
    | 12 => ![1003426502020,95260271276,17355714579,604362293]
    | 13 => ![1179585771134,97199415146,21031832684,508935707]
    | 15 => ![1660387416484,96814465963,16816766269,519210080]
    | 16 => ![2389514747944,128646463826,31401973567,273903814]
    | 17 => ![1380010500760,96814465963,16816766269,519210080]
    | 18 => ![1346073858224,97716059079,17439842467,499391027]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464548,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164584035, 164584035, 126407285, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75223921, 63805705, 95541006, 95541011, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2328239, 2328239, 3089491, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324522, 6317137, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,122025861312,19098438748,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 170456466, 179906010, 138175194, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98077649, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2230441, 2116304, 2814590, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 4149688, 4042452, 2943647, 2394806]⟩,
⟨67524,132115218542,16815464548,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164584035, 164584035, 126407285, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75223921, 62949534, 95541006, 95541011, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2328239, 2328239, 3089491, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324522, 6405038, 4149688, 4149688, 2943647, 2394806]⟩,
⟨52162,96813685960,16815744315,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 95541254, 95541259, 133415305, 160587153],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5559951, 4149678, 4149677, 2919122, 2394802]⟩,
⟨53724,96821955316,16821368635,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164623311, 164623311, 126437451, 80422460, 80422460, 80422460, 151412750, 80422460, 80422460, 80422460, 151412750, 75241872, 74500551, 95547508, 95547513, 133692131, 160593407],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2327585, 2327585, 3088646, 4965081, 4965081, 4965081, 2547590, 4965081, 4965081, 4965081, 2547590, 5323280, 5377286, 4149413, 4149413, 2913043, 2394698]⟩,
⟨51492,95259491273,17788587783,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171114665, 171114665, 131423079, 83593646, 83593646, 83593646, 157383194, 83593646, 83593646, 83593646, 157383194, 78208779, 71726722, 95541006, 96622193, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2222491, 2222491, 2962873, 4776466, 4776466, 4776466, 2448160, 4776466, 4776466, 4776466, 2448160, 5118038, 5598107, 4149688, 4103981, 2920392, 2382741]⟩,
⟨54930,96814845200,16815519549,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164584035, 164584035, 126407285, 80403273, 80403273, 80403273, 151376626, 80403273, 80403273, 80403273, 151376626, 75223921, 74490605, 95541006, 95541011, 133690931, 160586905],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2328239, 2328239, 3089491, 4966229, 4966229, 4966229, 2548192, 4966229, 4966229, 4966229, 2548192, 5324522, 5378078, 4149688, 4149688, 2913069, 2394806]⟩,
⟨51440,95259491273,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168202638, 168202638, 129186522, 82171049, 82171049, 82171049, 154704847, 82171049, 82171049, 82171049, 154704847, 76877822, 70671579, 95541006, 96140090, 133230183, 161185985],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2267976, 2267976, 3011990, 4861079, 4861079, 4861079, 2492765, 4861079, 4861079, 4861079, 2492765, 5210110, 5682105, 4149688, 4124362, 2923188, 2384829]⟩,
⟨59598,97198635143,21030770696,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192874572, 192874572, 148135585, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154258, 75018400, 97705843, 100224666, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 1959663, 1959663, 2602167, 4335678, 4335678, 4335678, 2258240, 4335678, 4335678, 4335678, 2258240, 4515853, 5338739, 4058170, 3951687, 2911671, 2378217]⟩,
⟨49350,96813685960,16815756245,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86882427, 95541254, 95541259, 135185948, 160587153],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4580857, 4149678, 4149677, 2880237, 2394802]⟩,
⟨29424,128645683823,31401049337,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 155418386, 155418386, 202924353, 202924353, 201589919, 128224357, 128224357, 128224357, 202924353, 128224357, 128224357, 128224357, 202924353, 119964506, 104874020, 111747040, 111747045, 137356551, 164047255],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2480882, 2480882, 1838276, 1838276, 1854394, 3038612, 3038612, 3038612, 1838276, 3038612, 3038612, 3038612, 1838276, 3269890, 3762167, 3523182, 3523182, 2832568, 2337178]⟩,
⟨50208,96813685960,16815748923,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 99372188, 99372188, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 79963984, 95541254, 95541259, 134351269, 160587153],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3987725, 3987725, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4996618, 4149678, 4149677, 2898567, 2394802]⟩,
⟨47855,97715279076,17438834662,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 97488075, 97488075, 168767254, 168767254, 129620171, 82446878, 82446878, 82446878, 155224155, 82446878, 82446878, 82446878, 155224155, 77135883, 79126580, 96233561, 96233566, 134250240, 161279460],[3351613, 3351613, 3351613, 3351613, 3351613, 3351613, 4067376, 4067376, 2258573, 2258573, 3002467, 4844673, 4844673, 4844673, 2484116, 4844673, 4844673, 4844673, 2484116, 5192258, 5054547, 4120410, 4120410, 2900786, 2383273]⟩,
⟨54277,104845247510,17629921836,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 146945235, 170050047, 130605408, 83073554, 83073554, 83073554, 156404008, 83073554, 83073554, 83073554, 156404008, 77722190, 73955024, 96445935, 96445939, 133626316, 161491834],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4642123, 4642123, 2621991, 2237209, 2980830, 4807400, 4807400, 4807400, 2464467, 4807400, 4807400, 4807400, 2464467, 5151699, 5420715, 4111432, 4111432, 2914488, 2379736]⟩]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 100639206149615200 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 100639206149615200 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 100639206149615200 ≤ 102963669478250086 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111352593664,0,0,477048273],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501823891604,58269934646,0,932590349],
![0,0,0,0],
![1523738472698,108796125396,6594642822,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9919971084,0,221094290],
![0,0,0,0],
![0,289852895511,61944631114,1974551643],
![2896082111772,0,0,0],
![38993232636952,0,0,0],
![0,1142661819566,58541743086,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817339162024,86284169221,21270219786,577850024]
  | some i => match i.val with
    | 1 => ![448875083390,129326713667,17447689766,401976795]
    | 3 => ![414177905408,119444545658,19683782066,437366609]
    | 4 => ![414177905408,126799288658,18019583966,437366609]
    | 5 => ![762962098234,87453509767,17447689766,620578836]
    | 7 => ![833158200024,86648593210,18419139478,565419224]
    | 9 => ![749698020064,87453509767,17447689766,632440875]
    | 10 => ![822464898368,86378967553,18519546566,573821624]
    | 12 => ![725478237244,88529118202,17447689766,655180361]
    | 13 => ![850029451024,87200613765,23145100356,554514620]
    | 15 => ![1557682161754,85938398567,17777678878,592537124]
    | 16 => ![2172913075024,124517695930,32038557266,332336399]
    | 17 => ![1273219129624,85938398567,17777678878,592537124]
    | 18 => ![1200476837008,89595579479,19268583778,529509224]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129325933664,17446611347,140361184,2766584,103142248,3828346,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161357879, 161357879, 123929454, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73749383, 63805705, 95541006, 95541011, 132401847, 160586905],[5744431, 5744431, 5744431, 5744431, 5744431, 5744431, 6849576, 6849576, 2381967, 2381967, 3158871, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5437085, 6317137, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,119443765655,19682703647,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176365211, 176365211, 135455703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98025558, 132298554, 160586905],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2159072, 2159072, 2874313, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 4149688, 4044654, 2943647, 2394806]⟩,
⟨67524,126798508655,18018505547,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 165196096, 165196096, 126877362, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75503660, 62949534, 95541006, 96176449, 132298554, 160586905],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2318046, 2318046, 3076328, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5305170, 6405038, 4149688, 4122825, 2943647, 2394806]⟩,
⟨52162,87452729764,17446667812,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68808279, 95541006, 95541011, 133005385, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718129, 5718129, 2381967, 2381967, 3158871, 5075257, 5075257, 5075257, 2597608, 5075257, 5075257, 5075257, 2597608, 5437085, 5842172, 4149688, 4149688, 2928124, 2394806]⟩,
⟨53724,86647813207,18418113346,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 74116251, 74116251, 167877677, 167877677, 128936927, 82012290, 82012290, 82012290, 154405949, 82012290, 82012290, 82012290, 154405949, 76729290, 70540403, 96620395, 96620399, 133214357, 161213438],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 5407880, 5407880, 2273387, 2273387, 3018660, 4870522, 4870522, 4870522, 2497742, 4870522, 4870522, 4870522, 2497742, 5220385, 5692548, 4104057, 4104057, 2923535, 2384372]⟩,
⟨51492,87452729764,17446670782,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161357879, 161357879, 123929454, 78647616, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68480982, 95541006, 95541011, 132965898, 160586905],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5780956, 5780956, 2381967, 2381967, 3158871, 5087681, 5075257, 5075257, 2597608, 5075257, 5075257, 5075257, 2597608, 5437085, 5871881, 4149688, 4149688, 2928991, 2394806]⟩,
⟨54930,86378187550,18518523148,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 146945235, 168551550, 129454489, 82341494, 82341494, 82341494, 155025747, 82341494, 82341494, 82341494, 155025747, 77037287, 70276544, 96399547, 96731963, 133182524, 161191659],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5455141, 5455141, 2621991, 2262165, 3006106, 4850941, 4850941, 4850941, 2487420, 4850941, 4850941, 4850941, 2487420, 5199079, 5713553, 4113393, 4099341, 2924234, 2384735]⟩,
⟨51440,88528338199,17446663434,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 67883344, 95541006, 95541011, 132893796, 160586905],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5903013, 5903013, 2381967, 2381967, 3158871, 5075257, 5075257, 5075257, 2597608, 5075257, 5075257, 5075257, 2597608, 5437085, 5926130, 4149688, 4149688, 2930575, 2394806]⟩,
⟨59598,87199833762,23144038368,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199595537, 199595537, 153297551, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 97316812, 101871467, 133264583, 161247799],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5336352, 5336352, 1878483, 1878483, 2516201, 4588418, 4588418, 4588418, 2410432, 4588418, 4588418, 4588418, 2410432, 4588418, 5659406, 4074616, 3882068, 2922432, 2383800]⟩,
⟨49350,85937618564,17776668854,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 88418407, 95907661, 95907665, 135371257, 160953560],[3943300, 3943300, 3943300, 3943300, 3943300, 3943300, 3593017, 3593017, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4502511, 4134188, 4134188, 2876167, 2388700]⟩,
⟨29424,124516915927,32037633036,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 148497487, 148497487, 202924353, 250671240, 199140112, 126666119, 126666119, 126666119, 202924353, 126666119, 126666119, 126666119, 202924353, 118506645, 103599546, 111753081, 111753086, 137202791, 163942063],[1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2596140, 2596140, 1838276, 1445062, 1883984, 3082243, 3082243, 3082243, 1838276, 3082243, 3082243, 3082243, 1838276, 3310711, 3809014, 3522972, 3522972, 2835945, 2338930]⟩,
⟨50208,85937618564,17776661532,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 98547793, 98547793, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 81399134, 95907661, 95907665, 134524414, 160953560],[3943300, 3943300, 3943300, 3943300, 3943300, 3943300, 4022576, 4022576, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4906991, 4134188, 4134188, 2894765, 2388700]⟩,
⟨47855,89594799476,19267575973,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 94509255, 94509255, 173578645, 173578645, 133315506, 84797354, 84797354, 84797354, 159649433, 84797354, 84797354, 84797354, 159649433, 79334947, 79604184, 97564222, 97564226, 134307861, 161961541],[3404045, 3404045, 3404045, 3404045, 3404045, 3404045, 4194860, 4194860, 2192730, 2192730, 2921314, 4704872, 4704872, 4704872, 2410419, 4704872, 4704872, 4704872, 2410419, 5040133, 5021508, 4064157, 4064157, 2899521, 2371913]⟩,
⟨54277,86283389218,21269162943,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 73238000, 73238000, 187012445, 187012445, 143633218, 85769061, 85769061, 85769061, 157833740, 85769061, 85769061, 85769061, 157833740, 85474936, 70150059, 96293681, 99788266, 133167264, 161181220],[3878180, 3878180, 3878180, 3878180, 3878180, 3878180, 5477796, 5477796, 2030469, 2030469, 2694726, 4647078, 4647078, 4647078, 2440657, 4647078, 4647078, 4647078, 2440657, 4664571, 5723623, 4117869, 3970136, 2924569, 2384909]⟩]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 98101144418557583 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 98101144418557583 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 98101144418557583 ≤ 100425607747192469 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43516768035,0,221389680],
![0,0,0,0],
![1450728595874,112949328139,8411753435,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,749605819],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094290],
![0,0,0,0],
![0,338545330295,65519222420,1827497020],
![4226344390714,0,0,0],
![39362061586350,0,0,0],
![0,1069116819974,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1056430056150,98101907665,15717733153,573463457]
  | some i => match i.val with
    | 1 => ![448875083390,136972068021,15717733153,401976795]
    | 3 => ![414177904920,126521999967,18082327385,437366589]
    | 4 => ![414177904920,136972068021,15717733153,437366589]
    | 5 => ![1065610860640,95944237310,16111501985,568552074]
    | 7 => ![1158599406970,96822735319,16822394885,518971488]
    | 9 => ![1046187356944,94958470160,17789606661,578942592]
    | 10 => ![1158196341172,96815504895,16816542591,519174949]
    | 12 => ![1003426657944,94958666865,17355714576,604864212]
    | 13 => ![1179585755544,115674324409,17127108061,509437626]
    | 15 => ![1378921089206,95944237310,16111501985,543691097]
    | 16 => ![2027450045794,120611544600,27365093386,308577008]
    | 17 => ![1128507186574,95944237310,16111501985,543691097]
    | 18 => ![1091525846944,95618947237,16703852285,554689086]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136971288018,15716654734,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 161942793, 161942793, 124378703, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 74016727, 63805705, 99609600, 99609600, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2372226, 2372226, 3146292, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5415803, 6317137, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,126521219964,18081248966,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 177812553, 170456466, 136567333, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102236927, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2141590, 2230441, 2849900, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3977689, 3866619, 2832564, 2311258]⟩,
⟨67524,136971288018,15716654734,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 161942793, 161942793, 124378703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 74016727, 62949534, 99609600, 99609600, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2372226, 2372226, 3146292, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5415803, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,95943457307,16110480031,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 100047121, 100047121, 138473479, 166041181],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5559951, 3959193, 3959193, 2808040, 2303972]⟩,
⟨53724,96821955316,16821368753,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 169356629, 169356629, 130072835, 82734802, 82734802, 82734802, 155766234, 82734802, 82734802, 82734802, 155766234, 77405260, 74500551, 100837002, 100837002, 138750305, 166557054],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2248757, 2248757, 2992526, 4827548, 4827548, 4827548, 2475089, 4827548, 4827548, 4827548, 2475089, 5173623, 5377286, 3925800, 3925800, 2801960, 2295381]⟩,
⟨51492,94957690157,17788587677,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 175847984, 175847984, 135058463, 85905989, 85905989, 85905989, 161381144, 85905989, 85905989, 85905989, 161381144, 80372167, 71726722, 99609600, 99609600, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2165319, 2165319, 2883037, 4638933, 4638933, 4638933, 2381579, 4638933, 4638933, 4638933, 2381579, 4968381, 5598107, 3977689, 3977689, 2809309, 2299194]⟩,
⟨54930,96814724892,16815519173,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 169317353, 169317353, 130042669, 82715615, 82715615, 82715615, 155730110, 82715615, 82715615, 82715615, 155730110, 77387308, 74490605, 100830499, 100830499, 138749105, 166556233],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2249411, 2249411, 2993188, 4828689, 4828689, 4828689, 2475690, 4828689, 4828689, 4828689, 2475690, 5174865, 5378078, 3926075, 3926075, 2801986, 2295395]⟩,
⟨51440,94957886862,17354688244,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 172935956, 170456466, 132821906, 84483392, 84483392, 84483392, 159007131, 84483392, 84483392, 84483392, 159007131, 79041210, 70671579, 99609600, 99609600, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2200492, 2230441, 2932154, 4723546, 4723546, 4723546, 2421115, 4723546, 4723546, 4723546, 2421115, 5060453, 5682105, 3977689, 3977689, 2812105, 2300644]⟩,
⟨59598,115673544406,17126046073,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171401685, 171401685, 131643522, 83733862, 83733862, 83733862, 157647181, 83733862, 83733862, 83733862, 157647181, 78339963, 75018400, 101175572, 101175572, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2219024, 2219024, 2958032, 4768126, 4768126, 4768126, 2443764, 4768126, 4768126, 4768126, 2443764, 5108963, 5338739, 3911487, 3911487, 2800588, 2294669]⟩,
⟨49350,95943457307,16110491961,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99311705, 99311705, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 79937102, 100047121, 100047121, 139406200, 166041181],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3990282, 3990282, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4998478, 3959193, 3959193, 2787556, 2303972]⟩,
⟨29424,120610764597,27364169156,0,0,0,0,[183658275, 183658275, 183658275, 183658275, 183658275, 183658275, 135317082, 135317082, 202924353, 170456466, 184416642, 117301027, 117301027, 117301027, 170456466, 117301027, 117301027, 117301027, 202924353, 109744826, 95939887, 112551111, 112551111, 141336863, 168326607],[2070982, 2070982, 2070982, 2070982, 2070982, 2070982, 2877357, 2877357, 1838276, 2230441, 2061822, 3344468, 3344468, 3344468, 2230441, 3344468, 3344468, 3344468, 1838276, 3592802, 4132825, 3495223, 3495223, 2745157, 2265911]⟩,
⟨50208,95943457307,16110484639,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 73758009, 100047121, 100047121, 138660721, 166041181],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4668488, 4668488, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5436399, 3959193, 3959193, 2803927, 2303972]⟩,
⟨47855,95618167234,16702844480,0,0,0,0,[106365784, 106365784, 106365784, 106365784, 106365784, 106365784, 83355931, 83355931, 168561041, 168561041, 129461790, 82346138, 82346138, 82346138, 155034489, 82346138, 82346138, 82346138, 155034489, 77041632, 72845472, 100705288, 100705288, 138550628, 166420448],[3710296, 3710296, 3710296, 3710296, 3710296, 3710296, 4790605, 4790605, 2262007, 2262007, 3005945, 4850665, 4850665, 4850665, 2487275, 4850665, 4850665, 4850665, 2487275, 5198778, 5509045, 3931369, 3931369, 2806345, 2297656]⟩,
⟨47901,98101127662,15716709784,0,0,0,0,[102945824, 102945824, 102945824, 102945824, 102945824, 102945824, 81407473, 81407473, 161942793, 161942793, 124378703, 79112961, 79112961, 79112961, 148947335, 79112961, 79112961, 79112961, 148947335, 74016727, 71979469, 99609600, 99609600, 138446148, 165603660],[3836650, 3836650, 3836650, 3836650, 3836650, 3836650, 4906495, 4906495, 2372226, 2372226, 3146292, 5055489, 5055489, 5055489, 2588649, 5055489, 5055489, 5055489, 2588649, 5415803, 5577986, 3977689, 3977689, 2808640, 2311258]⟩]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 101334889667589940 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 101334889667589940 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 101334889667589940 ≤ 103613341761300270 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28448745429,0,191665253],
![0,0,0,0],
![1383323116826,119235036057,7038439817,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,824888674],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094291],
![0,0,0,0],
![0,390529624454,69572950400,1660275411],
![5962724447242,0,0,0],
![39101504130282,0,0,0],
![0,997802438996,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998184,491826744]
  | some i => match i.val with
    | 1 => ![448875083390,129162639614,17484815361,401976818]
    | 3 => ![414177904920,121946762481,19117595315,437366520]
    | 4 => ![414177904920,129162639614,17484815361,437366520]
    | 5 => ![1379631211824,104726784197,17484815464,524484564]
    | 7 => ![1510346136990,105721166681,18242680379,476911397]
    | 9 => ![1353569983128,104726395329,20647662435,535429955]
    | 10 => ![1509145258740,105702129349,18228175715,477317571]
    | 12 => ![1289118836008,105972543483,20338341459,562498636]
    | 13 => ![1519429815210,105865194875,19200292715,473839315]
    | 15 => ![1876740662742,104726784197,17484815464,498132477]
    | 16 => ![2858963651370,144830184791,34430696843,273903814]
    | 17 => ![1644122407595,104726784197,17484815464,498132477]
    | 18 => ![1612226968170,105631767939,18174577115,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161859611,17483736942,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,121945982478,19116516896,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 170456466, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 106365448, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2168994, 2230441, 2888168, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3773391, 3710308, 2736079, 2238701]⟩,
⟨67524,129161859611,17483736942,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,104726004194,17483793510,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 104551248, 104551248, 143168014, 169960505],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5361315, 3773391, 3773391, 2704943, 2238701]⟩,
⟨53724,105720386678,18241654247,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 105393320, 105393320, 143557151, 170802577],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2243508, 2243508, 2987209, 4818388, 4818388, 4818388, 2470260, 4818388, 4818388, 4818388, 2470260, 5163656, 5137557, 3744111, 3744111, 2696397, 2226260]⟩,
⟨51492,104725615326,20646643451,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 104551248, 104551248, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2044960, 2044960, 2714962, 4394984, 4394984, 4394984, 2294223, 4394984, 4394984, 4394984, 2294223, 4697186, 5412510, 3773391, 3773391, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152297,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 105377204, 105377204, 143553576, 170786461],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2621991, 2245129, 2988851, 4821217, 4821217, 4821217, 2471751, 4821217, 4821217, 4821217, 2471751, 5166734, 5139607, 3744671, 3744671, 2696476, 2226455]⟩,
⟨51440,105971763480,20337315127,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 107177613, 107177613, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2070035, 2070035, 2749978, 4493199, 4493199, 4493199, 2353814, 4493199, 4493199, 4493199, 2353814, 4753620, 5539116, 3682068, 3682068, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230727,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 106457334, 106457334, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2162290, 2162290, 2878806, 4631645, 4631645, 4631645, 2371816, 4631645, 4631645, 4631645, 2371816, 4961254, 5122051, 3707113, 3707113, 2695803, 2221277]⟩,
⟨49350,104726004194,17483805440,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 104551248, 104551248, 144647903, 169960505],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4575791, 3773391, 3773391, 2672443, 2238701]⟩,
⟨29424,144829404788,34429772613,0,0,0,0,[202924353, 202924353, 202924353, 231078418, 231078418, 231078418, 173403768, 173403768, 170456466, 170456466, 213758342, 135964272, 135964272, 135964272, 202924353, 135964272, 135964272, 135964272, 202924353, 127205838, 111204456, 123380005, 123380005, 147571969, 173943354],[1838276, 1838276, 1838276, 1606417, 1606417, 1606417, 2194842, 2194842, 2230441, 2230441, 1749054, 2863144, 2863144, 2863144, 1838276, 2863144, 2863144, 2863144, 1838276, 3067131, 3542048, 3174255, 3174255, 2611554, 2188324]⟩,
⟨50208,104726004194,17483798118,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 104551248, 104551248, 143955401, 169960505],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3724491, 3724491, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4917192, 3773391, 3773391, 2687651, 2238701]⟩,
⟨47855,105630987936,18173569310,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 105317650, 105317650, 143860449, 170726907],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2251119, 2251119, 2994918, 4831669, 4831669, 4831669, 2477261, 4831669, 4831669, 4831669, 2477261, 5178107, 4964003, 3746742, 3746742, 2689736, 2227174]⟩,
⟨54277,105021156318,17708941341,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 104801451, 104801451, 143425860, 170210708],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2303046, 2303046, 3056957, 4922266, 4922266, 4922266, 2525020, 4922266, 4922266, 4922266, 2525020, 5276691, 5212838, 3764691, 3764691, 2699280, 2234534]⟩]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 107426283306239927 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 107426283306239927 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 107426283306239927 ≤ 109750746634874813 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28684069511,0,191665253],
![0,0,0,0],
![1383323116826,118999711975,7038439817,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,824888674],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221366027],
![0,0,0,0],
![0,390764948536,70019315193,1644482868],
![5962724447242,0,0,0],
![39101504130282,0,0,0],
![0,995121038471,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164857718,107172860640,17038450573,531820132]
  | some i => match i.val with
    | 1 => ![448875083390,131135300441,17038450522,401976818]
    | 3 => ![414177904920,121711438399,19170843171,437366520]
    | 4 => ![414177904920,131135300441,17038450522,437366520]
    | 5 => ![1379631211824,104726594085,17484815464,524484564]
    | 7 => ![1510346136990,105721166681,18242680379,476911397]
    | 9 => ![1353569983128,104491071247,20647662435,535429955]
    | 10 => ![1509145258740,105702129349,18228175822,477317571]
    | 12 => ![1289118836008,105737219401,20338341459,562498636]
    | 13 => ![1519429815210,105865194875,19200292822,473839315]
    | 15 => ![1740316220004,104726594085,17484815464,498132065]
    | 16 => ![2578788595520,135148841595,31852604794,273903814]
    | 17 => ![1447600879346,104726594085,17484815464,498132065]
    | 18 => ![1416037852662,105021668239,18044981825,509194184]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372103,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 161589784, 161589784, 124107588, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73855389, 63805705, 104551248, 104551248, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2378105, 2378105, 3153883, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5428646, 6317137, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,121710658396,19169764752,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175901144, 175901144, 135099303, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 106920573, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2164677, 2164677, 2882140, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3773391, 3691006, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372103,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 161589784, 161589784, 124107588, 76965330, 76965330, 76965330, 115173298, 76965330, 76965330, 76965330, 141632958, 73855389, 62949534, 104551248, 104551248, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2378105, 2378105, 3153883, 5204056, 5204056, 5204056, 3404045, 5204056, 5204056, 5204056, 2738654, 5428646, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,104725814082,17483793510,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 146945235, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 105047209, 105047209, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2621991, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5361315, 3756145, 3756145, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654247,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 105889281, 105889281, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2243508, 2243508, 2987209, 4818388, 4818388, 4818388, 2470260, 4818388, 4818388, 4818388, 2470260, 5163656, 5137557, 3726865, 3726865, 2696397, 2221500]⟩,
⟨51492,104490291244,20646643451,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 104551248, 104551248, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2230441, 2044960, 2714962, 4394984, 4394984, 4394984, 2294223, 4394984, 4394984, 4394984, 2294223, 4697186, 5412510, 3773391, 3773391, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152404,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 105873165, 105873165, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2245129, 2245129, 2988851, 4821217, 4821217, 4821217, 2471751, 4821217, 4821217, 4821217, 2471751, 5166734, 5139607, 3727426, 3727426, 2696476, 2221530]⟩,
⟨51440,105736439398,20337315127,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 107177613, 107177613, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2070035, 2070035, 2749978, 4493199, 4493199, 4493199, 2353814, 4493199, 4493199, 4493199, 2353814, 4753620, 5539116, 3682068, 3682068, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230834,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 106953295, 106953295, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2230441, 2162290, 2878806, 4631645, 4631645, 4631645, 2371816, 4631645, 4631645, 4631645, 2371816, 4961254, 5122051, 3689868, 3689868, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805440,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 83601253, 105047209, 105047209, 144241769, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4776014, 3756145, 3756145, 2681362, 2230441]⟩,
⟨29424,135148061592,31851680564,0,0,0,0,[209045750, 209045750, 209045750, 202924353, 202924353, 202924353, 157848849, 157848849, 202924353, 170456466, 200469208, 127511512, 127511512, 127511512, 202924353, 127511512, 127511512, 127511512, 202924353, 119297580, 104290987, 121011419, 121011419, 146737891, 173372733],[1787864, 1787864, 1787864, 1838276, 1838276, 1838276, 2440405, 2440405, 1838276, 2230441, 1867931, 3058572, 3058572, 3058572, 1838276, 3058572, 3058572, 3058572, 1838276, 3288564, 3782440, 3240576, 3240576, 2626545, 2195217]⟩,
⟨50208,104725814082,17483798118,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 76378351, 105047209, 105047209, 143370359, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2621991, 5324475, 5244662, 3756145, 3756145, 2700499, 2230441]⟩,
⟨47855,105020888236,18043974020,0,0,0,0,[114789058, 114789058, 114789058, 114789058, 114789058, 114789058, 93294632, 93294632, 168345027, 168345027, 129295894, 82240617, 82240617, 82240617, 154835823, 82240617, 82240617, 82240617, 154835823, 76942908, 75599517, 105669616, 105669616, 143276396, 171004605],[3417406, 3417406, 3417406, 3417406, 3417406, 3417406, 4256211, 4256211, 2265604, 2265604, 3009588, 4856941, 4856941, 4856941, 2490583, 4856941, 4856941, 4856941, 2490583, 5205607, 5298539, 3734503, 3734503, 2702563, 2223820]⟩,
⟨47901,107172080637,17037427204,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 161589784, 161589784, 124107588, 78940514, 78940514, 78940514, 148622668, 78940514, 78940514, 78940514, 148622668, 73855389, 74270173, 104551248, 104551248, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2378105, 2378105, 3153883, 5067419, 5067419, 5067419, 2594056, 5067419, 5067419, 5067419, 2594056, 5428646, 5395626, 3773391, 3773391, 2706085, 2238701]⟩]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 106127771810846109 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 106127771810846109 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 106127771810846109 ≤ 108406223904556439 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![1304465680226,119154887325,6461133391,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793422329],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9189542821,0,209224501],
![0,0,0,0],
![0,460815675745,77909053098,1412520774],
![8489993979304,0,0,0],
![38558561787600,0,0,0],
![0,909680604798,56853935701,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479614041,421757557]
  | some i => match i.val with
    | 1 => ![448875083390,131246336823,17013326141,401976915]
    | 3 => ![414177904920,131246345707,17013326141,437366520]
    | 4 => ![414177904920,131246345707,17013326141,437366520]
    | 5 => ![1841742202754,119030573715,18226608390,521250796]
    | 7 => ![2031583372408,116447683673,20105349963,429976695]
    | 9 => ![1820632544470,118352539382,24537132717,483211117]
    | 10 => ![2028971149360,116411194261,20079497441,430544534]
    | 12 => ![1706045917540,117941535682,23410141205,516839821]
    | 13 => ![2016829210360,116241795882,19959336265,433183324]
    | 15 => ![2506625259190,115290801478,19285882410,447973255]
    | 16 => ![4271651092462,155127219061,45093885041,332336399]
    | 17 => ![2190657449360,115291103987,19285882391,447973255]
    | 18 => ![2477244329360,116364409008,20046367907,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247722,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111504922, 112648236, 147760845, 175818840],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2696350, 5204056, 5204056, 5204056, 2696350, 5575759, 6317137, 3531601, 3491846, 2608408, 2165671]⟩,
⟨67524,131245565704,17012247722,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 112648236, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3543747, 3491846, 2610129, 2165671]⟩,
⟨67524,131245565704,17012247722,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 112648236, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 2445439, 2445439, 3240832, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5575759, 6405038, 3543747, 3491846, 2610129, 2165671]⟩,
⟨52162,119029793712,18225586436,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 113996327, 113996327, 149508516, 177085148],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2309830, 2309830, 3065718, 4934102, 4934102, 4934102, 2531260, 4934102, 4934102, 4934102, 2531260, 5289571, 5112301, 3444970, 3444970, 2579303, 2150376]⟩,
⟨53724,116446903670,20104323831,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 170456466, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 116083818, 116083818, 150073671, 177471790],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2135721, 2230441, 2841704, 4568946, 4568946, 4568946, 2338123, 4568946, 4568946, 4568946, 2338123, 4901457, 4813194, 3378551, 3378551, 2569891, 2145706]⟩,
⟨51492,118351759379,24536113733,0,0,0,0,[120924051, 120924051, 120924051, 120924051, 120924051, 120924051, 102558010, 102558010, 208041952, 170456466, 159784783, 95086603, 95086603, 95086603, 170456466, 95086603, 95086603, 95086603, 174980044, 95086603, 77770827, 117202602, 121008021, 149445673, 177042155],[3243023, 3243023, 3243023, 3243023, 3243023, 3243023, 3853045, 3853045, 1796131, 2230441, 2408165, 4168898, 4168898, 4168898, 2230441, 4168898, 4168898, 4168898, 2175803, 4168898, 5148334, 3347224, 3240672, 2580350, 2150895]⟩,
⟨54930,116410414258,20078474023,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 116055093, 116055093, 150065894, 177466470],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2137817, 2137817, 2844631, 4573228, 4573228, 4573228, 2340781, 4573228, 4573228, 4573228, 2340781, 4906173, 4817028, 3379355, 3379355, 2570021, 2145770]⟩,
⟨51440,117940755679,23409114873,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 200478250, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 116049006, 119755808, 149104550, 176808781],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 1867821, 1867821, 2621991, 4340314, 4340314, 4340314, 2261052, 4340314, 4340314, 4340314, 2261052, 4340314, 5343932, 3379525, 3275734, 2586031, 2153714]⟩,
⟨59598,116241015879,19958274277,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 177318485, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 163089206, 81044282, 82612079, 115921580, 115921580, 150029748, 177441741],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2147558, 2230441, 2858233, 4596205, 4596205, 4596205, 2353134, 4596205, 4596205, 4596205, 2353134, 4928096, 4834848, 3383093, 3383093, 2570623, 2146069]⟩,
⟨49350,115290021475,19284872386,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94698049, 115173298, 115173298, 151487865, 178343903],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2230441, 2202151, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 4185324, 3404045, 3404045, 2546339, 2135172]⟩,
⟨29424,155126439058,45092960811,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 238634989, 238634989, 202924353, 170456466, 202924353, 169032737, 169032737, 169032737, 170456466, 169032737, 169032737, 169032737, 202924353, 158144125, 138250977, 141878113, 143848857, 156742325, 182034046],[1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1544185, 1544185, 1838276, 2230441, 1838276, 2254151, 2254151, 2254151, 2230441, 2254151, 2254151, 2254151, 1838276, 2435488, 2812926, 2733270, 2689991, 2458833, 2090601]⟩,
⟨50208,115290323984,19284865045,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86901379, 115173298, 115173298, 150547232, 177795770],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2202151, 2202151, 2934469, 4727535, 4727535, 4727535, 2422365, 4727535, 4727535, 4727535, 2422365, 5064793, 4579730, 3404045, 3404045, 2562005, 2141793]⟩,
⟨47855,116363629005,20045360102,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 170456466, 170456466, 136636510, 86909730, 86909730, 86909730, 146945235, 86909730, 86909730, 86909730, 163626438, 81311251, 93973061, 116018282, 116018282, 151400398, 178379450],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2230441, 2230441, 2848381, 4579233, 4579233, 4579233, 2621991, 4579233, 4579233, 4579233, 2344187, 4912218, 4221943, 3380386, 3380386, 2547796, 2134743]⟩,
⟨60285,116975288956,20478525656,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 146945235, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 116499667, 116499667, 150186255, 177548813],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2621991, 2105382, 2799337, 4506965, 4506965, 4506965, 2299648, 4506965, 4506965, 4506965, 2299648, 4833173, 4757690, 3366907, 3366907, 2568016, 2144776]⟩]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 116894782062064070 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 116894782062064070 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 116894782062064070 ≤ 119286471922660710 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11453201210,0,228520089],
![0,0,0,0],
![1456833127870,135849094215,6144146128,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,819289273],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9919971084,0,221094290],
![0,0,0,0],
![0,337026853504,65276387391,1833702402],
![4417219476650,0,0,0],
![39362061586350,0,0,0],
![0,1072260274515,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,111558934383,25949748158,424248241]
  | some i => match i.val with
    | 1 => ![448875074496,125877440188,18228175484,401976795]
    | 3 => ![414177914414,119452753814,19681925621,437366530]
    | 4 => ![414177914414,125877440188,18228175484,437366530]
    | 5 => ![1379631215954,105702180453,18228175484,524484564]
    | 7 => ![1510346136990,105721166681,18242680721,476911397]
    | 9 => ![1353569999030,105702180453,20647662468,535429955]
    | 10 => ![1509145258740,105702180453,18228175484,477318252]
    | 12 => ![1289118836008,106318407003,20338341318,562498636]
    | 13 => ![1519429815210,105865232667,19200292468,473839315]
    | 15 => ![2380900046430,105702180453,18228175484,477318252]
    | 16 => ![4193117053520,139785790185,45845109453,332336399]
    | 17 => ![2380900046430,105702180453,18228175484,477318252]
    | 18 => ![2210981840430,115795744662,24691799988,361442059]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125876660185,18227097065,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 163572544, 163572544, 125630448, 72253512, 72253512, 72253512, 150446339, 72253512, 72253512, 72253512, 150446339, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2345084, 2345084, 3111242, 5556170, 5556170, 5556170, 2563685, 5556170, 5556170, 5556170, 2563685, 5556170, 6834333, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,119451973811,19680847202,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 170456466, 173329254, 133124003, 71206714, 71206714, 71206714, 159420103, 71206714, 71206714, 71206714, 159420103, 71206714, 58239593, 99609600, 101224878, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2230441, 2195742, 2925519, 5639504, 5639504, 5639504, 2414238, 5639504, 5639504, 5639504, 2414238, 5639504, 6934861, 3977689, 3909403, 2832564, 2311258]⟩,
⟨67524,125876660185,18227097065,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 163572544, 163572544, 125630448, 71206714, 71206714, 71206714, 150446339, 71206714, 71206714, 71206714, 150446339, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2345084, 2345084, 3111242, 5639504, 5639504, 5639504, 2563685, 5639504, 5639504, 5639504, 2563685, 5639504, 6934861, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,105701400450,18227153530,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 99609600, 99609600, 138774508, 165603660],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5736267, 3977689, 3977689, 2801429, 2311258]⟩,
⟨53724,105720386678,18241654589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 163669892, 163669892, 125705215, 79956698, 79956698, 79956698, 150535875, 79956698, 79956698, 79956698, 150535875, 74806113, 73216677, 99625717, 99625717, 139163645, 165619777],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2343463, 2343463, 3109149, 4997122, 4997122, 4997122, 2562194, 4997122, 4997122, 4997122, 2562194, 5353425, 5479493, 3977007, 3977007, 2792883, 2310990]⟩,
⟨51492,105701400450,20646643484,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 146945235, 170456466, 138102030, 84788604, 84788604, 84788604, 165381444, 84788604, 84788604, 84788604, 165381444, 82183359, 69348149, 99609600, 99609600, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2621991, 2230441, 2816197, 4705393, 4705393, 4705393, 2314959, 4705393, 4705393, 4705393, 2314959, 4860347, 5793167, 3977689, 3977689, 2803132, 2295989]⟩,
⟨54930,105701400450,18227152066,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 73187045, 99609600, 99609600, 139160070, 165603660],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2621991, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5481852, 3977689, 3977689, 2792961, 2311258]⟩,
⟨51440,106317627000,20337314986,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 177734731, 177734731, 136507591, 82844142, 82844142, 82844142, 163472054, 82844142, 82844142, 82844142, 163472054, 81234521, 67757783, 101044055, 101044055, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2142530, 2142530, 2851212, 4821045, 4821045, 4821045, 2346758, 4821045, 4821045, 4821045, 2346758, 4916782, 5937528, 3917047, 3917047, 2807346, 2298175]⟩,
⟨59598,105864452664,19199230480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 170096819, 170096819, 130641360, 83096410, 83096410, 83096410, 156447061, 83096410, 83096410, 83096410, 156447061, 77743574, 73440824, 99989159, 99989159, 139190687, 166683790],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2236430, 2236430, 2980041, 4806041, 4806041, 4806041, 2463750, 4806041, 4806041, 4806041, 2463750, 5150220, 5461649, 3961643, 3961643, 2792289, 2293270]⟩,
⟨49350,105701400450,18227165460,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 94698049, 99609600, 99609600, 141755273, 165603660],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3651119, 3651119, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4185324, 3977689, 3977689, 2735968, 2311258]⟩,
⟨29424,139785010182,45844185223,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 211429232, 250671240, 202924353, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 130295082, 130295082, 147150221, 172303726],[1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1768235, 1445062, 1838276, 1445062, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2230441, 2230441, 2413305, 2787353, 2987645, 2987645, 2618578, 2208129]⟩,
⟨50208,105701400450,18227158138,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 94698049, 99609600, 99609600, 141755273, 165603660],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3651119, 3651119, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4185324, 3977689, 3977689, 2735968, 2311258]⟩,
⟨47855,115794964659,24690792183,0,0,0,0,[158727005, 158727005, 158727005, 158727005, 158727005, 158727005, 152418427, 152418427, 206952574, 202924353, 158948099, 101101353, 101101353, 101101353, 190345255, 101101353, 101101353, 101101353, 170456466, 94588689, 90505226, 106791405, 106791405, 141249429, 168266790],[2425781, 2425781, 2425781, 2425781, 2425781, 2425781, 2530842, 2530842, 1805102, 1838276, 2422099, 3914625, 3914625, 3914625, 1990213, 3914625, 3914625, 3914625, 2230441, 4190848, 4397105, 3695497, 3695497, 2747077, 2266907]⟩,
⟨67749,111558154380,25948620587,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 170456466, 202924353, 165432369, 94822572, 94822572, 94822572, 170456466, 94822572, 94822572, 94822572, 170456466, 94822572, 77554878, 108189125, 108189125, 139687029, 167197899],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3374219, 3374219, 2230441, 1838276, 2314111, 4180060, 4180060, 4180060, 2230441, 4180060, 4180060, 4180060, 2230441, 4180060, 5163273, 3646896, 3646896, 2781389, 2284708]⟩]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 111513692889175277 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 111513692889175277 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 111513692889175277 ≤ 113988901197601899 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12722183075,0,228520089],
![0,0,0,0],
![1456833127870,135555903095,6887506234,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798474990],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9919971085,0,227501360],
![0,0,0,0],
![0,337320044624,65890593253,1801329833],
![4417219476650,0,0,0],
![39362061586350,0,0,0],
![0,1068601238880,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,108092217186,16870609577,540621095]
  | some i => match i.val with
    | 1 => ![448875074496,131877055855,16870609524,401976795]
    | 3 => ![414177914414,121805447386,19149567853,437366530]
    | 4 => ![414177914414,131877055855,16870609524,437366530]
    | 5 => ![1379631215954,104726555681,17484815378,524484564]
    | 7 => ![1510346136990,105721166681,18242680350,476911397]
    | 9 => ![1353569999030,104433198587,20647662468,535429955]
    | 10 => ![1509145258740,105702129349,18228175753,477317571]
    | 12 => ![1289118836008,105049425137,20338341396,562498636]
    | 13 => ![1519429815210,105865194875,19200292753,473839315]
    | 15 => ![1740316222768,104726555681,17484815378,498132134]
    | 16 => ![2647338578520,132459048250,30877938088,332336399]
    | 17 => ![1447600869994,104726555681,17484815378,498132134]
    | 18 => ![1415841553500,104996163347,18050023532,509276730]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131876275852,16869531105,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 159450357, 159450357, 122464438, 72253512, 72253512, 72253512, 146654945, 72253512, 72253512, 72253512, 146654945, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2413734, 2413734, 3199891, 5556170, 5556170, 5556170, 2628366, 5556170, 5556170, 5556170, 2628366, 5556170, 6834333, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,121804667383,19148489434,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 146945235, 174745378, 134211645, 71206714, 71206714, 71206714, 160722587, 71206714, 71206714, 71206714, 160722587, 71206714, 58239593, 99609600, 102141776, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2621991, 2178637, 2901634, 5639504, 5639504, 5639504, 2392547, 5639504, 5639504, 5639504, 2392547, 5639504, 6934861, 3977689, 3870641, 2832564, 2311258]⟩,
⟨67524,131876275852,16869531105,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 159450357, 159450357, 122464438, 71206714, 71206714, 71206714, 146654945, 71206714, 71206714, 71206714, 146654945, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2413734, 2413734, 3199891, 5639504, 5639504, 5639504, 2628366, 5639504, 5639504, 5639504, 2628366, 5639504, 6934861, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,104725775678,17483793424,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 100292051, 100292051, 138774508, 166286111],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5736267, 3948838, 3948838, 2801429, 2299893]⟩,
⟨53724,105720386678,18241654218,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 168658886, 168658886, 129536968, 82393944, 82393944, 82393944, 155124518, 82393944, 82393944, 82393944, 155124518, 77086359, 73216677, 101134123, 101134123, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2260377, 2260377, 3004294, 4847822, 4847822, 4847822, 2485776, 4847822, 4847822, 4847822, 2485776, 5195684, 5479493, 3913240, 3913240, 2792883, 2290671]⟩,
⟨51492,104432418584,20646643484,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 170456466, 184799706, 141933783, 84788604, 84788604, 84788604, 169970086, 84788604, 84788604, 84788604, 169970086, 84463605, 69348149, 99609600, 99609600, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2230441, 2057195, 2732048, 4705393, 4705393, 4705393, 2238541, 4705393, 4705393, 4705393, 2238541, 4724723, 5793167, 3977689, 3977689, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152335,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 168561538, 168561538, 129462201, 82346388, 82346388, 82346388, 155034981, 82346388, 82346388, 82346388, 146945235, 77041866, 73187045, 101118007, 101118007, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2261999, 2261999, 3005936, 4850650, 4850650, 4850650, 2487267, 4850650, 4850650, 4850650, 2621991, 5198762, 5481852, 3913921, 3913921, 2792961, 2290712]⟩,
⟨51440,105048645134,20337315064,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 182723725, 182723725, 140339345, 82844142, 82844142, 82844142, 168060697, 82844142, 82844142, 82844142, 168060697, 82844142, 67757783, 101044055, 101044055, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2082270, 2082270, 2767063, 4821045, 4821045, 4821045, 2270340, 4821045, 4821045, 4821045, 2270340, 4821045, 5937528, 3917047, 3917047, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230765,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 170456466, 175085813, 134473113, 85533656, 85533656, 85533656, 161035704, 85533656, 85533656, 85533656, 161035704, 80023820, 73440824, 102198137, 102198137, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2230441, 2174525, 2895892, 4661079, 4661079, 4661079, 2387332, 4661079, 4661079, 4661079, 2387332, 4992479, 5461649, 3868259, 3868259, 2792289, 2290363]⟩,
⟨49350,104725775678,17483805354,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 146945235, 74761620, 78891312, 100292051, 100292051, 139848263, 166286111],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655876, 3655876, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2621991, 5356503, 5070822, 3948838, 3948838, 2777848, 2299893]⟩,
⟨29424,132458268247,30877013858,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 182499545, 202924353, 170456466, 194667163, 123821019, 123821019, 123821019, 170456466, 123821019, 123821019, 123821019, 202924353, 115844818, 101272553, 115173298, 115173298, 142548457, 169155501],[1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2084978, 1838276, 2230441, 1938011, 3161907, 3161907, 3161907, 2230441, 3161907, 3161907, 3161907, 1838276, 3385243, 3907387, 3404045, 3404045, 2718549, 2252107]⟩,
⟨50208,104725775678,17483798032,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 146945235, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 71668409, 100292051, 100292051, 138976853, 166286111],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3969925, 3969925, 2621991, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5602749, 3948838, 3948838, 2796985, 2299893]⟩,
⟨47855,104995383344,18049015727,0,0,0,0,[114773135, 114773135, 114773135, 114773135, 114773135, 114773135, 97603846, 97603846, 167365887, 167365887, 128543892, 81762283, 81762283, 81762283, 153935278, 81762283, 81762283, 81762283, 146945235, 76495387, 70884728, 100920060, 100920060, 138882306, 166647360],[3417960, 3417960, 3417960, 3417960, 3417960, 3417960, 4062482, 4062482, 2281911, 2281911, 3029665, 4885391, 4885391, 4885391, 2505581, 4885391, 4885391, 4885391, 2621991, 5236566, 5665137, 3922289, 3922289, 2799061, 2293877]⟩,
⟨47901,108091437183,16869586208,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 146945235, 159450357, 122464438, 77895352, 77895352, 77895352, 146654945, 77895352, 77895352, 77895352, 146654945, 72877553, 69560231, 99609600, 99609600, 138722511, 165603660],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4225455, 4225455, 2621991, 2413734, 3199891, 5139720, 5139720, 5139720, 2628366, 5139720, 5139720, 5139720, 2628366, 5506491, 5773916, 3977689, 3977689, 2802571, 2311258]⟩]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 103531615897269646 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 103531615897269646 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 103531615897269646 ≤ 105810067990979976 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12664316039,0,228520089],
![0,0,0,0],
![1456833127870,135613770131,6887506234,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798474990],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9919971085,0,222940485],
![0,0,0,0],
![0,390232076604,70170248776,1632467258],
![6153599533178,0,0,0],
![39101504130282,0,0,0],
![0,995121038471,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,107172860640,17038450616,531820208]
  | some i => match i.val with
    | 1 => ![448875074496,131135300441,17038450596,401976795]
    | 3 => ![414177914414,121118789867,19304941420,437366530]
    | 4 => ![414177914414,131135300441,17038450596,437366530]
    | 5 => ![1379631215954,104726594085,17484815422,524484564]
    | 7 => ![1510346136990,105721166681,18242680350,476911397]
    | 9 => ![1353569999030,104491071247,20647662468,535429955]
    | 10 => ![1509145258740,105702129349,18228175822,477317571]
    | 12 => ![1289118836008,105107321653,20338341396,562498636]
    | 13 => ![1519429815210,105865194875,19200292822,473839315]
    | 15 => ![1740316222768,104726594085,17484815422,498131978]
    | 16 => ![2652210038640,132459048250,30922764922,332336399]
    | 17 => ![1447600869994,104726594085,17484815422,498131978]
    | 18 => ![1416037835360,105021668239,18044981882,509194184]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372177,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 160576807, 160576807, 123329598, 72253512, 72253512, 72253512, 147691001, 72253512, 72253512, 72253512, 147691001, 72253512, 59095763, 104551248, 104551248, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2394974, 2394974, 3175667, 5556170, 5556170, 5556170, 2609571, 5556170, 5556170, 5556170, 2609571, 5556170, 6834333, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,121118009864,19303863001,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 170456466, 170456466, 135012541, 71206714, 71206714, 71206714, 161681685, 71206714, 71206714, 71206714, 161681685, 71206714, 58239593, 104551248, 107069571, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2230441, 2230441, 2884045, 5639504, 5639504, 5639504, 2376574, 5639504, 5639504, 5639504, 2376574, 5639504, 6934861, 3773391, 3685825, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372177,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 160576807, 160576807, 123329598, 71206714, 71206714, 71206714, 147691001, 71206714, 71206714, 71206714, 147691001, 71206714, 58239593, 104551248, 104551248, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2394974, 2394974, 3175667, 5639504, 5639504, 5639504, 2609571, 5639504, 5639504, 5639504, 2609571, 5639504, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,104725814082,17483793468,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 105047209, 105047209, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5736267, 3756145, 3756145, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654218,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 168658886, 168658886, 129536968, 82393944, 82393944, 82393944, 155124518, 82393944, 82393944, 82393944, 155124518, 77086359, 73216677, 105889281, 105889281, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2260377, 2260377, 3004294, 4847822, 4847822, 4847822, 2485776, 4847822, 4847822, 4847822, 2485776, 5195684, 5479493, 3726865, 3726865, 2696397, 2221500]⟩,
⟨51492,104490291244,20646643484,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 184799706, 184799706, 141933783, 84788604, 84788604, 84788604, 169970086, 84788604, 84788604, 84788604, 169970086, 84463605, 69348149, 104551248, 104551248, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2057195, 2057195, 2732048, 4705393, 4705393, 4705393, 2238541, 4705393, 4705393, 4705393, 2238541, 4724723, 5793167, 3773391, 3773391, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152404,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 168561538, 168561538, 129462201, 82346388, 82346388, 82346388, 155034981, 82346388, 82346388, 82346388, 155034981, 77041866, 73187045, 105873165, 105873165, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2261999, 2261999, 3005936, 4850650, 4850650, 4850650, 2487267, 4850650, 4850650, 4850650, 2487267, 5198762, 5481852, 3727426, 3727426, 2696476, 2221530]⟩,
⟨51440,105106541650,20337315064,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 182723725, 182723725, 140339345, 82844142, 82844142, 82844142, 168060697, 82844142, 82844142, 82844142, 146945235, 82844142, 67757783, 105850063, 105850063, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2082270, 2082270, 2767063, 4821045, 4821045, 4821045, 2270340, 4821045, 4821045, 4821045, 2621991, 4821045, 5937528, 3728229, 3728229, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230834,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 175085813, 170456466, 134473113, 85533656, 85533656, 85533656, 161035704, 85533656, 85533656, 85533656, 161035704, 80023820, 73440824, 106953295, 106953295, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2174525, 2230441, 2895892, 4661079, 4661079, 4661079, 2387332, 4661079, 4661079, 4661079, 2387332, 4992479, 5461649, 3689868, 3689868, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805398,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 78891312, 105047209, 105047209, 144241769, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655876, 3655876, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5070822, 3756145, 3756145, 2681362, 2230441]⟩,
⟨29424,132458268247,30921840692,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 182835375, 202924353, 250671240, 194898228, 123967992, 123967992, 123967992, 202924353, 123967992, 123967992, 123967992, 202924353, 115982324, 101392762, 119978264, 119978264, 146956466, 173522267],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2080922, 1838276, 1445062, 1935220, 3157792, 3157792, 3157792, 1838276, 3157792, 3157792, 3157792, 1838276, 3381392, 3902306, 3269505, 3269505, 2621804, 2193411]⟩,
⟨50208,104725814082,17483798076,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 71668409, 105047209, 105047209, 143370359, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3969925, 3969925, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5602749, 3756145, 3756145, 2700499, 2230441]⟩,
⟨47855,105020888236,18043974077,0,0,0,0,[114789058, 114789058, 114789058, 114789058, 114789058, 114789058, 97617387, 97617387, 167332050, 167332050, 128517904, 81745753, 81745753, 81745753, 153904156, 81745753, 81745753, 81745753, 153904156, 76479922, 70889575, 105669616, 105669616, 143276396, 171004605],[3417406, 3417406, 3417406, 3417406, 3417406, 3417406, 4061909, 4061909, 2282474, 2282474, 3030393, 4886375, 4886375, 4886375, 2506099, 4886375, 4886375, 4886375, 2506099, 5237635, 5664751, 3734503, 3734503, 2702563, 2223820]⟩,
⟨47901,107172080637,17037427247,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 160576807, 160576807, 123329598, 78445650, 78445650, 78445650, 147691001, 78445650, 78445650, 78445650, 147691001, 73392403, 69560231, 104551248, 104551248, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4225455, 4225455, 2394974, 2394974, 3175667, 5101652, 5101652, 5101652, 2609571, 5101652, 5101652, 5101652, 2609571, 5465504, 5773916, 3773391, 3773391, 2706085, 2238701]⟩]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 105251541467316876 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 105251541467316876 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 105251541467316876 ≤ 107529993561027206 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4451071501,0,277215612],
![0,0,0,0],
![1594254269364,183844925859,5388426812,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2728654815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,321957140121,68889597232,0],
![4695440404596,0,0,0],
![39362061586350,0,0,0],
![0,1068605182141,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![822170207250,94246325522,15370684999,574053879]
  | some i => match i.val with
    | 1 => ![448875071184,138505809877,15370684960,401976795]
    | 3 => ![414177923490,127941814850,17761058102,437366620]
    | 4 => ![414177923490,138505809877,15370684960,437366620]
    | 5 => ![762962038830,97087431165,15370684999,620578836]
    | 7 => ![833158159260,99678901013,15574926584,565419279]
    | 9 => ![749697961194,94991000621,15370684999,632440875]
    | 10 => ![822464886480,89991080498,17704439972,573821593]
    | 12 => ![725478177840,95105219601,16074418538,655180361]
    | 13 => ![850029383080,118690372994,16489659000,554514620]
    | 15 => ![944273156340,91141615799,17551990724,496250852]
    | 16 => ![1611916538080,108314796541,24113870314,353722369]
    | 17 => ![859929626400,89991080498,15984228926,548115879]
    | 18 => ![833158159260,90418752276,15922554174,565418887]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138505029874,15369606541,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 139322843, 139322843, 107005681, 63859711, 63859711, 63859711, 128142606, 63859711, 63859711, 63859711, 128142606, 63678154, 52230518, 99609600, 99609600, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 2789387, 2789387, 3688046, 6311592, 6311592, 6311592, 3040901, 6311592, 6311592, 6311592, 3040901, 6330232, 7757443, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,127941034847,17759979683,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 155365615, 155365615, 119327192, 62812913, 62812913, 62812913, 142897996, 62812913, 62812913, 62812913, 142897996, 62812913, 51374348, 99609600, 102265570, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 2481760, 2481760, 3287735, 6419064, 6419064, 6419064, 2710873, 6419064, 6419064, 6419064, 2710873, 6419064, 7892350, 3977689, 3865408, 2832564, 2311258]⟩,
⟨67524,138505029874,15369606541,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 139322843, 139322843, 107005681, 62812913, 62812913, 62812913, 128142606, 62812913, 62812913, 62812913, 128142606, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 2789387, 2789387, 3688046, 6419064, 6419064, 6419064, 3040901, 6419064, 6419064, 6419064, 3040901, 6419064, 7892350, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,97086651162,15369663045,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 58165529, 99609600, 99609600, 138176053, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 2789387, 2789387, 3688046, 5909863, 5909863, 5909863, 3040901, 5909863, 5909863, 5909863, 3040901, 6330232, 6944390, 3977689, 3977689, 2814571, 2311258]⟩,
⟨53724,99678121010,15573900452,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 140693592, 140693592, 108058473, 68732196, 68732196, 68732196, 129403357, 68732196, 68732196, 68732196, 129403357, 64304662, 59897653, 99836535, 99836535, 138385026, 165830595],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 4491629, 4491629, 2759284, 2759284, 3651439, 5849078, 5849078, 5849078, 3007228, 5849078, 5849078, 5849078, 3007228, 6265910, 6741879, 3968095, 3968095, 2809982, 2307479]⟩,
⟨51492,94990220618,15369666015,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 57838232, 99609600, 99609600, 138136566, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 2789387, 2789387, 3688046, 5909863, 5909863, 5909863, 3040901, 5909863, 5909863, 5909863, 3040901, 6330232, 6986498, 3977689, 3977689, 2815438, 2311258]⟩,
⟨54930,89990300495,17703416554,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 154985628, 154985628, 119035346, 72911335, 72911335, 72911335, 142548501, 72911335, 72911335, 72911335, 142548501, 70836912, 59633793, 100291315, 100291315, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 2488089, 2488089, 3295907, 5503801, 5503801, 5503801, 2718548, 5503801, 5503801, 5503801, 2718548, 5668943, 6772301, 3948869, 3948869, 2810681, 2299905]⟩,
⟨51440,95104439598,16073392206,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 144045887, 144045887, 110633174, 69985287, 69985287, 69985287, 132486640, 69985287, 69985287, 69985287, 132486640, 65836846, 57240594, 100391526, 100391526, 138064464, 166087846],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 2685664, 2685664, 3561913, 5736740, 5736740, 5736740, 2939516, 5736740, 5736740, 5736740, 2939516, 6111895, 7063387, 3944633, 3944633, 2817022, 2303195]⟩,
⟨59598,118689592991,16488597012,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 146832735, 146832735, 112773588, 71731319, 71731319, 71731319, 135049853, 71731319, 71731319, 71731319, 135049853, 67110590, 60313959, 100852904, 100852904, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 2624462, 2624462, 3487487, 5597741, 5597741, 5597741, 2883226, 5597741, 5597741, 5597741, 2883226, 5996275, 6693881, 3925128, 3925128, 2808879, 2298970]⟩,
⟨49350,91140835796,17550980700,0,0,0,0,[117798540, 117798540, 117798540, 117798540, 117798540, 117798540, 94698049, 94698049, 153962479, 153962479, 118249525, 75214374, 75214374, 75214374, 141607456, 75214374, 75214374, 75214374, 141607456, 70369276, 62639474, 102033273, 102033273, 138715814, 166533457],[3330538, 3330538, 3330538, 3330538, 3330538, 3330538, 4185324, 4185324, 2505128, 2505128, 3317910, 5325182, 5325182, 5325182, 2739214, 5325182, 5325182, 5325182, 2739214, 5706171, 6436871, 3875228, 3875228, 2802718, 2295774]⟩,
⟨29424,108314016538,24112946084,0,0,0,0,[161838001, 161838001, 161838001, 161838001, 161838001, 161838001, 148850992, 148850992, 198001939, 170456466, 152073647, 96728733, 96728733, 96728733, 182112886, 96728733, 96728733, 96728733, 146945235, 90497741, 79113917, 109324250, 109324250, 140703380, 167893220],[2373971, 2373971, 2373971, 2373971, 2373971, 2373971, 2590253, 2590253, 1897732, 2230441, 2536584, 4099477, 4099477, 4099477, 2089648, 4099477, 4099477, 4099477, 2621991, 4397483, 5055423, 3607426, 3607426, 2759069, 2273129]⟩,
⟨50208,89990300495,15983211580,0,0,0,0,[107276649, 107276649, 107276649, 107276649, 107276649, 107276649, 80404006, 80404006, 143440587, 143440587, 110168279, 70074171, 70074171, 70074171, 131929914, 70074171, 70074171, 70074171, 131929914, 65560191, 60558255, 100291315, 100291315, 138464724, 166285375],[3678624, 3678624, 3678624, 3678624, 3678624, 3678624, 4966179, 4966179, 2698957, 2698957, 3578078, 5729664, 5729664, 5729664, 2951743, 5729664, 5729664, 5729664, 2951743, 6137008, 6665715, 3948869, 3948869, 2808232, 2299905]⟩,
⟨47855,90417972273,15921546369,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 143026663, 143026663, 109850368, 69871959, 69871959, 69871959, 131549206, 69871959, 69871959, 69871959, 131549206, 65371004, 59897653, 100222788, 100222788, 138385026, 166216848],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 4491629, 4491629, 2708047, 2708047, 3589132, 5745762, 5745762, 5745762, 2960103, 5745762, 5745762, 5745762, 2960103, 6156431, 6741879, 3951766, 3951766, 2809982, 2301047]⟩,
⟨47901,94245545519,15369661630,0,0,0,0,[102566132, 102566132, 102566132, 102566132, 102566132, 102566132, 87464905, 87464905, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 59626520, 99609600, 99609600, 138352315, 165603660],[3852702, 3852702, 3852702, 3852702, 3852702, 3852702, 4550672, 4550672, 2789387, 2789387, 3688046, 5909863, 5909863, 5909863, 3040901, 5909863, 5909863, 5909863, 3040901, 6330232, 6773139, 3977689, 3977689, 2810700, 2311258]⟩]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 96651442364098832 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 96651442364098832 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 96651442364098832 ≤ 98929894457809162 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,24329848183,0,293762400],
![0,0,0,0],
![1558054702636,132730552676,8260819852,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,687674251],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9919971084,0,224655683],
![0,0,0,0],
![0,390232076605,70170248776,1630752060],
![6153599533178,0,0,0],
![39101504130282,0,0,0],
![0,995121038470,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910448068,98390545952,15665136998,575663438]
  | some i => match i.val with
    | 1 => ![448875069868,137204511141,15665136978,401976795]
    | 3 => ![414177914414,126737177116,18033638104,437366651]
    | 4 => ![414177914414,137204511141,15665136978,437366651]
    | 5 => ![1065610857602,95944279397,16111501804,566026211]
    | 7 => ![1158599394702,96822735319,16822394778,518971812]
    | 9 => ![1046187356944,95708756558,17789606626,577948744]
    | 10 => ![1158196352344,96815504895,16816542904,519175212]
    | 12 => ![1003426657944,96915778659,17355714451,604195839]
    | 13 => ![1179585772514,115674324409,17127108122,508376112]
    | 15 => ![1378921089766,95944279397,16111501804,543690406]
    | 16 => ![2100871574044,118008933398,26435253540,319808181]
    | 17 => ![1128507186574,95944279397,16111501804,543690406]
    | 18 => ![1095376718944,96204273410,16605012304,550890642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137203731138,15664058559,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 160576821, 160576821, 123329598, 72253512, 72253512, 72253512, 147691001, 72253512, 72253512, 72253512, 147691001, 72253512, 59095763, 104551248, 104551248, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2394974, 2394974, 3175667, 5556170, 5556170, 5556170, 2609571, 5556170, 5556170, 5556170, 2609571, 5556170, 6834333, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,126736397113,18032559685,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 176472802, 176472802, 135538367, 71206714, 71206714, 71206714, 162311378, 71206714, 71206714, 71206714, 162311378, 71206714, 58239593, 104551248, 107182916, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2157772, 2157772, 2872497, 5639504, 5639504, 5639504, 2366087, 5639504, 5639504, 5639504, 2366087, 5639504, 6934861, 3773391, 3681884, 2736079, 2238701]⟩,
⟨67524,137203731138,15664058559,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 160576821, 160576821, 123329598, 71206714, 71206714, 71206714, 147691001, 71206714, 71206714, 71206714, 147691001, 71206714, 58239593, 104551248, 104551248, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2394974, 2394974, 3175667, 5639504, 5639504, 5639504, 2609571, 5639504, 5639504, 5639504, 2609571, 5639504, 6934861, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,95943499394,16110479850,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 67496069, 105047209, 105047209, 142866985, 170456466],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5961284, 3756145, 3756145, 2711554, 2230441]⟩,
⟨53724,96821955316,16821368646,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 168343652, 168343652, 129294845, 82239938, 82239938, 82239938, 154834567, 82239938, 82239938, 82239938, 154834567, 76942273, 69790609, 105837090, 105837090, 143143811, 170913899],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2265627, 2265627, 3009611, 4856982, 4856982, 4856982, 2490604, 4856982, 4856982, 4856982, 2490604, 5205651, 5753004, 3728680, 3728680, 2705474, 2224916]⟩,
⟨51492,95707976555,17788587642,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 174835007, 174835007, 134280473, 81938155, 81938155, 81938155, 160805011, 81938155, 81938155, 81938155, 160805011, 79909181, 67016781, 104551248, 104551248, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2177555, 2177555, 2900122, 4874931, 4874931, 4874931, 2391174, 4874931, 4874931, 4874931, 2391174, 5000409, 6004790, 3773391, 3773391, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519486,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 168304376, 168304376, 129264679, 82220751, 82220751, 82220751, 154798443, 82220751, 82220751, 82220751, 154798443, 76924322, 69780664, 105830588, 105830588, 143142611, 170913078],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2266281, 2266281, 3010274, 4858123, 4858123, 4858123, 2491206, 4858123, 4858123, 4858123, 2491206, 5206893, 5753907, 3728906, 3728906, 2705501, 2224926]⟩,
⟨51440,96914998656,17354688119,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 171922979, 171922979, 132043915, 80648082, 80648082, 80648082, 158126664, 80648082, 80648082, 80648082, 158126664, 78578223, 65961638, 106429667, 106429667, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2212728, 2212728, 2949239, 4951662, 4951662, 4951662, 2435778, 4951662, 4951662, 4951662, 2435778, 5092481, 6100568, 3708075, 3708075, 2715619, 2228733]⟩,
⟨59598,115673544406,17126046134,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 170388708, 170388708, 130865532, 83238998, 83238998, 83238998, 156715514, 83238998, 83238998, 83238998, 156715514, 77876977, 70308459, 106175660, 106175660, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2231569, 2231569, 2975118, 4797560, 4797560, 4797560, 2459279, 4797560, 4797560, 4797560, 2459279, 5140991, 5711013, 3716907, 3716907, 2704102, 2224400]⟩,
⟨49350,95943499394,16110491780,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 75227161, 105047209, 105047209, 143799706, 170456466],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5324298, 3756145, 3756145, 2691070, 2230441]⟩,
⟨29424,118008153395,26434329310,0,0,0,0,[177417739, 177417739, 177417739, 177417739, 177417739, 177417739, 152526656, 152526656, 202924353, 202924353, 178845663, 113757508, 113757508, 113757508, 214173202, 113757508, 113757508, 113757508, 202924353, 106429570, 93041661, 116518044, 116518044, 145948944, 172832987],[2146359, 2146359, 2146359, 2146359, 2146359, 2146359, 2529040, 2529040, 1838276, 1838276, 2129112, 3453275, 3453275, 3453275, 1745637, 3453275, 3453275, 3453275, 1838276, 3708079, 4268989, 3366392, 3366392, 2643871, 2201736]⟩,
⟨50208,95943499394,16110484458,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69048067, 105047209, 105047209, 143054227, 170456466],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5820406, 3756145, 3756145, 2707442, 2230441]⟩,
⟨47855,96203493407,16604004499,0,0,0,0,[106741033, 106741033, 106741033, 106741033, 106741033, 106741033, 83210854, 83210854, 166884708, 166884708, 128174315, 81527208, 81527208, 81527208, 153492699, 81527208, 81527208, 81527208, 153492699, 76275455, 68230551, 105595554, 105595554, 142955597, 170785136],[3697248, 3697248, 3697248, 3697248, 3697248, 3697248, 4799234, 4799234, 2289924, 2289924, 3040013, 4899373, 4899373, 4899373, 2512951, 4899373, 4899373, 4899373, 2512951, 5251780, 5894614, 3737079, 3737079, 2709608, 2226471]⟩,
⟨47901,98389765949,15664113629,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 160576821, 160576821, 123329598, 78445650, 78445650, 78445650, 147691001, 78445650, 78445650, 78445650, 147691001, 73392403, 67108653, 104551248, 104551248, 142820245, 169960505],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4988830, 4988830, 2394974, 2394974, 3175667, 5101652, 5101652, 5101652, 2609571, 5101652, 5101652, 5101652, 2609571, 5465504, 5996451, 3773391, 3773391, 2712580, 2238701]⟩]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 102200228732444219 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 102200228732444219 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 102200228732444219 ≤ 104478680826154549 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

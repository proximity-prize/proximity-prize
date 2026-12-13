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

section Prof_p_24_16_0_0_0
def p_24_16_0_0_0 : Profile := ⟨HS44, ML98, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_24_16_0_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 0) i k = p_24_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = (71398688812976 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
theorem p_24_16_0_0_0_valid : p_24_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_16_0_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0

section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS45, ML101, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = (71398688812976 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
theorem p_24_16_16_0_0_valid : p_24_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_16_16_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0

section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS46, ML104, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (68759209776872 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0

section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS47, ML107, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = (68759209776872 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
theorem p_24_24_8_0_0_valid : p_24_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_24_8_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0

section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS48, ML110, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = (68812313915344 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
theorem p_24_8_8_0_0_valid : p_24_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_8_8_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0

section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS49, ML113, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = (70945028527556 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
theorem p_25_16_0_0_0_valid : p_25_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_16_0_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0

section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS50, ML114, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = (70552368890684 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
theorem p_25_17_16_0_0_valid : p_25_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_17_16_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0

section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS51, ML115, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = (70396022690624 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
theorem p_25_17_1_0_0_valid : p_25_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_17_1_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0

section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS52, ML116, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = (70605473029156 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
theorem p_25_1_0_0_0_valid : p_25_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_1_0_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0

section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS53, ML119, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = (69953680750054 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
theorem p_25_24_16_0_0_valid : p_25_24_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_24_16_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0

section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS54, ML120, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = (68305549491452 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
theorem p_25_24_24_0_0_valid : p_25_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_24_24_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0

section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS55, ML121, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = (68305549491452 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
theorem p_25_24_8_0_0_valid : p_25_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_24_8_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0

section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS56, ML122, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = (69561021113182 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
theorem p_25_25_0_0_0_valid : p_25_25_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_25_0_0_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0

section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS57, ML123, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = (67912889854580 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
theorem p_25_25_24_0_0_valid : p_25_25_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0

section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS58, ML124, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = (67912889854580 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
theorem p_25_25_8_0_0_valid : p_25_25_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_25_8_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0

section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS59, ML125, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = (70006784888526 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
theorem p_25_8_0_0_0_valid : p_25_8_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_8_0_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0

section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS60, ML126, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = (68358653629924 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
theorem p_25_8_8_0_0_valid : p_25_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_8_8_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0

section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS61, ML127, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = (69614125251654 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
theorem p_25_9_0_0_0_valid : p_25_9_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_9_0_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0

section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS62, ML128, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (67965993993052 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_9_8_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0

section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS63, ML129, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = (67809647792992 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
theorem p_25_9_9_0_0_valid : p_25_9_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_9_9_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0

section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS64, ML130, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = (66518072480470 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
theorem p_26_0_0_0_0_valid : p_26_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_0_0_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0

section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS65, ML133, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (63825489305894 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_24_24_0_0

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

section Prof_p_26_2_0_0_0
def p_26_2_0_0_0 : Profile := ⟨HS66, ML136, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_26_2_0_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 0) i k = p_26_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = (62464546271920 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
theorem p_26_2_0_0_0_valid : p_26_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_2_0_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0

section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS67, ML139, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = (66064412195050 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
theorem p_27_0_0_0_0_valid : p_27_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_0_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0

section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS68, ML140, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = (55730807764998 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
theorem p_27_10_10_0_0_valid : p_27_10_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_10_10_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0

section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS69, ML143, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = (59371406950396 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
theorem p_27_10_8_0_0_valid : p_27_10_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_10_8_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0

section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS70, ML146, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = (58978747313524 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
theorem p_27_11_8_0_0_valid : p_27_11_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_11_8_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_8_0_0

section Prof_p_27_11_9_0_0
def p_27_11_9_0_0 : Profile := ⟨HS71, ML147, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = (58822401113464 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
theorem p_27_11_9_0_0_valid : p_27_11_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_11_9_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0

section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS72, ML148, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = (66011308056578 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
theorem p_27_16_0_0_0_valid : p_27_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_16_0_0_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_0_0_0

section Prof_p_27_16_16_0_0
def p_27_16_16_0_0 : Profile := ⟨HS73, ML151, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = (66011308056578 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
theorem p_27_16_16_0_0_valid : p_27_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_16_16_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_16_0_0

section Prof_p_27_17_0_0_0
def p_27_17_0_0_0 : Profile := ⟨HS74, ML154, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = (65618648419706 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
theorem p_27_17_0_0_0_valid : p_27_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_0_0_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_0_0_0

section Prof_p_27_17_16_0_0
def p_27_17_16_0_0 : Profile := ⟨HS75, ML155, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = (65618648419706 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
theorem p_27_17_16_0_0_valid : p_27_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_16_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_16_0_0

section Prof_p_27_17_17_0_0
def p_27_17_17_0_0 : Profile := ⟨HS76, ML156, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = (65462302219646 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
theorem p_27_17_17_0_0_valid : p_27_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_17_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_17_0_0

section Prof_p_27_17_1_0_0
def p_27_17_1_0_0 : Profile := ⟨HS77, ML157, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = (65462302219646 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
theorem p_27_17_1_0_0_valid : p_27_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_1_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_1_0_0

section Prof_p_27_1_0_0_0
def p_27_1_0_0_0 : Profile := ⟨HS78, ML158, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = (65671752558178 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
theorem p_27_1_0_0_0_valid : p_27_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_1_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0

section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS79, ML159, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = (65515406358118 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
theorem p_27_1_1_0_0_valid : p_27_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_1_1_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0

section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS80, ML160, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = (65019960279076 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
theorem p_27_24_0_0_0_valid : p_27_24_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0

section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS81, ML163, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = (65019960279076 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
theorem p_27_24_16_0_0_valid : p_27_24_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_16_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0

section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS82, ML164, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = (63371829020474 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
theorem p_27_24_24_0_0_valid : p_27_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_24_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0

section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS83, ML165, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = (63371829020474 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
theorem p_27_24_8_0_0_valid : p_27_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_8_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0

section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS84, ML166, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = (64627300642204 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
theorem p_27_25_0_0_0_valid : p_27_25_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0

section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS85, ML167, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = (64470954442144 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
theorem p_27_25_17_0_0_valid : p_27_25_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_17_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0

section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS86, ML168, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = (64470954442144 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
theorem p_27_25_1_0_0_valid : p_27_25_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_1_0_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0

section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS87, ML169, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = (62979169383602 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
theorem p_27_25_24_0_0_valid : p_27_25_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_24_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_24_0_0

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

namespace p_24_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2],
![795030228533,82159960901,10667593110,576740978],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,390193323862,71752575843,1595348605],
![4479647004649,0,0,0],
![0,0,0,159057570],
![42327724823549,690106530175,51234757302,0],
![16794677047302,204025127056,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887502957,131122435275,21353710077,397399080]
  | some i => match i.val with
    | 1 => ![440573468958,119769339691,19162783360,406453821]
    | 3 => ![440573468958,119769339691,19162783360,406453821]
    | 4 => ![440573468958,119769339691,19162783360,406453821]
    | 5 => ![1844331450796,110319886143,19132769196,446730919]
    | 7 => ![1867170801245,110319886143,19132769196,446730919]
    | 9 => ![1690133052460,110319886143,20576976917,480267436]
    | 10 => ![2018200526141,110319886143,19132769196,446730919]
    | 12 => ![1923779090974,111670830256,22339659187,418035872]
    | 13 => ![2434545142414,110319886143,19132769196,446730919]
    | 15 => ![1948989068777,110319886143,19132769196,446730919]
    | 16 => ![2201666559693,114775887576,22784202594,370803611]
    | 17 => ![2102605655092,110319886143,19132769196,446730919]
    | 18 => ![2439240368737,117706925910,26835854575,338309370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 2460763, 3681522, 2136356, 2136356, 2136356, 2136356, 3681522, 3681522, 3681522, 3681522, 5178727, 3178161, 3275780, 2464817, 2242129]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 2442216, 3681522, 2121047, 2121047, 2229916, 2121047, 3681522, 3681522, 3681522, 3681522, 5154134, 3178161, 3275780, 2463669, 2242129]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 149070833, 107168383, 169645455, 169645455, 169645455, 169645455, 107168382, 107168383, 107168383, 107168383, 74913038, 123213798, 121429674, 155882489, 170992760],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 2585983, 3681522, 2243419, 2243419, 2243419, 2243419, 3681522, 3681522, 3681522, 3681522, 5344770, 3178161, 3228105, 2472570, 2223440]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 187854911, 187854911, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2319569, 3681522, 2229916, 2019818, 2019818, 2229916, 3681522, 3681522, 3681522, 3681522, 4991503, 3178161, 3275780, 2456075, 2242129]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 160466576, 118702385, 182614028, 182614028, 182614028, 182614028, 118702385, 118702385, 118702385, 118702385, 78550830, 124557068, 123507810, 156588071, 171576735],[3051338, 3051338, 3051338, 3051338, 3051338, 2807110, 2807110, 2353673, 2807110, 2807110, 2396246, 3304452, 2083105, 2083105, 2083105, 2083105, 3304452, 3304452, 3304452, 3304452, 5093177, 3140558, 3169931, 2460823, 2216388]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 185378446, 107168382, 201302772, 201302772, 170456466, 201302772, 107168382, 107168382, 107168382, 107168382, 86503293, 123213798, 119726616, 158130521, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2049723, 3681522, 1857425, 1857425, 2229916, 1857425, 3681522, 3681522, 3681522, 3681522, 4602324, 3178161, 3275780, 2435141, 2242129]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 161696154, 107168382, 184013311, 170456466, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 2375774, 3681522, 2066208, 2229916, 2066208, 2066208, 3681522, 3681522, 3681522, 3681522, 5066031, 3178161, 3275780, 2459555, 2242129]⟩,
⟨48940,114747567969,10334218632,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 174020119, 120301069, 198038219, 198038219, 198038219, 198038219, 120301069, 120301069, 120301069, 120301069, 82877444, 127644486, 124031907, 157427256, 172271287],[2637809, 2637809, 2637809, 2637809, 2637809, 2505414, 2505414, 2299660, 2505414, 2505414, 2186882, 3259699, 1896847, 1896847, 1896847, 1896847, 3259699, 3259699, 3259699, 3259699, 4817930, 3054130, 3155259, 2446850, 2208001]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168383, 192539842, 170456466, 192539842, 192539842, 107168383, 107168383, 107168383, 107168383, 81335104, 123213798, 119726616, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2251026, 3681522, 1963244, 2229916, 1963244, 1963244, 3681522, 3681522, 3681522, 3681522, 4909643, 3178161, 3275780, 2451831, 2242129]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 185607443, 134871871, 170456466, 170456466, 211224815, 211224815, 134871871, 134871871, 134871871, 134871871, 86576394, 130131824, 128808655, 158144700, 172865079],[2371177, 2371177, 2371177, 2371177, 2371177, 2285859, 2285859, 1923457, 2285859, 2285859, 2046957, 2886455, 2229916, 2229916, 1769502, 1769502, 2886455, 2886455, 2886455, 2886455, 4597977, 2990527, 3021540, 2434905, 2200830]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 165349206, 115047780, 170456466, 188170555, 188170555, 188170555, 115047780, 115047780, 115047780, 115047780, 80109482, 125872139, 122309720, 156890385, 171826946],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 2314951, 3407608, 2229916, 2016006, 2016006, 2016006, 3407608, 3407608, 3407608, 3407608, 4985379, 3103744, 3203470, 2455789, 2213367]⟩]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 120120930153905925 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 120120930153905925 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 120120930153905925 ≤ 122650606238236914 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![795030228533,8999978102,6270574929,576740978],
![0,73159982800,4397018181,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,236572812150,0,1595348605],
![4479647004648,153620511713,71752575843,0],
![0,0,0,159057570],
![40239749151029,705941984129,23581365718,0],
![16137207159945,188189673102,21476139075,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887514003,131122435275,21353710077,397399080]
  | some i => match i.val with
    | 1 => ![440573480004,119769339691,19162783360,406453821]
    | 3 => ![440573480004,119769339691,19162783360,406453821]
    | 4 => ![440573480004,119769339691,19162783360,406453821]
    | 5 => ![1844331466778,110319886143,19132769220,446730920]
    | 7 => ![1867170817226,110319886143,19132769220,446730920]
    | 9 => ![1690133068442,110319886143,20576960779,480267436]
    | 10 => ![2018200542123,110319886143,19132769220,446730920]
    | 12 => ![1923779106956,111670830256,22339643049,418035872]
    | 13 => ![2434545158395,110319886143,19132769220,446730920]
    | 15 => ![1948989084759,110319886143,19132769220,446730920]
    | 16 => ![2201666570739,114775887576,22784202594,370803611]
    | 17 => ![2102605671074,110319886143,19132769220,446730920]
    | 18 => ![2439240384719,117706925910,26835838437,338309370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213799, 119726616, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 150042722, 162860960],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 2460763, 3681522, 2136356, 2136356, 2136356, 2136356, 3681522, 3681522, 3681522, 3681522, 5178727, 3178161, 3275780, 2569802, 2356380]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 157705592, 107168382, 179471976, 179471976, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 150111694, 162860960],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 2442216, 3681522, 2121047, 2121047, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5154134, 3178161, 3275780, 2568653, 2356380]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229483, 112229482, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 149070833, 107168383, 169645455, 169645455, 169645455, 169645455, 107168383, 107168383, 107168383, 107168383, 74913038, 123213799, 121429674, 149577062, 164130793],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 2585983, 3681522, 2243419, 2243419, 2243419, 2243419, 3681522, 3681522, 3681522, 3681522, 5344770, 3178161, 3228105, 2577555, 2335238]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 170456466, 187854911, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 150567785, 162860960],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2319569, 3681522, 2229916, 2229916, 2019818, 2019818, 3681522, 3681522, 3681522, 3681522, 4991503, 3178161, 3275780, 2561059, 2356380]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 160466576, 118702385, 170456466, 182614028, 182614028, 182614028, 118702385, 118702385, 118702385, 118702385, 78550830, 124557068, 123507810, 150282644, 164714768],[3051338, 3051338, 3051338, 3051338, 3051338, 2807110, 2807110, 2353673, 2807110, 2807110, 2396246, 3304452, 2229916, 2083105, 2083105, 2083105, 3304452, 3304452, 3304452, 3304452, 5093177, 3140558, 3169931, 2565807, 2325514]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 185378446, 107168382, 201302772, 170456466, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 86503293, 123213798, 119726616, 151825094, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2049723, 3681522, 1857425, 2229916, 1857425, 1857425, 3681522, 3681522, 3681522, 3681522, 4602324, 3178161, 3275780, 2540125, 2356380]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 161696154, 107168383, 170456466, 184013311, 170456466, 184013311, 107168383, 107168383, 107168383, 107168383, 78943341, 123213799, 119726616, 150358775, 162860960],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 2375774, 3681522, 2229916, 2066208, 2229916, 2066208, 3681522, 3681522, 3681522, 3681522, 5066031, 3178161, 3275780, 2564539, 2356380]⟩,
⟨48940,114747567969,10334218632,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 174020119, 120301069, 198038219, 170456466, 198038219, 198038219, 120301069, 120301069, 120301069, 120301069, 82877444, 127644486, 124031907, 151121829, 165409320],[2637809, 2637809, 2637809, 2637809, 2637809, 2505414, 2505414, 2299660, 2505414, 2505414, 2186882, 3259699, 1896847, 2229916, 1896847, 1896847, 3259699, 3259699, 3259699, 3259699, 4817930, 3054130, 3155259, 2551835, 2313950]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168383, 170456466, 192539842, 192539842, 192539842, 107168382, 107168383, 107168383, 107168383, 81335104, 123213798, 119726616, 150822678, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2251026, 3681522, 2229916, 1963244, 1963244, 1963244, 3681522, 3681522, 3681522, 3681522, 4909643, 3178161, 3275780, 2556815, 2356380]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 185607443, 134871871, 170456466, 211224815, 211224815, 211224815, 134871871, 134871871, 134871871, 134871871, 86576394, 130131824, 128808655, 151839273, 166003112],[2371177, 2371177, 2371177, 2371177, 2371177, 2285859, 2285859, 1923457, 2285859, 2285859, 2046957, 2886455, 2229916, 1769502, 1769502, 1769502, 2886455, 2886455, 2886455, 2886455, 4597977, 2990527, 3021540, 2539889, 2304064]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 165349206, 115047780, 188170555, 188170555, 188170555, 188170555, 115047780, 115047780, 115047780, 115047780, 80109482, 125872139, 122309720, 150584958, 164964979],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 2314951, 3407608, 2016006, 2016006, 2016006, 2016006, 3407608, 3407608, 3407608, 3407608, 4985379, 3103744, 3203470, 2560773, 2321348]⟩]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 118114219804166715 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 118114219804166715 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 118114219804166715 ≤ 120643895888497704 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4133973483,956927681,707323748],
![0,36997622390,6460829043,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2123047459873,314866937180,58637477778,2188740356],
![3491344688470,102395306421,0,0],
![0,0,0,0],
![41655117377370,719901429419,61422439242,0],
![16137207159945,188189673102,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887514003,131122435275,21353710077,397399080]
  | some i => match i.val with
    | 1 => ![440573480004,119769339691,19162783360,406453821]
    | 3 => ![440573480004,119769339691,19162783360,406453821]
    | 4 => ![440573480004,119769339691,19162783360,406453821]
    | 5 => ![1844331466778,110319886143,19132769221,446731023]
    | 7 => ![1867170817226,110319886143,19132769221,446731023]
    | 9 => ![1690133068442,110319886143,21381379425,480267436]
    | 10 => ![2018200542123,110319886143,19132769221,446731023]
    | 12 => ![1906634580051,112386808687,22547004248,422402014]
    | 13 => ![2434545158395,110319886143,19132769221,446731023]
    | 15 => ![1948989084759,110319886143,19132769221,446731023]
    | 16 => ![2308667444787,113010817508,21724627141,388592743]
    | 17 => ![2102605671074,110319886143,19132769221,446731023]
    | 18 => ![2439240384719,117706925910,24880867737,338309370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3329288, 4151242, 2903930, 2903930, 2903930, 2903930, 4151242, 4151242, 4151242, 4151242, 5681325, 3818318, 3941953, 2569802, 2356380]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481129, 71020181, 103358206, 100432974, 150111694, 162860960],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 3298104, 4151242, 2876097, 2876097, 2876097, 2876097, 4151242, 4151242, 4151242, 4151242, 5653023, 3818318, 3941953, 2568653, 2356380]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 103949432, 103084412, 149577062, 164130793],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 3572852, 4151242, 3113682, 3113682, 3113682, 3113682, 4151242, 4151242, 4151242, 4151242, 5890213, 3793424, 3829890, 2577555, 2335238]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481129, 95481129, 95481129, 73371664, 103358207, 100432974, 150567785, 162860960],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3091896, 4151242, 2692042, 2692042, 2692042, 2692042, 4151242, 4151242, 4151242, 4151242, 5465869, 3818318, 3941953, 2561059, 2356380]⟩,
⟨51784,112359062321,10815715378,0,0,0,0,[126605774, 126605774, 126605774, 126605774, 126605774, 137534083, 137534083, 164536657, 137534083, 137534083, 120853933, 102946770, 137534083, 137534083, 137534083, 137534083, 102946770, 102946770, 102946770, 102946770, 71634616, 107501101, 104458617, 150230869, 164671917],[3083207, 3083207, 3083207, 3083207, 3083207, 2828004, 2828004, 2328480, 2828004, 2828004, 3244222, 3835707, 2828004, 2828004, 2828004, 2828004, 3835707, 3835707, 3835707, 3835707, 5604120, 3669956, 3775723, 2566669, 2326228]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481129, 95481129, 95481129, 79854015, 103358207, 100432974, 151825094, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2628910, 4151242, 2290198, 2290198, 2290198, 2290198, 4151242, 4151242, 4151242, 4151242, 5003048, 3818318, 3941953, 2540125, 2356380]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920450, 139618808, 128920450, 128920451, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481129, 95481129, 95481129, 72294063, 103358207, 100432974, 150358775, 162860960],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 3186394, 4151242, 2776388, 2776388, 2776388, 2776388, 4151242, 4151242, 4151242, 4151242, 5551635, 3818318, 3941953, 2564539, 2356380]⟩,
⟨48940,112982921416,10701284556,0,0,0,0,[153301854, 153301854, 153301854, 153301854, 153301854, 146752312, 146752312, 158535344, 146752312, 146752312, 140462489, 104803306, 159848995, 159848995, 159848995, 159848995, 104803306, 104803306, 104803306, 104803306, 77894134, 106503310, 103489066, 151444958, 165676758],[2515538, 2515538, 2515538, 2515538, 2515538, 2625610, 2625610, 2428401, 2625610, 2625610, 2763708, 3763740, 2406529, 2406529, 2406529, 2406529, 3763740, 3763740, 3763740, 3763740, 5138595, 3704642, 3812787, 2546455, 2309497]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 130412146, 95481129, 148411512, 148411512, 148411512, 148411512, 95481128, 95481128, 95481128, 95481128, 74685826, 103358207, 100432974, 150822678, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2984372, 4151242, 2596961, 2596961, 2596961, 2596961, 4151242, 4151242, 4151242, 4151242, 5361275, 3818318, 3941953, 2556815, 2356380]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 181568069, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 110332780, 107210154, 151839273, 166003112],[2371177, 2371177, 2371177, 2371177, 2371177, 2285859, 2285859, 2095736, 2285859, 2285859, 2623882, 3375792, 2285859, 2285859, 2285859, 2285859, 3375792, 3375792, 3375792, 3375792, 4997992, 3571517, 3680070, 2539889, 2304064]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 106016547, 103016079, 150584958, 164964979],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 3084131, 3818220, 2685112, 2685112, 2685112, 2685112, 3818220, 3818220, 3818220, 3818220, 5458822, 3721564, 3832778, 2560773, 2321348]⟩]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 114047853406761495 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 114047853406761495 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 114047853406761495 ≤ 116577529491092484 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4133973483,956927681,707323748],
![0,36997622390,6460829043,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2123047459873,417255676329,0,453564023],
![3491344688470,0,61609504300,1609593301],
![0,0,0,0],
![43743093049890,908097669792,42171192496,0],
![16794677047302,0,22456472736,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887502958,131122435275,21353710077,397399080]
  | some i => match i.val with
    | 1 => ![440573468958,119769339691,19162783360,406454544]
    | 3 => ![440573468958,119769339691,19162783360,406454544]
    | 4 => ![440573468958,119769339691,19162783360,406454544]
    | 5 => ![1844331450797,110319886143,19132769195,446730739]
    | 7 => ![1867170801246,110319886143,19132769195,446730739]
    | 9 => ![1690133052461,110319886143,21381396141,480267436]
    | 10 => ![2018200526142,110319886143,19132769195,446730739]
    | 12 => ![1900070594030,112660929044,22487272864,424073541]
    | 13 => ![2434545142415,110319886143,19132769195,446730739]
    | 15 => ![1948989068778,110319886143,19132769195,446730739]
    | 16 => ![2242097487980,113968168190,22383833803,377468170]
    | 17 => ![2102605655093,110319886143,19132769195,446730739]
    | 18 => ![2439240368738,117706925910,24880867843,338309370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103936882, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3329288, 4151242, 2903930, 2903930, 2903930, 2903930, 4151242, 4151242, 4151242, 4151242, 5681325, 3793860, 3793860, 2464817, 2242129]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481128, 71020181, 103936882, 103936882, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 3298104, 4151242, 2876097, 2876097, 2876097, 2876097, 4151242, 4151242, 4151242, 4151242, 5653023, 3793860, 3793860, 2463669, 2242129]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 103936882, 106588320, 155882489, 170992760],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 3572852, 4151242, 3113682, 3113682, 3113682, 3113682, 4151242, 4151242, 4151242, 4151242, 5890213, 3793860, 3701687, 2472570, 2223440]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481128, 95481128, 95481128, 73371664, 103936882, 103936882, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3091896, 4151242, 2692042, 2692042, 2692042, 2692042, 4151242, 4151242, 4151242, 4151242, 5465869, 3793860, 3793860, 2456075, 2242129]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 137169747, 137169747, 164100789, 137169747, 137169747, 120533783, 103936882, 137169747, 137169747, 137169747, 137169747, 103936882, 103936882, 103936882, 103936882, 71532417, 108410833, 107892107, 156516474, 171517478],[3095409, 3095409, 3095409, 3095409, 3095409, 2836003, 2836003, 2335737, 2836003, 2836003, 3253185, 3793860, 2836003, 2836003, 2836003, 2836003, 3793860, 3793860, 3793860, 3793860, 5612254, 3638331, 3656363, 2462015, 2217104]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481128, 95481128, 95481128, 79854015, 103936882, 103936882, 158130521, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2628910, 4151242, 2290198, 2290198, 2290198, 2290198, 4151242, 4151242, 4151242, 4151242, 5003048, 3793860, 3793860, 2435141, 2242129]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481128, 95481128, 95481128, 72294063, 103936882, 103936882, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 3186394, 4151242, 2776388, 2776388, 2776388, 2776388, 4151242, 4151242, 4151242, 4151242, 5551635, 3793860, 3793860, 2459555, 2242129]⟩,
⟨48940,113940042389,10502192849,0,0,0,0,[148881443, 148881443, 148881443, 148881443, 148881443, 151205339, 151205339, 163345914, 151205339, 151205339, 137215649, 107173983, 156154030, 156154030, 156154030, 156154030, 107173983, 107173983, 107173983, 107173983, 76857666, 110909089, 107770152, 157549353, 172372340],[2589137, 2589137, 2589137, 2589137, 2589137, 2550444, 2550444, 2348306, 2550444, 2550444, 2834995, 3681328, 2468049, 2468049, 2468049, 2468049, 3681328, 3681328, 3681328, 3681328, 5210278, 3551483, 3660603, 2444817, 2206781]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 130412146, 95481129, 148411512, 148411512, 148411512, 148411512, 95481129, 95481129, 95481129, 95481129, 74685826, 103936882, 103936882, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2984372, 4151242, 2596961, 2596961, 2596961, 2596961, 4151242, 4151242, 4151242, 4151242, 5361275, 3793860, 3793860, 2451831, 2242129]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 181568069, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 113938743, 110714062, 158144700, 172865079],[2371177, 2371177, 2371177, 2371177, 2371177, 2285859, 2285859, 2095736, 2285859, 2285859, 2623882, 3375792, 2285859, 2285859, 2285859, 2285859, 3375792, 3375792, 3375792, 3375792, 4997992, 3446162, 3558262, 2434905, 2200830]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 109622510, 106519986, 156890385, 171826946],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 3084131, 3818220, 2685112, 2685112, 2685112, 2685112, 3818220, 3818220, 3818220, 3818220, 5458822, 3596209, 3704063, 2455789, 2213367]⟩]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 116135929850507187 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 116135929850507187 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 116135929850507187 ≤ 118665605934838176 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4133973483,956927681,25129485],
![0,36997622390,6460829043,682194265],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2123047459873,314866937180,0,453564023],
![4904546064763,146727623976,74324785459,1189224185],
![44066497107542,0,0,0],
![0,646563037320,57049721963,0],
![17341332898281,217195747646,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887318359,131122435275,21353710077,397402906]
  | some i => match i.val with
    | 1 => ![440573235201,119769339691,19162783360,406454543]
    | 3 => ![440573235201,119769339691,19162783360,406454543]
    | 4 => ![440573235201,119769339691,19162783360,406454543]
    | 5 => ![1844331585163,110319886143,19132768669,448035023]
    | 7 => ![1867170935612,110319886143,19132768669,446731038]
    | 9 => ![1690133187441,110319886143,20576922612,500546311]
    | 10 => ![2018200660509,110319886143,19132768669,446731038]
    | 12 => ![1922666181969,111717317924,20799092791,425945699]
    | 13 => ![2434545276781,110319886143,19132768669,446731038]
    | 15 => ![1948989203144,110319886143,19132768669,446731038]
    | 16 => ![2313387532593,113085863534,21678215830,389618778]
    | 17 => ![2102605789459,110319886143,19132768669,446731038]
    | 18 => ![2439240530065,117706925910,26835868647,338309370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 118927719, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3298144, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 118927719, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3298144, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 118927719, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 4661108, 4151242, 4073633, 4073633, 4073633, 4073633, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3298144, 2410798, 2169861]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481129, 95481129, 95481129, 70664578, 115439622, 118927719, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3329288, 4151242, 2903930, 2903930, 2903930, 2903930, 4151242, 4151242, 4151242, 4151242, 5681325, 3395789, 3298144, 2377500, 2169861]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920451, 139618809, 128920450, 128920451, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 118927719, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 3298104, 4151242, 2876097, 2876097, 2876097, 2876097, 4151242, 4151242, 4151242, 4151242, 5653023, 3387973, 3298144, 2376352, 2169861]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 113554594, 118927719, 161126822, 176699544],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 3572852, 4151242, 3113682, 3113682, 3113682, 3113682, 4151242, 4151242, 4151242, 4151242, 5890213, 3459516, 3298144, 2385253, 2154527]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 118927719, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3091896, 4151242, 2692042, 2692042, 2692042, 2692042, 4151242, 4151242, 4151242, 4151242, 5465869, 3336288, 3298144, 2368758, 2169861]⟩,
⟨51784,111689732198,10965057187,0,0,0,0,[127670305, 127670305, 127670305, 127670305, 127670305, 138423911, 138423911, 151778836, 138423911, 138423911, 121635842, 100528596, 138423911, 138423911, 138423911, 138423911, 100528596, 100528596, 100528596, 100528596, 71884220, 116397237, 120892252, 161829042, 177280737],[3053407, 3053407, 3053407, 3053407, 3053407, 2808467, 2808467, 2540896, 2808467, 2808467, 3222334, 3937911, 2808467, 2808467, 2808467, 2808467, 3937911, 3937911, 3937911, 3937911, 5584254, 3368982, 3243150, 2373561, 2147508]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920450, 139618809, 128920450, 128920450, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481128, 95481128, 95481128, 79854015, 118927719, 118927719, 163374854, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2628910, 4151242, 2290198, 2290198, 2290198, 2290198, 4151242, 4151242, 4151242, 4151242, 5003048, 3298144, 3298144, 2347824, 2169861]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920451, 139618809, 128920451, 128920450, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 118927719, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 3186394, 4151242, 2776388, 2776388, 2776388, 2776388, 4151242, 4151242, 4151242, 4151242, 5551635, 3359974, 3298144, 2372238, 2169861]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 140692705, 104635214, 160110985, 160110985, 160110985, 160110985, 104635214, 104635214, 104635214, 104635214, 77967625, 121173686, 121928705, 163008972, 178257306],[2510319, 2510319, 2510319, 2510319, 2510319, 2632542, 2632542, 2434080, 2632542, 2632542, 2758654, 3769584, 2402167, 2402167, 2402167, 2402167, 3769584, 3769584, 3769584, 3769584, 5133512, 3235271, 3214136, 2353916, 2135715]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920451, 130412146, 95481128, 148411512, 148411512, 148411512, 148411512, 95481128, 95481128, 95481128, 95481128, 74685826, 118596947, 118927719, 162372438, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2984372, 4151242, 2596961, 2596961, 2596961, 2596961, 4151242, 4151242, 4151242, 4151242, 5361275, 3307404, 3298144, 2364514, 2169861]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 122712201, 128009759, 163389032, 178571863],[2371177, 2371177, 2371177, 2371177, 2371177, 2285859, 2285859, 1923457, 2285859, 2285859, 2623882, 3375792, 2285859, 2285859, 2285859, 2285859, 3375792, 3375792, 3375792, 3375792, 4997992, 3192203, 3043905, 2347588, 2131917]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 117634637, 121510824, 162134718, 177533729],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 3084131, 3818220, 2685112, 2685112, 2685112, 2685112, 3818220, 3818220, 3818220, 3818220, 5458822, 3334342, 3225834, 2368472, 2144453]⟩]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 118052474503692678 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 118052474503692678 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 118052474503692678 ≤ 120582150588023667 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![835028373784,82159960901,5107206986,0],
![0,0,5560386124,576740978],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,390193323862,0,429010687],
![4479647004648,0,71752575843,1325395488],
![0,0,0,0],
![42327724823549,894131657231,28345044599,0],
![16794677047302,0,22889712703,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302920124,111502783733,19932413319,428526657]
  | some i => match i.val with
    | 1 => ![440573468959,119769339691,19162783360,406453821]
    | 3 => ![440573468959,119769339691,19162783360,406453821]
    | 4 => ![440573468959,119769339691,19162783360,406453821]
    | 5 => ![1844331450797,110319886143,19132769196,446730859]
    | 7 => ![1867170801246,110319886143,19132769196,446730859]
    | 9 => ![1699940574350,110319886143,21264040429,477166633]
    | 10 => ![2018200526142,110319886143,19132769196,446730859]
    | 12 => ![1927502776174,111515335112,22294628911,421997551]
    | 13 => ![2260481688209,110319886143,19132769196,446730859]
    | 15 => ![1948989068778,110319886143,19132769196,446730859]
    | 16 => ![2219804911854,114556714552,22604586825,373793484]
    | 17 => ![2102605655093,110319886143,19132769196,446730859]
    | 18 => ![2429611253294,118083448634,26941796891,345097243]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213799, 119726616, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618809, 128920450, 128920450, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 2460763, 3681522, 2136356, 2136356, 2136356, 2136356, 3681522, 3681522, 3681522, 3681522, 5178727, 3178161, 3275780, 2464817, 2242129]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168383, 77669459, 123213798, 119726616, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 2442216, 3681522, 2121047, 2121047, 2229916, 2121047, 3681522, 3681522, 3681522, 3681522, 5154134, 3178161, 3275780, 2463669, 2242129]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 149549167, 107168382, 170189808, 170189808, 170189808, 170189808, 107168383, 107168383, 107168383, 107168383, 75065733, 123213798, 122239696, 155912106, 171017273],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 2578019, 3681522, 2234356, 2234356, 2234356, 2234356, 3681522, 3681522, 3681522, 3681522, 5334209, 3178161, 3205430, 2472077, 2223144]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 165071844, 107168382, 187854911, 187854911, 187854911, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2319569, 3681522, 2019818, 2019818, 2019818, 2229916, 3681522, 3681522, 3681522, 3681522, 4991503, 3178161, 3275780, 2456075, 2242129]⟩,
⟨51784,111487797850,11010113042,0,0,0,0,[127991470, 127991470, 127991470, 127991470, 127991470, 136472263, 136472263, 162694964, 136472263, 136472263, 160648181, 118540445, 182820698, 182820698, 182820698, 182820698, 118540445, 118540445, 118540445, 118540445, 78608803, 124402456, 123454721, 156599315, 171586042],[3044416, 3044416, 3044416, 3044416, 3044416, 2851317, 2851317, 2359144, 2851317, 2851317, 2393222, 3308985, 2080609, 2080609, 2080609, 2080609, 3308985, 3308985, 3308985, 3308985, 5089168, 3144886, 3171417, 2460635, 2216276]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920451, 139618809, 128920451, 128920451, 176888747, 107168382, 201302772, 201302772, 201302772, 201302772, 107168383, 107168383, 107168383, 107168383, 83793178, 123213798, 119726616, 157604871, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2152242, 3681522, 1857425, 1857425, 1857425, 1857425, 3681522, 3681522, 3681522, 3681522, 4763477, 3178161, 3275780, 2443893, 2242129]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 161696154, 107168382, 170456466, 184013311, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 2375774, 3681522, 2229916, 2066208, 2066208, 2066208, 3681522, 3681522, 3681522, 3681522, 5066031, 3178161, 3275780, 2459555, 2242129]⟩,
⟨48940,114528447534,10379798097,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 174904794, 119655124, 170456466, 199044996, 199044996, 199044996, 119655124, 119655124, 119655124, 119655124, 83159853, 127426558, 123820146, 157482032, 172316622],[2613783, 2613783, 2613783, 2613783, 2613783, 2525616, 2525616, 2321484, 2525616, 2525616, 2176199, 3277781, 2229916, 1884689, 1884689, 1884689, 3277781, 3277781, 3277781, 3277781, 4801137, 3060230, 3161187, 2445938, 2207453]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920450, 169188586, 107168382, 192539842, 192539842, 192539842, 192539842, 107168382, 107168382, 107168382, 107168382, 81335104, 123213798, 119726616, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2251026, 3681522, 1963244, 1963244, 1963244, 1963244, 3681522, 3681522, 3681522, 3681522, 4909643, 3178161, 3275780, 2451831, 2242129]⟩,
⟨50132,118054335403,9089974354,0,0,0,0,[161332863, 161332863, 161332863, 161332863, 161332863, 164341906, 164341906, 196607759, 164341906, 164341906, 185137791, 135252865, 202924354, 202924354, 210690341, 210690341, 135252865, 135252865, 135252865, 135252865, 86426470, 130394025, 128933557, 158115621, 172841012],[2381823, 2381823, 2381823, 2381823, 2381823, 2331723, 2331723, 1914121, 2331723, 2331723, 2052629, 2878090, 1837843, 1837843, 1773903, 1773903, 2878090, 2878090, 2878090, 2878090, 4606892, 2984770, 3018044, 2435389, 2201121]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587703, 125587704, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 158882589, 109948041, 180811421, 180811421, 180811421, 170456466, 109948041, 109948041, 109948041, 109948041, 78045184, 124151596, 120637872, 156489997, 170581532],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 2422619, 3584892, 2104873, 2104873, 2104873, 2229916, 3584892, 3584892, 3584892, 3584892, 5128148, 3151909, 3250271, 2462456, 2228406]⟩]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 116805664130049087 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 116805664130049087 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 116805664130049087 ≤ 119252350401332286 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327326,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922915339631,9007134018,6318516513,0],
![0,73248768140,4396638105,575971461],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,236258681995,71752575843,1595670508],
![4479647004648,153934641869,0,0],
![0,0,0,159057570],
![40239749151029,894131657231,45057504792,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829812988538,110216501589,19085207713,458115405]
  | some i => match i.val with
    | 1 => ![440573480003,119980085292,19115221852,406453821]
    | 3 => ![440573480003,119980085292,19115221852,406453821]
    | 4 => ![440573480003,119980085292,19115221852,406453821]
    | 5 => ![1844331466777,110216501589,19085207713,458115405]
    | 7 => ![1867170817225,110288878722,19085207713,449524459]
    | 9 => ![1787827154836,110216501589,20183327199,467770578]
    | 10 => ![2018200542122,110312442844,19085207713,447497751]
    | 12 => ![1930302659026,111392684192,22224172671,437344097]
    | 13 => ![2434602114381,110305959773,19085207713,447497751]
    | 15 => ![1948989084758,110305959773,19085207713,447497751]
    | 16 => ![2289696492850,113636070486,21887269030,385733881]
    | 17 => ![2102605671073,110319886143,19132768825,445847642]
    | 18 => ![2471801787634,116433717197,26477597792,351347303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171801, 126171801, 139271728, 126171801, 126171801, 156591633, 107168383, 178204269, 178204269, 178204269, 170456466, 107168383, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 150042722, 162860960],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 2460763, 3681522, 2136356, 2136356, 2136356, 2229916, 3681522, 3681522, 3681522, 3681522, 5178727, 3178161, 3275780, 2569802, 2356380]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 157705592, 107168382, 179471976, 179471976, 179471976, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 150111694, 162860960],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 2442216, 3681522, 2121047, 2121047, 2121047, 2121047, 3681522, 3681522, 3681522, 3681522, 5154134, 3178161, 3275780, 2568653, 2356380]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 153835725, 107168382, 175067993, 170456466, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 123213798, 121021257, 149872086, 164080800],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 2506649, 3681522, 2174229, 2229916, 2174229, 2174229, 3681522, 3681522, 3681522, 3681522, 5239572, 3178161, 3239538, 2572643, 2336070]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 165071844, 107168382, 170456466, 187854911, 170456466, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 150567785, 162860960],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2319569, 3681522, 2229916, 2019818, 2229916, 2019818, 3681522, 3681522, 3681522, 3681522, 4991503, 3178161, 3275780, 2561059, 2356380]⟩,
⟨51784,111365176359,11037472508,0,0,0,0,[128177390, 128177390, 128177390, 128177390, 128177390, 131749486, 131749486, 157616348, 131749486, 131749486, 160784741, 118458168, 182976106, 182976106, 182976106, 182976106, 118458168, 118458168, 118458168, 118458168, 78652396, 124383299, 123427748, 150302344, 164731073],[3039212, 3039212, 3039212, 3039212, 3039212, 2955010, 2955010, 2443702, 2955010, 2955010, 2390949, 3311289, 2078733, 2078733, 2078733, 2078733, 3311289, 3311289, 3311289, 3311289, 5086153, 3145422, 3172172, 2565479, 2325243]⟩,
⟨46746,110278712691,8756453466,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128734715, 128734715, 139271728, 128734715, 128734715, 185381220, 107168382, 201302772, 201302772, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 86504178, 123213798, 119726616, 151825266, 162860960],[2789852, 2789852, 2789852, 2789852, 2789852, 3023610, 3023610, 2789852, 3023610, 3023610, 2049689, 3681522, 1857425, 1857425, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 4602271, 3178161, 3275780, 2540123, 2356380]⟩,
⟨49416,110278712691,10639321345,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128734715, 128734715, 139271728, 128734715, 128734715, 161696154, 107168382, 184013311, 184013311, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 150358775, 162860960],[3006194, 3006194, 3006194, 3006194, 3006194, 3023610, 3023610, 2789852, 3023610, 3023610, 2375774, 3681522, 2066208, 2066208, 2066208, 2066208, 3681522, 3681522, 3681522, 3681522, 5066031, 3178161, 3275780, 2564539, 2356380]⟩,
⟨48940,113608024369,10571256255,0,0,0,0,[152042150, 152042150, 152042150, 152042150, 152042150, 147850977, 147850977, 159722223, 147850977, 147850977, 170456466, 117246505, 202924354, 202924354, 202924354, 170456466, 117246505, 117246505, 117246505, 117246505, 84248046, 126613942, 123030528, 151387669, 165629342],[2536511, 2536511, 2536511, 2536511, 2536511, 2606294, 2606294, 2408640, 2606294, 2606294, 2229916, 3345208, 1837843, 1837843, 1837843, 2229916, 3345208, 3345208, 3345208, 3345208, 4736429, 3082979, 3183292, 2547408, 2310287]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 169188586, 107339426, 192539842, 192539842, 170456466, 192539842, 107339426, 107339426, 107339426, 107339426, 81335104, 123271505, 119782689, 150822678, 162913793],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 2251026, 3675576, 1963244, 1963244, 2229916, 1963244, 3675576, 3675576, 3675576, 3675576, 4909643, 3176546, 3274210, 2556815, 2355500]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 187195569, 133754586, 213032133, 213032133, 170456466, 213032133, 133754586, 133754586, 133754586, 133754586, 87083362, 129317188, 128442376, 151937604, 166084496],[2335177, 2335177, 2335177, 2335177, 2335177, 2373953, 2373953, 1955026, 2373953, 2373953, 2027780, 2910986, 1754622, 1754622, 2229916, 1754622, 2910986, 2910986, 2910986, 2910986, 4568869, 3008413, 3031794, 2538252, 2302709]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171801, 155883520, 107168382, 170456466, 177398422, 170456466, 177398422, 107168383, 107168383, 107168383, 107168383, 77087810, 123213799, 119726616, 149998878, 162860960],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 2472553, 3681522, 2229916, 2146087, 2229916, 2146087, 3681522, 3681522, 3681522, 3681522, 5194361, 3178161, 3275780, 2570532, 2356380]⟩]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 113710584089180505 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 113710584089180505 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 113710584089180505 ≤ 116085439629622340 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![818098972924,0,0,247888745],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366744802578,13395519848,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922915339631,7107202072,10715154618,0],
![0,75219487080,0,556330112],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,390193323862,71752575843,1596802165],
![4479647004648,0,0,0],
![42327724823549,0,0,157925913],
![0,894131657231,51234757302,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1740650345174,110311190104,19085207688,496233515]
  | some i => match i.val with
    | 1 => ![440573468958,119980085292,19115221852,406453752]
    | 3 => ![440573468958,119980085292,19115221852,406453752]
    | 4 => ![440573468958,119980085292,19115221852,406453752]
    | 5 => ![1844331432904,110311190104,19085207688,472390618]
    | 7 => ![1867170783353,110311190104,19085207688,467139101]
    | 9 => ![1864421994742,110311190104,19266780355,467770578]
    | 10 => ![2018200508250,110477918353,19085207688,467139101]
    | 12 => ![1931334241977,111476865959,22211712583,452383321]
    | 13 => ![2337076212956,110311190104,19085207688,467139101]
    | 15 => ![1948989050886,110311190104,19085207688,467139101]
    | 16 => ![2293002621561,113690812157,21854531895,389305896]
    | 17 => ![2102605637200,110319886143,19132768800,465488992]
    | 18 => ![2486877540377,115844224231,26311748580,359761642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,110283941767,12905731940,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139271728, 122726252, 122726252, 152855847, 107168382, 173952873, 173952873, 173952873, 170456466, 107168383, 107168383, 107168383, 107168383, 76121304, 123213799, 119726616, 156116843, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3191809, 3191809, 2789852, 3191809, 3191809, 2522964, 3681522, 2187695, 2187695, 2187695, 2229916, 3681522, 3681522, 3681522, 3681522, 5261205, 3178161, 3275780, 2468669, 2242129]⟩,
⟨49888,110283941767,10804653884,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 123993959, 123993959, 139271728, 123993959, 123993959, 153969806, 107168382, 170456466, 175220580, 175220580, 175220580, 107168382, 107168382, 107168382, 107168382, 76476907, 123213798, 119726616, 156185815, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3156322, 3156322, 2789852, 3156322, 3156322, 2504416, 3681522, 2229916, 2172386, 2172386, 2172386, 3681522, 3681522, 3681522, 3681522, 5236611, 3178161, 3275780, 2467520, 2242129]⟩,
⟨53272,110283941767,13923015806,0,0,0,0,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140596761, 123841372, 123841372, 153835725, 107168383, 170456466, 175067993, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 123213799, 119940683, 156177514, 169924626],[3161675, 3161675, 3161675, 3161675, 3161675, 3160593, 3160593, 2760760, 3160593, 3160593, 2506649, 3681522, 2229916, 2174229, 2174229, 2174229, 3681522, 3681522, 3681522, 3681522, 5239572, 3178161, 3269788, 2467658, 2238771]⟩,
⟨58946,110450630011,16446549679,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920450, 161336058, 107168382, 183603515, 170456466, 170456466, 183603515, 107168382, 107168382, 107168382, 107168382, 78828390, 123213799, 119726616, 156641906, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2381769, 3681522, 2071156, 2229916, 2229916, 2071156, 3681522, 3681522, 3681522, 3681522, 5073981, 3178161, 3275780, 2459926, 2242129]⟩,
⟨51784,111449337927,11018694270,0,0,0,0,[128245895, 128245895, 128245895, 128245895, 128245895, 127555352, 127555352, 152598764, 127555352, 127555352, 157099273, 118413299, 178781972, 178781972, 170456466, 170456466, 118413299, 118413299, 118413299, 118413299, 77475907, 124372852, 123413039, 156379580, 171404178],[3037294, 3037294, 3037294, 3037294, 3037294, 3056625, 3056625, 2527244, 3056625, 3056625, 2452311, 3312545, 2129380, 2129380, 2229916, 2229916, 3312545, 3312545, 3312545, 3312545, 5167520, 3145715, 3172584, 2464294, 2218472]⟩,
⟨46746,110283941767,8755326128,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 124143804, 124143804, 139271728, 124143804, 124143804, 176888747, 107168382, 201302772, 201302772, 170456466, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 123213798, 119726616, 157604871, 169722927],[2789852, 2789852, 2789852, 2789852, 2789852, 3152127, 3152127, 2789852, 3152127, 3152127, 2152242, 3681522, 1857425, 1857425, 2229916, 1857425, 3681522, 3681522, 3681522, 3681522, 4763477, 3178161, 3275780, 2443893, 2242129]⟩,
⟨49416,110283941767,10638195006,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 124143804, 124143804, 139271728, 124143804, 124143804, 157960367, 107168382, 179761915, 170456466, 179761915, 170456466, 107168383, 107168382, 107168382, 107168382, 77750789, 123213799, 119726616, 156432896, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3152127, 3152127, 2789852, 3152127, 3152127, 2437974, 3681522, 2117546, 2229916, 2117546, 2229916, 3681522, 3681522, 3681522, 3681522, 5148509, 3178161, 3275780, 2463406, 2242129]⟩,
⟨48940,113662752906,10559872117,0,0,0,0,[152261674, 152261674, 152261674, 152261674, 152261674, 147629834, 147629834, 159483324, 147629834, 147629834, 174739119, 117128774, 198856454, 198856454, 170456466, 198856454, 117128774, 117128774, 117128774, 117128774, 83106966, 126574222, 122991932, 157471774, 172308132],[2532856, 2532856, 2532856, 2532856, 2532856, 2609976, 2609976, 2412617, 2609976, 2609976, 2178200, 3348503, 1886966, 1886966, 2229916, 1886966, 3348503, 3348503, 3348503, 3348503, 4804282, 3084090, 3184372, 2446109, 2207556]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 124392940, 124392940, 139618808, 124392940, 124392940, 165452799, 107339426, 188288445, 170456466, 188288445, 170456466, 107339426, 107339426, 107339426, 107339426, 80142552, 123222445, 119782689, 156896799, 169775760],[2782232, 2782232, 2782232, 2782232, 2782232, 3145153, 3145153, 2782232, 3145153, 3145153, 2313226, 3675576, 2014582, 2229916, 2014582, 2229916, 3675576, 3675576, 3675576, 3675576, 4983092, 3177919, 3274210, 2455682, 2241250]⟩,
⟨50132,115815648285,9578250843,0,0,0,0,[165135500, 165135500, 165135500, 165135500, 165135500, 158390900, 158390900, 189488370, 158390900, 158390900, 184195082, 133158093, 209617521, 209617521, 170456466, 209617521, 133158093, 133158093, 133158093, 133158093, 86125535, 128715401, 128246827, 158057252, 172792703],[2318509, 2318509, 2318509, 2318509, 2318509, 2430806, 2430806, 2000092, 2430806, 2430806, 2064013, 2924082, 1782736, 1782736, 2229916, 1782736, 2924082, 2924082, 2924082, 2924082, 4624787, 3024151, 3037268, 2436361, 2201704]⟩,
⟨45067,110283941767,10752507906,0,0,0,0,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139271728, 116971401, 116971401, 147798945, 107168382, 168198022, 168198022, 168198022, 168198022, 107168382, 107168382, 107168382, 107168382, 74507021, 123213798, 119726616, 155803739, 169722927],[3391748, 3391748, 3391748, 3391748, 3391748, 3352909, 3352909, 2789852, 3352909, 3352909, 2607160, 3681522, 2267519, 2267519, 2267519, 2267519, 3681522, 3681522, 3681522, 3681522, 5375506, 3178161, 3275780, 2473882, 2242129]⟩]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 115550820241902114 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 115550820241902114 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 115550820241902114 ≤ 117897074773327479 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327326,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922915339631,5183936893,4064658793,0],
![0,77071965265,6650495826,575971461],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,426450066990,0,412866192],
![6101699898751,0,75037468764,1090869716],
![42442277363392,0,0,159057570],
![0,857874914103,28976560366,0],
![17341332898281,0,24110641907,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829813106923,110216501589,19085207161,458115405]
  | some i => match i.val with
    | 1 => ![440573235200,119980085292,19115221852,406453821]
    | 3 => ![440573235200,119980085292,19115221852,406453821]
    | 4 => ![440573235200,119980085292,19115221852,406453821]
    | 5 => ![1844331585162,110216501589,19085207161,458115405]
    | 7 => ![1867170935611,110288878722,19085207161,449524459]
    | 9 => ![1787827273221,110216501589,20183326647,467771363]
    | 10 => ![2018200660508,110312442844,19085207161,447497751]
    | 12 => ![1930302414224,111392684192,22224202494,437344097]
    | 13 => ![2097378753170,110305959773,19085207161,447497751]
    | 15 => ![1948989203143,110305959773,19085207161,447497751]
    | 16 => ![2258268307152,113813983857,22198497687,380553378]
    | 17 => ![2102605789458,110319886143,19132769173,445847740]
    | 18 => ![2471801542832,116433717197,26477627615,351347303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 127199362, 123599381, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199362, 123599381, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 127199362, 123599381, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 156591633, 107168382, 170456466, 178204269, 170456466, 178204269, 107168382, 107168383, 107168383, 107168383, 77313856, 127199362, 123599381, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 2460763, 3681522, 2229916, 2136356, 2229916, 2136356, 3681522, 3681522, 3681522, 3681522, 5178727, 3066591, 3167367, 2377500, 2169861]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 127199362, 123599381, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 2442216, 3681522, 2121047, 2121047, 2229916, 2121047, 3681522, 3681522, 3681522, 3681522, 5154134, 3066591, 3167367, 2376352, 2169861]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 153835725, 107168382, 175067993, 175067993, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 127199362, 124894022, 161421846, 176649550],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 2506649, 3681522, 2174229, 2174229, 2174229, 2174229, 3681522, 3681522, 3681522, 3681522, 5239572, 3066591, 3131125, 2380341, 2155130]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 165071844, 107168382, 187854911, 187854911, 170456466, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 127199362, 123599381, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2319569, 3681522, 2019818, 2019818, 2229916, 2019818, 3681522, 3681522, 3681522, 3681522, 4991503, 3066591, 3167367, 2368758, 2169861]⟩,
⟨51784,111365176359,11037472508,0,0,0,0,[128177390, 128177390, 128177390, 128177390, 128177390, 131749486, 131749486, 157616348, 131749486, 131749486, 160784741, 118458168, 182976106, 182976106, 182976106, 182976106, 118458168, 118458168, 118458168, 118458168, 78652396, 128852860, 127300513, 161852103, 177299823],[3039212, 3039212, 3039212, 3039212, 3039212, 2955010, 2955010, 2443702, 2955010, 2955010, 2390949, 3311289, 2078733, 2078733, 2078733, 2078733, 3311289, 3311289, 3311289, 3311289, 5086153, 3020303, 3063759, 2373177, 2147278]⟩,
⟨46746,110278712691,8756453466,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128734715, 128734715, 139271728, 128734715, 128734715, 168933651, 107168382, 170456466, 192249721, 192249721, 170456466, 107168382, 107168382, 107168382, 107168382, 81253722, 127199362, 123599381, 162356653, 175429710],[2789852, 2789852, 2789852, 2789852, 2789852, 3023610, 3023610, 2789852, 3023610, 3023610, 2255271, 3681522, 2229916, 1966747, 1966747, 2229916, 3681522, 3681522, 3681522, 3681522, 4914483, 3066591, 3167367, 2364777, 2169861]⟩,
⟨49416,110278712691,10639321345,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128734715, 128734715, 139271728, 128734715, 128734715, 161696154, 107168382, 184013311, 170456466, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 127199362, 123599381, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3023610, 3023610, 2789852, 3023610, 3023610, 2375774, 3681522, 2066208, 2229916, 2066208, 2066208, 3681522, 3681522, 3681522, 3681522, 5066031, 3066591, 3167367, 2372238, 2169861]⟩,
⟨48940,113785895051,10534257194,0,0,0,0,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 176780795, 118365727, 201179920, 201179920, 201179920, 201179920, 118365727, 118365727, 118365727, 118365727, 83758718, 130977107, 127270208, 162842519, 178119541],[2571258, 2571258, 2571258, 2571258, 2571258, 2571290, 2571290, 2370826, 2571290, 2571290, 2153545, 3313876, 1858909, 1858909, 1858909, 1858909, 3313876, 3313876, 3313876, 3313876, 4765526, 2971968, 3064607, 2356687, 2137379]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 169188586, 107339426, 192539842, 170456466, 192539842, 170456466, 107339426, 107339426, 107339426, 107339426, 81335104, 127257069, 123655454, 162372438, 175482544],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 2251026, 3675576, 1963244, 2229916, 1963244, 2229916, 3675576, 3675576, 3675576, 3675576, 4909643, 3064975, 3165798, 2364514, 2169223]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 187195569, 133754586, 170456466, 213032133, 213032133, 213032133, 133754586, 133754586, 133754586, 133754586, 87083362, 133150943, 132315141, 163487363, 178653246],[2335177, 2335177, 2335177, 2335177, 2335177, 2373953, 2373953, 1955026, 2373953, 2373953, 2027780, 2910986, 2229916, 1754622, 1754622, 1754622, 2910986, 2910986, 2910986, 2910986, 4568869, 2924239, 2942590, 2345951, 2130934]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171802, 155883520, 107168382, 170456466, 170456466, 177398422, 170456466, 107168383, 107168382, 107168382, 107168382, 77087810, 127199362, 123599381, 161548638, 175429710],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 2472553, 3681522, 2229916, 2229916, 2146087, 2229916, 3681522, 3681522, 3681522, 3681522, 5194361, 3066591, 3167367, 2378230, 2169861]⟩]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 117747579184599544 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 117747579184599544 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 117747579184599544 ≤ 120122434725041379 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![272557954611,64095435747,9213457521,632329873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,400464109828,0,429884961],
![4093671169650,0,66866832610,1464020219],
![40792185222082,0,0,0],
![0,901925822097,29968947589,0],
![16137207159945,0,21475997534,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302604966,111502783733,19932413319,428526657]
  | some i => match i.val with
    | 1 => ![440573480003,119980085292,19115221852,406453821]
    | 3 => ![440573480003,119980085292,19115221852,406453821]
    | 4 => ![440573480003,119980085292,19115221852,406453821]
    | 5 => ![1844331466778,110312017166,19085207712,447854384]
    | 7 => ![1867170817226,110312017166,19085207712,447854384]
    | 9 => ![1699940585395,110312017166,20302242351,477166580]
    | 10 => ![2018200542123,110312442844,19085207712,447854384]
    | 12 => ![1900399483987,112641466283,22585810643,426885980]
    | 13 => ![2434602114382,110312017166,19085207712,447854384]
    | 15 => ![1948989084759,110312017166,19085207712,447854384]
    | 16 => ![2303236941779,113567974908,21753186890,387965813]
    | 17 => ![2102605671074,110319886143,19132768824,445847637]
    | 18 => ![2429611264339,118083448634,26941780177,345097243]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,110284768631,12905548513,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128908255, 128908255, 139271728, 128908255, 128908255, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767891, 101767891, 101767891, 101767891, 74722124, 115463911, 112196064, 150042722, 162860960],[3199020, 3199020, 3199020, 3199020, 3199020, 3018752, 3018752, 2789852, 3018752, 3018752, 3011909, 3885533, 2620725, 2620725, 2620725, 2620725, 3885533, 3885533, 3885533, 3885533, 5358386, 3395109, 3506743, 2569802, 2356380]⟩,
⟨49888,110284768631,10804474745,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128908255, 128908255, 139271728, 128908255, 128908255, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767891, 101767891, 101767891, 75077727, 115463910, 112196064, 150111694, 162860960],[3156564, 3156564, 3156564, 3156564, 3156564, 3018752, 3018752, 2789852, 3018752, 3018752, 2987451, 3885533, 2599618, 2599618, 2599618, 2599618, 3885533, 3885533, 3885533, 3885533, 5333380, 3395109, 3506743, 2568653, 2356380]⟩,
⟨53272,110284768631,13922841493,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 122115492, 101767891, 138969762, 138969762, 138969762, 138969762, 101767891, 101767891, 101767891, 101767891, 72474001, 115463910, 113631313, 149606679, 164155306],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 3208907, 3885533, 2796482, 2796482, 2796482, 2796482, 3885533, 3885533, 3885533, 3885533, 5537313, 3395109, 3456849, 2577062, 2334829]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 115463910, 112196064, 150567785, 162860960],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2825719, 3885533, 2460044, 2460044, 2460044, 2460044, 3885533, 3885533, 3885533, 3885533, 5170749, 3395109, 3506743, 2561059, 2356380]⟩,
⟨51784,112613658814,10758909477,0,0,0,0,[126191750, 126191750, 126191750, 126191750, 126191750, 134967901, 134967901, 161466646, 134967901, 134967901, 131892594, 114358221, 150096290, 150096290, 150096290, 150096290, 114358221, 114358221, 114358221, 114358221, 75595085, 117780127, 116323554, 150212040, 164656333],[3094797, 3094797, 3094797, 3094797, 3094797, 2884347, 2884347, 2379595, 2884347, 2884347, 2951867, 3431579, 2568910, 2568910, 2568910, 2568910, 3431579, 3431579, 3431579, 3431579, 5297599, 3330270, 3371044, 2566983, 2326487]⟩,
⟨46746,110284768631,8755147864,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128908255, 128908255, 139271728, 128908255, 128908255, 157947545, 101767891, 179747323, 179747323, 170456466, 179747323, 101767891, 101767891, 101767891, 101767891, 83912446, 115463910, 112196064, 151825266, 162860960],[2789852, 2789852, 2789852, 2789852, 2789852, 3018752, 3018752, 2789852, 3018752, 3018752, 2438188, 3885533, 2117722, 2117722, 2229916, 2117722, 3885533, 3885533, 3885533, 3885533, 4756385, 3395109, 3506743, 2540123, 2356380]⟩,
⟨49416,110284768631,10638016901,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128908255, 128908255, 139271728, 128908255, 128908255, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767891, 101767890, 101767891, 76351609, 115463910, 112196064, 150358775, 162860960],[3006194, 3006194, 3006194, 3006194, 3006194, 3018752, 3018752, 2789852, 3018752, 3018752, 2899835, 3885533, 2524006, 2524006, 2524006, 2524006, 3885533, 3885533, 3885533, 3885533, 5245277, 3395109, 3506743, 2564539, 2356380]⟩,
⟨48940,113539945130,10585417487,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 151540392, 111363819, 172455861, 172455861, 172455861, 172455861, 111363819, 111363819, 111363819, 111363819, 81867130, 118701372, 115341899, 151428559, 165663185],[2521541, 2521541, 2521541, 2521541, 2521541, 2621374, 2621374, 2424931, 2621374, 2621374, 2544866, 3535675, 2205772, 2205772, 2205772, 2205772, 3535675, 3535675, 3535675, 3535675, 4878007, 3304481, 3398525, 2546728, 2309723]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 115471735, 112252137, 150822678, 162913793],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 2735332, 3878303, 2382040, 2382040, 2382040, 2382040, 3878303, 3878303, 3878303, 3878303, 5079861, 3394890, 3504794, 2556815, 2355500]⟩,
⟨50132,118054335403,9089974354,0,0,0,0,[161332863, 161332863, 161332863, 161332863, 161332863, 164341906, 164341906, 196607759, 164341906, 164341906, 157704116, 129463028, 179470296, 170456466, 179470296, 179470296, 129463028, 129463028, 129463028, 129463028, 83834738, 123191194, 121459078, 151810194, 165979045],[2381823, 2381823, 2381823, 2381823, 2381823, 2331723, 2331723, 1914121, 2331723, 2331723, 2442241, 3005211, 2121068, 2229916, 2121068, 2121068, 3005211, 3005211, 3005211, 3005211, 4761006, 3178794, 3227282, 2540374, 2304464]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587704, 125587704, 125587703, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 131448915, 104718593, 149591375, 149591375, 149591375, 149591375, 104718593, 104718593, 104718593, 104718593, 75453452, 116459414, 113163393, 150184569, 163772399],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 2961609, 3766685, 2577316, 2577316, 2577316, 2577316, 3766685, 3766685, 3766685, 3766685, 5307394, 3367241, 3473115, 2567440, 2341205]⟩]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 112907347050118616 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 112907347050118616 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 112907347050118616 ≤ 115354033321401815 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5555704583,7417756723,26284229],
![0,35575891291,0,681039521],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163045605124,314866937180,0,453564023],
![3491344688469,102395306421,58637477778,1735176334],
![0,0,0,0],
![41655117377370,908091102520,39946300168,0],
![16137207159945,0,21476139075,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302604967,111502783733,19932413319,428526657]
  | some i => match i.val with
    | 1 => ![440573480004,119769339691,19162783360,406454543]
    | 3 => ![440573480004,119769339691,19162783360,406454543]
    | 4 => ![440573480004,119769339691,19162783360,406454543]
    | 5 => ![1844331466779,110319886143,19132769221,446731022]
    | 7 => ![1867170817227,110319886143,19132769221,446731022]
    | 9 => ![1699940585396,110319886143,21264024532,477165971]
    | 10 => ![2018200542124,110319886143,19132769221,446731022]
    | 12 => ![1900070605076,112660929044,22626387681,426945342]
    | 13 => ![2434545158396,110319886143,19132769221,446731022]
    | 15 => ![1948989084760,110319886143,19132769221,446731022]
    | 16 => ![2313387377300,113085863534,21678215482,389618778]
    | 17 => ![2102605671075,110319886143,19132769221,446731022]
    | 18 => ![2449380007700,117310447066,26724301416,342393374]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3383899, 4151242, 2952675, 2952675, 2952675, 2952675, 4151242, 4151242, 4151242, 4151242, 5681325, 3818318, 3941953, 2569802, 2356380]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985281, 123985280, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 103358207, 100432974, 150111694, 162860960],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 3352716, 4151242, 2924841, 2924841, 2924841, 2924841, 4151242, 4151242, 4151242, 4151242, 5653023, 3818318, 3941953, 2568653, 2356380]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 103949432, 102946055, 149606679, 164155306],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5876355, 3793424, 3835738, 2577062, 2334829]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481128, 95481129, 95481129, 73371664, 103358207, 100432974, 150567785, 162860960],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3146507, 4151242, 2740787, 2740787, 2740787, 2740787, 4151242, 4151242, 4151242, 4151242, 5465869, 3818318, 3941953, 2561059, 2356380]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 107597417, 104552207, 150211047, 164655511],[3095409, 3095409, 3095409, 3095409, 3095409, 2884747, 2884747, 2379959, 2884747, 2884747, 3307796, 3793860, 2884747, 2884747, 2884747, 2884747, 3793860, 3793860, 3793860, 3793860, 5612254, 3666608, 3772469, 2566999, 2326501]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 103358207, 100432974, 151825094, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2671743, 4151242, 2327163, 2327163, 2327163, 2327163, 4151242, 4151242, 4151242, 4151242, 5003048, 3818318, 3941953, 2540125, 2356380]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 103358207, 100432974, 150358775, 162860960],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 3241005, 4151242, 2825132, 2825132, 2825132, 2825132, 4151242, 4151242, 4151242, 4151242, 5551635, 3818318, 3941953, 2564539, 2356380]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 138741853, 104635214, 157890879, 157890879, 157890879, 157890879, 104635214, 104635214, 104635214, 104635214, 77967625, 106446600, 103433960, 151459212, 165688555],[2510319, 2510319, 2510319, 2510319, 2510319, 2632542, 2632542, 2434080, 2632542, 2632542, 2801486, 3769584, 2439131, 2439131, 2439131, 2439131, 3769584, 3769584, 3769584, 3769584, 5133512, 3706614, 3815116, 2546217, 2309301]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 103358207, 100432974, 150822678, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 3031264, 4151242, 2637925, 2637925, 2637925, 2637925, 4151242, 4151242, 4151242, 4151242, 5361275, 3818318, 3941953, 2556815, 2356380]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 112569420, 109383493, 151869893, 166028455],[2359966, 2359966, 2359966, 2359966, 2359966, 2313453, 2313453, 1933287, 2313453, 2313453, 2655857, 3397201, 2313453, 2313453, 2313453, 2313453, 3397201, 3397201, 3397201, 3397201, 4987074, 3493764, 3604518, 2539380, 2303642]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 104296004, 101344230, 150184569, 163719565],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 4033760, 2895432, 2895432, 2895432, 2895432, 4033760, 4033760, 4033760, 4033760, 5623119, 3781376, 3903439, 2567440, 2342084]⟩]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 110708192389925331 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 110708192389925331 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 110708192389925331 ≤ 113154878661208530 := by decide +kernel
end p_25_24_24_0_0_v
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

namespace p_25_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41131595872,689596921,707323748],
![0,0,6728159803,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163045605124,314866937180,0,2063157322],
![3491344688469,102388739150,61609504300,0],
![43743093049890,0,0,0],
![0,908097669792,64627665230,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302920125,111502783733,19932413319,428526657]
  | some i => match i.val with
    | 1 => ![440573468960,119769339691,19162783360,406453821]
    | 3 => ![440573468960,119769339691,19162783360,406453821]
    | 4 => ![440573468960,119769339691,19162783360,406453821]
    | 5 => ![1844331450798,110319886143,19132769196,446730740]
    | 7 => ![1867170801247,110319886143,19132769196,446730740]
    | 9 => ![1699940574351,110319886143,20302259035,477165971]
    | 10 => ![2018200526143,110319886143,19132769196,446730740]
    | 12 => ![1900070594031,112660929044,22626384179,426945342]
    | 13 => ![2434545142416,110319886143,19132769196,446730740]
    | 15 => ![1948989068779,110319886143,19132769196,446730740]
    | 16 => ![2305783221269,113567787797,21753186524,387965813]
    | 17 => ![2102605655094,110319886143,19132769196,446730740]
    | 18 => ![2449379996655,117310447066,26724301521,342393374]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103936882, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3383899, 4151242, 2952675, 2952675, 2952675, 2952675, 4151242, 4151242, 4151242, 4151242, 5681325, 3793860, 3793860, 2464817, 2242129]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 103936882, 103936882, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 3352716, 4151242, 2924841, 2924841, 2924841, 2924841, 4151242, 4151242, 4151242, 4151242, 5653023, 3793860, 3793860, 2463669, 2242129]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 103936882, 105316058, 155912106, 171017273],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5876355, 3793860, 3745915, 2472077, 2223144]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481129, 95481129, 95481129, 73371664, 103936882, 103936882, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3146507, 4151242, 2740787, 2740787, 2740787, 2740787, 4151242, 4151242, 4151242, 4151242, 5465869, 3793860, 3793860, 2456075, 2242129]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 108410833, 108056114, 156516474, 171517478],[3095409, 3095409, 3095409, 3095409, 3095409, 2884747, 2884747, 2379959, 2884747, 2884747, 3307796, 3793860, 2884747, 2884747, 2884747, 2884747, 3793860, 3793860, 3793860, 3793860, 5612254, 3638331, 3650662, 2462015, 2217104]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 103936882, 103936882, 158130521, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2671743, 4151242, 2327163, 2327163, 2327163, 2327163, 4151242, 4151242, 4151242, 4151242, 5003048, 3793860, 3793860, 2435141, 2242129]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 103936882, 103936882, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 3241005, 4151242, 2825132, 2825132, 2825132, 2825132, 4151242, 4151242, 4151242, 4151242, 5551635, 3793860, 3793860, 2459555, 2242129]⟩,
⟨48940,113539758064,10585456399,0,0,0,0,[153110343, 153110343, 153110343, 153110343, 153110343, 146945236, 146945236, 158743758, 146945236, 146945236, 138370971, 104906014, 157468808, 157468808, 157468808, 157468808, 104906014, 104906014, 104906014, 104906014, 77849230, 110143924, 107026643, 157741676, 172531516],[2518726, 2518726, 2518726, 2518726, 2518726, 2621374, 2621374, 2424931, 2621374, 2621374, 2809629, 3760170, 2446159, 2446159, 2446159, 2446159, 3760170, 3760170, 3760170, 3760170, 5141700, 3578082, 3686450, 2441615, 2204858]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920451, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 103936882, 103936882, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 3031264, 4151242, 2637925, 2637925, 2637925, 2637925, 4151242, 4151242, 4151242, 4151242, 5361275, 3793860, 3793860, 2451831, 2242129]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 116175383, 112887400, 158175320, 172890422],[2359966, 2359966, 2359966, 2359966, 2359966, 2313453, 2313453, 1933287, 2313453, 2313453, 2655857, 3397201, 2313453, 2313453, 2313453, 2313453, 3397201, 3397201, 3397201, 3397201, 4987074, 3375192, 3482710, 2434395, 2200524]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587704, 125587703, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 106197509, 104848138, 156489997, 170581532],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 4033760, 2895432, 2895432, 2895432, 2895432, 4033760, 4033760, 4033760, 4033760, 5623119, 3715273, 3762182, 2462456, 2228406]⟩]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 112796262421438590 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 112796262421438590 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 112796262421438590 ≤ 115242948692721789 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327326,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360444920458,64190951324,1440456395,0],
![0,0,7773001126,632329873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,266854851404,0,409003657],
![4093671169651,133609258424,66866832610,1309074318],
![42880160894602,0,0,175827206],
![0,697159770691,34749244232,0],
![16794677047302,204766051408,22872953400,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829812972556,110216501589,19085207688,458115405]
  | some i => match i.val with
    | 1 => ![440573468957,120856894350,19115221852,406453821]
    | 3 => ![440573468957,120856894350,19115221852,406453821]
    | 4 => ![440573468957,120856894350,19115221852,406453821]
    | 5 => ![1844331450795,110216501589,19085207688,458115405]
    | 7 => ![1867170801244,110288878722,19085207688,449524459]
    | 9 => ![1787827469993,110216501589,20183327174,467771146]
    | 10 => ![2018200526140,110312442844,19085207688,447854384]
    | 12 => ![1903342579116,112518566065,22550236162,442206768]
    | 13 => ![2267215077873,110302954610,19085207688,447854384]
    | 15 => ![1948989068776,110302954610,19085207688,447854384]
    | 16 => ![2258268352094,114015829444,22198486928,380553378]
    | 17 => ![2102605655091,110319886143,19132768800,445847637]
    | 18 => ![2420018151500,118458555362,27047339976,358430062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 115463910, 112196064, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 3011909, 3885533, 2620725, 2620725, 2620725, 2620725, 3885533, 3885533, 3885533, 3885533, 5358386, 3395109, 3506743, 2464817, 2242129]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 115463910, 112196064, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 2987451, 3885533, 2599618, 2599618, 2599618, 2599618, 3885533, 3885533, 3885533, 3885533, 5333380, 3395109, 3506743, 2463669, 2242129]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767891, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 115463910, 113490706, 156177514, 170942767],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 3088910, 3885533, 2689378, 2689378, 2689378, 2689378, 3885533, 3885533, 3885533, 3885533, 5428405, 3395109, 3461737, 2467658, 2224044]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 115463910, 112196064, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2825719, 3885533, 2460044, 2460044, 2460044, 2460044, 3885533, 3885533, 3885533, 3885533, 5170749, 3395109, 3506743, 2456075, 2242129]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 117752897, 116281594, 156526355, 171525656],[3089327, 3089327, 3089327, 3089327, 3089327, 2987865, 2987865, 2473509, 2987865, 2987865, 2948716, 3436029, 2566190, 2566190, 2566190, 2566190, 3436029, 3436029, 3436029, 3436029, 5294430, 3331032, 3372219, 2461850, 2217005]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 149783485, 101767890, 170456466, 170456466, 170456466, 170456466, 101767890, 101767890, 101767890, 101767890, 81306284, 115463910, 112196064, 157625205, 169722927],[2789852, 2789852, 2789852, 2789852, 2789852, 3026020, 3026020, 2789852, 3026020, 3026020, 2574118, 3885533, 2229916, 2229916, 2229916, 2229916, 3885533, 3885533, 3885533, 3885533, 4911357, 3395109, 3506743, 2443555, 2242129]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 115463910, 112196064, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3026020, 3026020, 2789852, 3026020, 3026020, 2899835, 3885533, 2524006, 2524006, 2524006, 2524006, 3885533, 3885533, 3885533, 3885533, 5245277, 3395109, 3506743, 2459555, 2242129]⟩,
⟨48940,113987692207,10492281162,0,0,0,0,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 149347120, 112965235, 169959875, 169959875, 169959875, 169959875, 112965235, 112965235, 112965235, 112965235, 81166986, 119241655, 115866891, 157598187, 172412757],[2571258, 2571258, 2571258, 2571258, 2571258, 2571290, 2571290, 2370826, 2571290, 2571290, 2581383, 3480004, 2238184, 2238184, 2238184, 2238184, 3480004, 3480004, 3480004, 3480004, 4919640, 3289356, 3383828, 2444004, 2206293]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 115521617, 112252137, 157128105, 169775760],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 2735332, 3878303, 2382040, 2382040, 2382040, 2382040, 3878303, 3878303, 3878303, 3878303, 5079861, 3393494, 3504794, 2451831, 2241250]⟩,
⟨50132,118429352127,9008180053,0,0,0,0,[160695859, 160695859, 160695859, 160695859, 160695859, 158931257, 158931257, 190134817, 158931257, 158931257, 157236230, 130402978, 178937833, 170456466, 170456466, 178937833, 130402978, 130402978, 130402978, 130402978, 83685377, 123659143, 121583510, 158086651, 172817035],[2392429, 2392429, 2392429, 2392429, 2392429, 2421809, 2421809, 1992286, 2421809, 2421809, 2450031, 2984573, 2127498, 2229916, 2229916, 2127498, 2984573, 2984573, 2984573, 2984573, 4769888, 3165694, 3223799, 2435872, 2201411]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171801, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767890, 101767890, 101767890, 101767890, 74496078, 115463910, 112196064, 156304305, 169722927],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 3031585, 3885533, 2638211, 2638211, 2638211, 2638211, 3885533, 3885533, 3885533, 3885533, 5376377, 3395109, 3506743, 2465547, 2242129]⟩]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 113978987132488481 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 113978987132488481 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 113978987132488481 ≤ 116353842672930316 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327325,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8685406607,150139035,706197529],
![0,32542130522,7315179197,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,417262243601,0,1992257492],
![3491344688470,0,58637477778,0],
![0,0,0,196482865],
![41655117377370,719160505067,39946441709,0],
![16137207159945,188930597454,21475997534,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829812988539,110216501589,19085207712,458115405]
  | some i => match i.val with
    | 1 => ![440573480003,119980085292,19115221852,406453821]
    | 3 => ![440573480003,119980085292,19115221852,406453821]
    | 4 => ![440573480003,119980085292,19115221852,406453821]
    | 5 => ![1844331466778,110216501589,19085207712,458115405]
    | 7 => ![1867170817226,110288878722,19085207712,449524459]
    | 9 => ![1787827154837,110216501589,20183327198,467770578]
    | 10 => ![2018200542123,110312442844,19085207712,447857242]
    | 12 => ![1902409166195,112557544488,22561527085,442375084]
    | 13 => ![2434602114382,110302954610,19085207712,447857242]
    | 15 => ![1948989084759,110302954610,19085207712,447857242]
    | 16 => ![2303236941779,113017981853,21753186890,387965813]
    | 17 => ![2102605671074,110319886143,19132768824,445847848]
    | 18 => ![2471801787635,116433717197,26477617025,351347303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 100432974, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 3528237, 4151242, 3072797, 3072797, 3072797, 3072797, 4151242, 4151242, 4151242, 4151242, 5681325, 3818318, 3941953, 2569802, 2356380]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 103358207, 100432974, 150111694, 162860960],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 3489512, 4151242, 3037309, 3037309, 3037309, 3037309, 4151242, 4151242, 4151242, 4151242, 5653023, 3818318, 3941953, 2568653, 2356380]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 103949432, 101727616, 149872086, 164080800],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5752175, 3793424, 3887235, 2572643, 2336070]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920450, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 103358207, 100432974, 150567785, 162860960],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 3266504, 4151242, 2847891, 2847891, 2847891, 2847891, 4151242, 4151242, 4151242, 4151242, 5465869, 3818318, 3941953, 2561059, 2356380]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 107576428, 104531812, 150218109, 164661356],[3091062, 3091062, 3091062, 3091062, 3091062, 2989002, 2989002, 2474541, 2989002, 2989002, 3429764, 3793860, 2989002, 2989002, 2989002, 2989002, 3793860, 3793860, 3793860, 3793860, 5609356, 3667337, 3773178, 2566881, 2326404]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 140367370, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 103358207, 100432974, 151825266, 162860960],[2789852, 2789852, 2789852, 2789852, 2789852, 3026020, 3026020, 2789852, 3026020, 3026020, 2765797, 4151242, 2408331, 2408331, 2408331, 2408331, 4151242, 4151242, 4151242, 4151242, 5002987, 3818318, 3941953, 2540123, 2356380]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 103358207, 100432974, 150358775, 162860960],[3006194, 3006194, 3006194, 3006194, 3006194, 3026020, 3026020, 2789852, 3026020, 3026020, 3361002, 4151242, 2932237, 2932237, 2932237, 2932237, 4151242, 4151242, 4151242, 4151242, 5551635, 3818318, 3941953, 2564539, 2356380]⟩,
⟨48940,112990084042,10699794651,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 133960217, 105077057, 152449285, 152449285, 152449285, 152449285, 105077057, 105077057, 105077057, 105077057, 77809584, 106595668, 103578809, 151428559, 165663185],[2521541, 2521541, 2521541, 2521541, 2521541, 2621374, 2621374, 2424931, 2621374, 2621374, 2906471, 3754224, 2529733, 2529733, 2529733, 2529733, 3754224, 3754224, 3754224, 3754224, 5144442, 3701432, 3808994, 2546728, 2309723]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 103415913, 100489047, 150822678, 162913793],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 3151261, 4144013, 2745030, 2745030, 2745030, 2745030, 4144013, 4144013, 4144013, 4144013, 5361275, 3815879, 3939583, 2556815, 2355500]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 142181719, 113535403, 161805512, 161805512, 161805512, 161805512, 113535403, 113535403, 113535403, 113535403, 80434084, 112327824, 109148734, 151937604, 166084496],[2335177, 2335177, 2335177, 2335177, 2335177, 2373953, 2373953, 1955026, 2373953, 2373953, 2725961, 3460183, 2373953, 2373953, 2373953, 2373953, 3460183, 3460183, 3460183, 3460183, 4963221, 3502163, 3612679, 2538252, 2302709]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 103358206, 100432974, 149998878, 162860960],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 3552853, 4151242, 3095356, 3095356, 3095356, 3095356, 4151242, 4151242, 4151242, 4151242, 5699316, 3818318, 3941953, 2570532, 2356380]⟩]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 109565671310928498 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 109565671310928498 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 109565671310928498 ≤ 111940526851370333 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327325,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8685406607,7465318232,706197529],
![0,32542130522,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,417255676329,0,454690242],
![3491344688469,0,61561942792,1610476794],
![43743093049890,0,0,0],
![0,703331618386,64675226739,0],
![16794677047302,204766051408,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829812972559,110216501589,19085207688,458115405]
  | some i => match i.val with
    | 1 => ![440573468959,119980085292,19115221852,406454544]
    | 3 => ![440573468959,119980085292,19115221852,406454544]
    | 4 => ![440573468959,119980085292,19115221852,406454544]
    | 5 => ![1844331450798,110216501589,19085207688,458115405]
    | 7 => ![1867170801247,110288878722,19085207688,449524459]
    | 9 => ![1787827469996,110216501589,20183327174,467770578]
    | 10 => ![2018200526143,110312442844,19085207688,447857489]
    | 12 => ![1902409155151,112557544488,22561523752,442375084]
    | 13 => ![2434602098402,110302954610,19085207688,447857489]
    | 15 => ![1948989068779,110302954610,19085207688,447857489]
    | 16 => ![2258268352097,113747112297,22198487386,380553378]
    | 17 => ![2102605655094,110319886143,19132768800,445847246]
    | 18 => ![2463272930159,116767204783,26448385661,352513823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103880808, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3796230, 2498116, 2242129]⟩,
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103880808, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3796230, 2498116, 2242129]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103880808, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3796230, 2498116, 2242129]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103880808, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 3528237, 4151242, 3072797, 3072797, 3072797, 3072797, 4151242, 4151242, 4151242, 4151242, 5681325, 3793860, 3796230, 2464817, 2242129]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 104075201, 103880808, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 3489512, 4151242, 3037309, 3037309, 3037309, 3037309, 4151242, 4151242, 4151242, 4151242, 5653023, 3789052, 3796230, 2463669, 2242129]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 103936882, 105175450, 156177514, 170942767],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5752175, 3793860, 3750803, 2467658, 2224044]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 104120234, 103880808, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 3266504, 4151242, 2847891, 2847891, 2847891, 2847891, 4151242, 4151242, 4151242, 4151242, 5465869, 3787486, 3796230, 2456075, 2242129]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 108410833, 107979646, 156523536, 171523323],[3091062, 3091062, 3091062, 3091062, 3091062, 2989002, 2989002, 2474541, 2989002, 2989002, 3429764, 3793860, 2989002, 2989002, 2989002, 2989002, 3793860, 3793860, 3793860, 3793860, 5609356, 3638331, 3653320, 2461897, 2217033]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 140367370, 95481129, 159740748, 159740748, 159740748, 159740748, 95481129, 95481129, 95481129, 95481129, 79854900, 104102101, 103880808, 158130693, 169722927],[2789852, 2789852, 2789852, 2789852, 2789852, 3026020, 3026020, 2789852, 3026020, 3026020, 2765797, 4151242, 2408331, 2408331, 2408331, 2408331, 4151242, 4151242, 4151242, 4151242, 5002987, 3788117, 3796230, 2435138, 2242129]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 104102101, 103880808, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3026020, 3026020, 2789852, 3026020, 3026020, 3361002, 4151242, 2932237, 2932237, 2932237, 2932237, 4151242, 4151242, 4151242, 4151242, 5551635, 3788117, 3796230, 2459555, 2242129]⟩,
⟨48940,113719039537,10548163877,0,0,0,0,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 131766945, 106678473, 149953300, 149953300, 149953300, 149953300, 106678473, 106678473, 106678473, 106678473, 77109440, 110684208, 107551636, 157598187, 172412757],[2571258, 2571258, 2571258, 2571258, 2571258, 2571290, 2571290, 2370826, 2571290, 2571290, 2954626, 3698553, 2571290, 2571290, 2571290, 2571290, 3698553, 3698553, 3698553, 3698553, 5192865, 3559300, 3668199, 2444004, 2206293]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 104134459, 103936882, 157128105, 169775760],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 3151261, 4144013, 2745030, 2745030, 2745030, 2745030, 4144013, 4144013, 4144013, 4144013, 5361275, 3786992, 3793860, 2451831, 2241250]⟩,
⟨50132,116738407375,9376989325,0,0,0,0,[163568100, 163568100, 163568100, 163568100, 163568100, 161332127, 161332127, 193007058, 161332127, 161332127, 141765747, 114361214, 161332127, 161332127, 161332127, 161332127, 114361214, 114361214, 114361214, 114361214, 80301295, 115840614, 112562106, 158217275, 172925146],[2344606, 2344606, 2344606, 2344606, 2344606, 2381835, 2381835, 1957602, 2381835, 2381835, 2735094, 3431475, 2381835, 2381835, 2381835, 2381835, 3431475, 3431475, 3431475, 3431475, 4972114, 3384564, 3494018, 2433697, 2200105]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 103936882, 103880808, 156304305, 169722927],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 3552853, 4151242, 3095356, 3095356, 3095356, 3095356, 4151242, 4151242, 4151242, 4151242, 5699316, 3793860, 3796230, 2465547, 2242129]⟩]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 111653872874281381 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 111653872874281381 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 111653872874281381 ≤ 114028728414723216 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![272557954611,64095010069,9165896012,0],
![0,0,0,633456092],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,267168981560,70151725531,1784522340],
![5634206682068,171833305844,0,0],
![0,0,0,0],
![43076230816130,863387644523,35786718488,0],
![17341332898281,0,23687924114,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302723351,111502783733,19932413319,428526657]
  | some i => match i.val with
    | 1 => ![440573235202,120646148750,19162783360,406453821]
    | 3 => ![440573235202,120646148750,19162783360,406453821]
    | 4 => ![440573235202,120646148750,19162783360,406453821]
    | 5 => ![1844331585163,110319886143,19132768671,446731022]
    | 7 => ![1867170935612,110319886143,19132768671,446731022]
    | 9 => ![1699940340593,110319886143,21264054579,477165971]
    | 10 => ![2018200660509,110319886143,19132768671,446731022]
    | 12 => ![1900593834163,112639077012,22620069913,426850895]
    | 13 => ![2267214881102,110319886143,19132768671,446731022]
    | 15 => ![1948989203144,110319886143,19132768671,446731022]
    | 16 => ![2219804678097,114262016023,22604597832,373793484]
    | 17 => ![2102605789459,110319886143,19132768671,446731022]
    | 18 => ![2433626783089,117926424698,26897628969,344547883]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 119449474, 116068829, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3011909, 3885533, 2620725, 2620725, 2620725, 2620725, 3885533, 3885533, 3885533, 3885533, 5358386, 3283538, 3378175, 2377500, 2169861]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 119449474, 116068829, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 2987451, 3885533, 2599618, 2599618, 2599618, 2599618, 3885533, 3885533, 3885533, 3885533, 5333380, 3283538, 3378175, 2376352, 2169861]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 122115492, 101767890, 138969762, 138969762, 138969762, 138969762, 101767891, 101767891, 101767891, 101767891, 72474001, 119449475, 118581910, 161156438, 176724056],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 3208907, 3885533, 2796482, 2796482, 2796482, 2796482, 3885533, 3885533, 3885533, 3885533, 5537313, 3283538, 3307825, 2384760, 2154231]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 119449474, 116068829, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2825719, 3885533, 2460044, 2460044, 2460044, 2460044, 3885533, 3885533, 3885533, 3885533, 5170749, 3283538, 3378175, 2368758, 2169861]⟩,
⟨51784,112611270116,10759442446,0,0,0,0,[126204652, 126204652, 126204652, 126204652, 126204652, 134978685, 134978685, 161479548, 134978685, 134978685, 131902070, 114310275, 150107074, 150107074, 150107074, 150107074, 114310275, 114310275, 114310275, 114310275, 75598110, 122709832, 120180601, 161762387, 177225569],[3094436, 3094436, 3094436, 3094436, 3094436, 2884110, 2884110, 2379380, 2884110, 2884110, 2951659, 3433246, 2568730, 2568730, 2568730, 2568730, 3433246, 3433246, 3433246, 3433246, 5297390, 3192269, 3263071, 2374671, 2148174]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 149783485, 101767890, 170456466, 170456466, 170456466, 170456466, 101767891, 101767890, 101767890, 101767890, 81306284, 119449474, 116068829, 162869537, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2574118, 3885533, 2229916, 2229916, 2229916, 2229916, 3885533, 3885533, 3885533, 3885533, 4911357, 3283538, 3378175, 2356237, 2169861]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 119449474, 116068829, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 2899835, 3885533, 2524006, 2524006, 2524006, 2524006, 3885533, 3885533, 3885533, 3885533, 5245277, 3283538, 3378175, 2372238, 2169861]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 147471120, 114254632, 167824950, 167824950, 167824950, 167824950, 114254632, 114254632, 114254632, 114254632, 80568121, 123662234, 120162360, 162726364, 178023405],[2613783, 2613783, 2613783, 2613783, 2613783, 2525616, 2525616, 2321484, 2525616, 2525616, 2612618, 3435180, 2273730, 2273730, 2273730, 2273730, 3435180, 3435180, 3435180, 3435180, 4955251, 3165608, 3263582, 2358621, 2138540]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 141754911, 101767890, 161319796, 161319796, 161319796, 161319796, 101767890, 101767890, 101767890, 101767890, 78743372, 119449474, 116068829, 162372438, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2735332, 3885533, 2382040, 2382040, 2382040, 2382040, 3885533, 3885533, 3885533, 3885533, 5079861, 3283538, 3378175, 2364514, 2169861]⟩,
⟨50132,117897349144,9124214378,0,0,0,0,[161599520, 161599520, 161599520, 161599520, 161599520, 164564801, 164564801, 170456466, 164564801, 164564801, 157899979, 129133696, 179693191, 179693191, 179693191, 179693191, 129133696, 129133696, 129133696, 129133696, 83897262, 128870973, 125223682, 163372080, 178557832],[2377383, 2377383, 2377383, 2377383, 2377383, 2328011, 2328011, 2229916, 2328011, 2328011, 2438980, 3012441, 2118376, 2118376, 2118376, 2118376, 3012441, 3012441, 3012441, 3012441, 4757288, 3019796, 3121897, 2347870, 2132086]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 131448915, 104547549, 149591375, 149591375, 149591375, 149591375, 104547549, 104547549, 104547549, 104547549, 75453452, 120387272, 116980085, 161734329, 176288316],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 2961609, 3772631, 2577316, 2577316, 2577316, 2577316, 3772631, 3772631, 3772631, 3772631, 5307394, 3257286, 3352666, 2375138, 2159492]⟩]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 117065730736240818 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 117065730736240818 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 117065730736240818 ≤ 119512417007524017 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5555704583,7417756723,707323748],
![0,35575891291,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163045605125,314866937180,0,1649047639],
![4904546064762,146540060433,74101131203,0],
![44066497107542,0,0,0],
![0,863946348508,57273376220,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302723351,111502783733,19932413319,428529910]
  | some i => match i.val with
    | 1 => ![440573235202,119769339691,19162783360,406453821]
    | 3 => ![440573235202,119769339691,19162783360,406453821]
    | 4 => ![440573235202,119769339691,19162783360,406453821]
    | 5 => ![1844331585163,110319886143,19132768670,446731349]
    | 7 => ![1867170935612,110319886143,19132768670,446731349]
    | 9 => ![1699940340593,110319886143,20302204575,490852448]
    | 10 => ![2018200660509,110319886143,19132768670,446731349]
    | 12 => ![1900070760369,112660929044,22123261239,426945342]
    | 13 => ![2434545276781,110319886143,19132768670,446731349]
    | 15 => ![1948989203144,110319886143,19132768670,446731349]
    | 16 => ![2305783308017,113052293873,21753197307,387965813]
    | 17 => ![2102605789459,110319886143,19132768670,446731349]
    | 18 => ![2449380162993,117310447066,26724312024,342393374]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 118664039, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3305526, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 118664039, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3305526, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 118664039, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3305526, 2410798, 2169861]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 115439622, 118664039, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3383899, 4151242, 2952675, 2952675, 2952675, 2952675, 4151242, 4151242, 4151242, 4151242, 5681325, 3395789, 3305526, 2377500, 2169861]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 118664039, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 3352716, 4151242, 2924841, 2924841, 2924841, 2924841, 4151242, 4151242, 4151242, 4151242, 5653023, 3387973, 3305526, 2376352, 2169861]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 113674484, 118664039, 161156438, 176724056],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5876355, 3455348, 3305526, 2384760, 2154231]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 118664039, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3146507, 4151242, 2740787, 2740787, 2740787, 2740787, 4151242, 4151242, 4151242, 4151242, 5465869, 3336288, 3305526, 2368758, 2169861]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 116121015, 121955116, 161760807, 177224262],[3095409, 3095409, 3095409, 3095409, 3095409, 2884747, 2884747, 2379959, 2884747, 2884747, 3307796, 3793860, 2884747, 2884747, 2884747, 2884747, 3793860, 3793860, 3793860, 3793860, 5612254, 3376714, 3213396, 2374697, 2148190]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 118664039, 118664039, 163374854, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2671743, 4151242, 2327163, 2327163, 2327163, 2327163, 4151242, 4151242, 4151242, 4151242, 5003048, 3305526, 3305526, 2347824, 2169861]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 118664039, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 3241005, 4151242, 2825132, 2825132, 2825132, 2825132, 4151242, 4151242, 4151242, 4151242, 5551635, 3359974, 3305526, 2372238, 2169861]⟩,
⟨48940,113024387829,10692659085,0,0,0,0,[153110343, 153110343, 153110343, 153110343, 153110343, 146945236, 146945236, 158743758, 146945236, 146945236, 138370971, 104906014, 157468808, 157468808, 157468808, 157468808, 104906014, 104906014, 104906014, 104906014, 77849230, 121080727, 121753801, 162986008, 178238300],[2518726, 2518726, 2518726, 2518726, 2518726, 2621374, 2621374, 2424931, 2621374, 2621374, 2809629, 3760170, 2446159, 2446159, 2446159, 2446159, 3760170, 3760170, 3760170, 3760170, 5141700, 3237874, 3219032, 2354298, 2135945]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 118596947, 118664039, 162372438, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 3031264, 4151242, 2637925, 2637925, 2637925, 2637925, 4151242, 4151242, 4151242, 4151242, 5361275, 3307404, 3305526, 2364514, 2169861]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 122836155, 127614558, 163419653, 178597206],[2359966, 2359966, 2359966, 2359966, 2359966, 2313453, 2313453, 1933287, 2313453, 2313453, 2655857, 3397201, 2313453, 2313453, 2313453, 2313453, 3397201, 3397201, 3397201, 3397201, 4987074, 3188733, 3054968, 2347078, 2131611]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 116013832, 119575295, 161734329, 176288316],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 4033760, 2895432, 2895432, 2895432, 2895432, 4033760, 4033760, 4033760, 4033760, 5623119, 3379715, 3280016, 2375138, 2159492]⟩]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 114712940671619264 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 114712940671619264 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 114712940671619264 ≤ 117159626942902463 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327325,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360444920458,3527890788,2559201095,0],
![0,60663060537,6654256426,632329873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,266854851404,70151725531,1785200944],
![5634206682069,172147436000,0,0],
![0,0,0,0],
![43076230816130,863387644523,36203340693,0],
![17341332898281,0,23271301909,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829813106923,110216501589,19085207162,458115405]
  | some i => match i.val with
    | 1 => ![440573235201,120856894350,19115221852,406453821]
    | 3 => ![440573235201,120856894350,19115221852,406453821]
    | 4 => ![440573235201,120856894350,19115221852,406453821]
    | 5 => ![1844331585162,110216501589,19085207162,458115405]
    | 7 => ![1867170935611,110288878722,19085207162,449524459]
    | 9 => ![1787827273221,110216501589,20183326648,467770578]
    | 10 => ![2018200660508,110312442844,19085207162,447854384]
    | 12 => ![1903342345360,112518566065,22550249847,442206768]
    | 13 => ![2434601901626,110302954610,19085207162,447854384]
    | 15 => ![1948989203143,110302954610,19085207162,447854384]
    | 16 => ![2303236696976,112924477576,21753197408,387965813]
    | 17 => ![2102605789458,110319886143,19132769174,445847806]
    | 18 => ![2436271017552,117823040143,26694408862,356207013]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171801, 126171801, 139271728, 126171801, 126171801, 129157959, 101767891, 146984224, 146984224, 146984224, 146984224, 101767891, 101767891, 101767891, 101767891, 74722124, 119449474, 116068829, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 3011909, 3885533, 2620725, 2620725, 2620725, 2620725, 3885533, 3885533, 3885533, 3885533, 5358386, 3283538, 3378175, 2377500, 2169861]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281, 123985281, 123985281, 123985280, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 119449474, 116068829, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 2987451, 3885533, 2599618, 2599618, 2599618, 2599618, 3885533, 3885533, 3885533, 3885533, 5333380, 3283538, 3378175, 2376352, 2169861]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767890, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 119449474, 117363471, 161421846, 176649550],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 3088910, 3885533, 2689378, 2689378, 2689378, 2689378, 3885533, 3885533, 3885533, 3885533, 5428405, 3283538, 3341933, 2380341, 2155130]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 119449474, 116068829, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2825719, 3885533, 2460044, 2460044, 2460044, 2460044, 3885533, 3885533, 3885533, 3885533, 5170749, 3283538, 3378175, 2368758, 2169861]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 122685755, 120154359, 161770687, 177232439],[3089327, 3089327, 3089327, 3089327, 3089327, 2987865, 2987865, 2473509, 2987865, 2987865, 2948716, 3436029, 2566190, 2566190, 2566190, 2566190, 3436029, 3436029, 3436029, 3436029, 5294430, 3192943, 3263806, 2374533, 2148091]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 157947545, 101767890, 179747323, 179747323, 170456466, 170456466, 101767890, 101767890, 101767890, 101767890, 83912446, 119449474, 116068829, 163375025, 175429710],[2789852, 2789852, 2789852, 2789852, 2789852, 3026020, 3026020, 2789852, 3026020, 3026020, 2438188, 3885533, 2117722, 2117722, 2229916, 2229916, 3885533, 3885533, 3885533, 3885533, 4756385, 3283538, 3378175, 2347821, 2169861]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 119449474, 116068829, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3026020, 3026020, 2789852, 3026020, 3026020, 2899835, 3885533, 2524006, 2524006, 2524006, 2524006, 3885533, 3885533, 3885533, 3885533, 5245277, 3283538, 3378175, 2372238, 2169861]⟩,
⟨48940,112896602201,10719239904,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 151540392, 111363819, 172455861, 172455861, 172455861, 170456466, 111363819, 111363819, 111363819, 111363819, 81867130, 122686936, 119214664, 162978318, 178231935],[2521541, 2521541, 2521541, 2521541, 2521541, 2621374, 2621374, 2424931, 2621374, 2621374, 2544866, 3535675, 2205772, 2205772, 2205772, 2229916, 3535675, 3535675, 3535675, 3535675, 4878007, 3192910, 3290112, 2354426, 2136022]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 119507181, 116124902, 162372438, 175482544],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 2735332, 3878303, 2382040, 2382040, 2382040, 2382040, 3878303, 3878303, 3878303, 3878303, 5079861, 3281923, 3376605, 2364514, 2169223]⟩,
⟨50132,117793989395,9146758008,0,0,0,0,[161775087, 161775087, 161775087, 161775087, 161775087, 159833370, 159833370, 191214045, 159833370, 159833370, 158028934, 129133696, 179839945, 179839945, 179839945, 179839945, 129133696, 129133696, 129133696, 129133696, 83938428, 128682113, 125040166, 163380065, 178564441],[2374460, 2374460, 2374460, 2374460, 2374460, 2406789, 2406789, 1979254, 2406789, 2406789, 2436832, 3012441, 2116604, 2116604, 2116604, 2116604, 3012441, 3012441, 3012441, 3012441, 4754840, 3025083, 3127034, 2347737, 2132007]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171801, 126171802, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767891, 101767890, 101767890, 101767890, 74496078, 119449474, 116068829, 161548638, 175429710],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 3031585, 3885533, 2638211, 2638211, 2638211, 2638211, 3885533, 3885533, 3885533, 3885533, 5376377, 3283538, 3378175, 2378230, 2169861]⟩]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 115977128171354858 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 115977128171354858 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 115977128171354858 ≤ 118351983711796693 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327326,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41227537128,0,706197529],
![0,0,7465318231,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,314552807025,71688866045,454690242],
![4904546064763,147144337408,0,1183234052],
![966684875869,0,2833957779,0],
![43099812231674,645719529692,56851683599,0],
![17341332898281,217936671999,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829813106923,110216501589,19085207162,458118948]
  | some i => match i.val with
    | 1 => ![440573235201,119980085292,19115221852,406454544]
    | 3 => ![440573235201,119980085292,19115221852,406454544]
    | 4 => ![440573235201,119980085292,19115221852,406454544]
    | 5 => ![1844331585162,110216501589,19085207162,458115405]
    | 7 => ![1867170935611,110288878722,19085207162,449524459]
    | 9 => ![1787827273221,110216501589,20183326648,472325644]
    | 10 => ![2018200660508,110312442844,19085207162,447854318]
    | 12 => ![1902409321488,112557544488,21436152452,442375084]
    | 13 => ![2434601901626,110302954610,19085207162,447854318]
    | 15 => ![1948989203143,110302954610,19085207162,447854318]
    | 16 => ![2303236696976,113017981853,21753197356,387965813]
    | 17 => ![2102605789458,110319886143,19132769174,445847331]
    | 18 => ![2470259660355,116494011506,26494592266,351558253]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 119161199, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3291608, 2410798, 2169861]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 119161199, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3291608, 2410798, 2169861]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 119161199, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3291608, 2410798, 2169861]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 115439622, 119071932, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 3528237, 4151242, 3072797, 3072797, 3072797, 3072797, 4151242, 4151242, 4151242, 4151242, 5681325, 3395789, 3294107, 2377500, 2169861]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 119161199, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 3489512, 4151242, 3037309, 3037309, 3037309, 3037309, 4151242, 4151242, 4151242, 4151242, 5653023, 3387973, 3291608, 2376352, 2169861]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 114748876, 119071932, 161421846, 176649550],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5752175, 3417999, 3294107, 2380341, 2155130]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 119161199, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 3266504, 4151242, 2847891, 2847891, 2847891, 2847891, 4151242, 4151242, 4151242, 4151242, 5465869, 3336288, 3291608, 2368758, 2169861]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 116149603, 121933250, 161767869, 177230107],[3091062, 3091062, 3091062, 3091062, 3091062, 2989002, 2989002, 2474541, 2989002, 2989002, 3429764, 3793860, 2989002, 2989002, 2989002, 2989002, 3793860, 3793860, 3793860, 3793860, 5609356, 3375914, 3214008, 2374580, 2148120]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 139271728, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 119193469, 119161199, 163375025, 175429710],[2789852, 2789852, 2789852, 2789852, 2789852, 3026020, 3026020, 2789852, 3026020, 3026020, 2789852, 4151242, 2408331, 2408331, 2408331, 2408331, 4151242, 4151242, 4151242, 4151242, 5002987, 3290705, 3291608, 2347821, 2169861]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 119161199, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3026020, 3026020, 2789852, 3026020, 3026020, 3361002, 4151242, 2932237, 2932237, 2932237, 2932237, 4151242, 4151242, 4151242, 4151242, 5551635, 3359974, 3291608, 2372238, 2169861]⟩,
⟨48940,112990084042,10699794651,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 133960217, 105077057, 152449285, 152449285, 152449285, 152449285, 105077057, 105077057, 105077057, 105077057, 77809584, 121049599, 122307034, 162978318, 178231935],[2521541, 2521541, 2521541, 2521541, 2521541, 2621374, 2621374, 2424931, 2621374, 2621374, 2906471, 3754224, 2529733, 2529733, 2529733, 2529733, 3754224, 3754224, 3754224, 3754224, 5144442, 3238745, 3203545, 2354426, 2136022]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 118596947, 119217272, 162372438, 175482544],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 3151261, 4144013, 2745030, 2745030, 2745030, 2745030, 4144013, 4144013, 4144013, 4144013, 5361275, 3307404, 3290039, 2364514, 2169223]⟩,
⟨50132,116465279648,9436560779,0,0,0,0,[164032035, 164032035, 164032035, 164032035, 164032035, 161719924, 161719924, 193344177, 161719924, 161719924, 142106512, 113684709, 161719924, 161719924, 161719924, 161719924, 113684709, 113684709, 113684709, 113684709, 80410076, 123091402, 127896960, 163482707, 178649392],[2336882, 2336882, 2336882, 2336882, 2336882, 2375378, 2375378, 1953531, 2375378, 2375378, 2727612, 3454993, 2375378, 2375378, 2375378, 2375378, 3454993, 3454993, 3454993, 3454993, 4964649, 3181587, 3047062, 2346028, 2130981]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171802, 126171801, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 115262139, 119071932, 161548638, 175429710],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 3552853, 4151242, 3095356, 3095356, 3095356, 3095356, 4151242, 4151242, 4151242, 4151242, 5699316, 3400757, 3294107, 2378230, 2169861]⟩]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 113570379257480833 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 113570379257480833 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 113570379257480833 ≤ 115945234797922668 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![818098972924,0,0,247888745],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366744802578,13381593477,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41303554452,0,686912882],
![0,0,7417756724,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,460260492347,72734016999,1687309190],
![4904546064762,0,0,0],
![44066497107542,0,0,0],
![0,865092853775,35178405131,0],
![17341332898281,0,23462085292,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1740650148402,110319886143,19132768670,496233515]
  | some i => match i.val with
    | 1 => ![440573235202,119769339691,19162783360,406457132]
    | 3 => ![440573235202,119769339691,19162783360,406457132]
    | 4 => ![440573235202,119769339691,19162783360,406457132]
    | 5 => ![1844331567272,110319886143,19132768670,472390618]
    | 7 => ![1867170917721,110319886143,19132768670,467142278]
    | 9 => ![1864421797970,110319886143,19296151573,467770578]
    | 10 => ![2018200642617,110491844723,19132768670,467142278]
    | 12 => ![1903237302536,112660929044,21923953525,458844480]
    | 13 => ![2434545258889,110319886143,19132768670,467142278]
    | 15 => ![1948989185253,110319886143,19132768670,467142278]
    | 16 => ![2327568681725,113311334786,21537785736,399832239]
    | 17 => ![2102605771568,110319886143,19132768670,467142278]
    | 18 => ![2486877306621,115844224231,25719773695,359761642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 117052263, 159592557, 175429710],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3350645, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117052263, 159592557, 175429710],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3350645, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 117052263, 159592557, 175429710],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3350645, 2410798, 2169861]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139618808, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 114503277, 117052263, 161361176, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3191809, 3191809, 2782232, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5780562, 3426537, 3350645, 2381351, 2169861]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 123993959, 123993959, 139618808, 123993959, 123993959, 108955956, 95481128, 123993959, 123993959, 123993959, 123993959, 95481128, 95481129, 95481129, 95481129, 69827629, 114782482, 117052263, 161430148, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3156322, 3156322, 2782232, 3156322, 3156322, 3619380, 4151242, 3156322, 3156322, 3156322, 3156322, 4151242, 4151242, 4151242, 4151242, 5748290, 3416830, 3350645, 2380203, 2169861]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140811101, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 114748876, 117052263, 161421846, 175611203],[3161675, 3161675, 3161675, 3161675, 3161675, 3160593, 3160593, 2756054, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5752175, 3417999, 3350645, 2380341, 2167669]⟩,
⟨58946,110464553040,16443468392,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 116322208, 95481128, 132376894, 132376894, 132376894, 132376894, 95481128, 95481128, 95481128, 95481128, 72179112, 116628774, 117052263, 161886239, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3371082, 4151242, 2941234, 2941234, 2941234, 2941234, 4151242, 4151242, 4151242, 4151242, 5560784, 3362500, 3350645, 2372609, 2169861]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126380193, 126380193, 126380193, 126380193, 126380193, 125995835, 125995835, 150733062, 125995835, 125995835, 110715045, 103936882, 125995835, 125995835, 125995835, 125995835, 103936882, 103936882, 103936882, 103936882, 70389172, 115223384, 120343340, 161539064, 177040736],[3089522, 3089522, 3089522, 3089522, 3089522, 3100282, 3100282, 2558308, 3100282, 3100282, 3558228, 3793860, 3100282, 3100282, 3100282, 3100282, 3793860, 3793860, 3793860, 3793860, 5703245, 3401842, 3258516, 2378389, 2150406]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 123993959, 123993959, 139618808, 123993959, 123993959, 136628810, 95481128, 155486195, 155486195, 155486195, 155486195, 95481128, 95481128, 95481128, 95481128, 78661463, 117052263, 117052263, 163143548, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3156322, 3156322, 2782232, 3156322, 3156322, 2847880, 4151242, 2479169, 2479169, 2479169, 2479169, 4151242, 4151242, 4151242, 4151242, 5085526, 3350645, 3350645, 2351675, 2169861]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 123993959, 123993959, 139618808, 123993959, 123993959, 112946518, 95481128, 128535294, 128535294, 128535294, 128535294, 95481128, 95481128, 95481129, 95481128, 71101511, 115782684, 117052263, 161677229, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3156322, 3156322, 2782232, 3156322, 3156322, 3480655, 4151242, 3029193, 3029193, 3029193, 3029193, 4151242, 4151242, 4151242, 4151242, 5646550, 3386185, 3350645, 2376089, 2169861]⟩,
⟨48940,113283366587,10638788651,0,0,0,0,[154556956, 154556956, 154556956, 154556956, 154556956, 145487949, 145487949, 157169463, 145487949, 145487949, 131411179, 104130192, 149548431, 149548431, 149548431, 149548431, 104130192, 104130192, 104130192, 104130192, 76995871, 120410703, 119887687, 162820491, 178101310],[2494640, 2494640, 2494640, 2494640, 2494640, 2653370, 2653370, 2451143, 2653370, 2653370, 2962437, 3787140, 2578031, 2578031, 2578031, 2578031, 3787140, 3787140, 3787140, 3787140, 5200719, 3256630, 3271271, 2357054, 2137599]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 123993959, 123993959, 139618808, 123993959, 123993959, 120438950, 95481129, 137061825, 137061825, 137061825, 137061825, 95481129, 95481129, 95481129, 95481129, 73493274, 117052263, 117052263, 162141132, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3156322, 3156322, 2782232, 3156322, 3156322, 3255839, 4151242, 2838373, 2838373, 2838373, 2838373, 4151242, 4151242, 4151242, 4151242, 5456190, 3350645, 3350645, 2368365, 2169861]⟩,
⟨50132,115815648285,9578250843,0,0,0,0,[165135500, 165135500, 165135500, 165135500, 165135500, 158390900, 158390900, 187689925, 158390900, 158390900, 139181232, 111819638, 158390900, 158390900, 158390900, 158390900, 111819638, 111819638, 111819638, 111819638, 79476257, 122358204, 124818469, 163301584, 178499486],[2318509, 2318509, 2318509, 2318509, 2318509, 2430806, 2430806, 2021810, 2430806, 2430806, 2791839, 3519829, 2430806, 2430806, 2430806, 2430806, 3519829, 3519829, 3519829, 3519829, 5029174, 3202112, 3133240, 2349044, 2132791]⟩,
⟨45067,110292635720,10750848825,0,0,0,0,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139618808, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 113235806, 117052263, 161048071, 175429710],[3391748, 3391748, 3391748, 3391748, 3391748, 3352909, 3352909, 2782232, 3352909, 3352909, 3842540, 4151242, 3352909, 3352909, 3352909, 3352909, 4151242, 4151242, 4151242, 4151242, 5927059, 3470598, 3350645, 2386564, 2169861]⟩]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 113405491081792171 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 113405491081792171 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 113405491081792171 ≤ 115751745613217536 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985781096256,11838728830,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![674850205449,3170909613,2239247392,521472392],
![0,79170253605,9244406686,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141502,426450066990,0,485796641],
![6101699898752,0,75037468764,1052158221],
![0,0,0,124516714],
![42442277363392,857874914103,53087202272,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398777172,133130302537,20976297960,428403736]
  | some i => match i.val with
    | 1 => ![440573275634,123385315426,18346722392,406453761]
    | 3 => ![415824746646,123385315426,18346722392,430989331]
    | 4 => ![415824746646,123385315426,18346722392,430989331]
    | 5 => ![1397962934262,111853507055,18316707703,501999811]
    | 7 => ![1410503185401,111853507055,18316707703,501999811]
    | 9 => ![1293878518676,111857424778,18333322989,522375996]
    | 10 => ![1529883263525,112034709371,19085207698,480491914]
    | 12 => ![1326248393762,112014088435,20136411521,509581921]
    | 13 => ![1820891265167,111853507055,18316707703,501999811]
    | 15 => ![1461524159116,111853507055,18316707703,501999811]
    | 16 => ![1514438229460,114153006333,20542290476,443418061]
    | 17 => ![1577940539123,111853507055,18316707703,501999811]
    | 18 => ![1654478230996,114543897998,23358223530,403107223]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 125498240, 94994938, 142819394, 142819394, 142819394, 142819394, 94994938, 94994938, 94994938, 94994938, 67388104, 127199363, 123599381, 159667295, 175429710],[5497168, 5497168, 5497168, 5497168, 5497168, 3744329, 3744329, 2912984, 3744329, 3744329, 3114211, 4171791, 2711961, 2711961, 2711961, 2711961, 4171791, 4171791, 4171791, 4171791, 5969679, 3066590, 3167367, 2409554, 2169861]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002778, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,111825888651,12563675157,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 127199362, 123599381, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 3066591, 3167367, 2385142, 2169861]⟩,
⟨49888,111825888651,10470593963,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168382, 170463967, 170463967, 170456466, 170463967, 107168382, 107168382, 107168382, 107168383, 75142637, 127199362, 123599381, 161171355, 175429710],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 2574008, 3681522, 2229826, 2229826, 2229916, 2229826, 3681522, 3681522, 3681522, 3681522, 5328891, 3066591, 3167367, 2384512, 2169861]⟩,
⟨53272,111829805434,13597127793,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 127204870, 123618970, 160819163, 175448167],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 2683802, 3679445, 2337570, 2337570, 2337570, 2337570, 3679445, 3679445, 3679445, 3679445, 5469437, 3066436, 3166819, 2390376, 2169638]⟩,
⟨58946,112007047489,16102101037,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2149809, 2229916, 2149809, 2149809, 3585446, 3585446, 3585446, 3585446, 5200341, 3059459, 3142004, 2378509, 2159552]⟩,
⟨51784,111986431501,10898857252,0,0,0,0,[106074363, 106074363, 106074363, 106074363, 106074363, 128329675, 128329675, 146945236, 128329675, 128329675, 145680671, 110271876, 165787386, 165787386, 165787386, 165787386, 110271876, 110271876, 110271876, 110271876, 73830817, 127425110, 125745118, 160916916, 176525815],[3719554, 3719554, 3719554, 3719554, 3719554, 3034949, 3034949, 2621374, 3034949, 3034949, 2649139, 3573634, 2307656, 2307656, 2307656, 2307656, 3573634, 3573634, 3573634, 3573634, 5429325, 3060271, 3107300, 2388748, 2156624]⟩,
⟨46746,111825888651,8422897433,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 123729133, 123729133, 133663588, 123729133, 123729133, 150004538, 107168382, 170456466, 193242650, 193242650, 193242650, 107168382, 107168382, 107168382, 107168383, 81532247, 127199362, 123599381, 162410676, 175429710],[2912984, 2912984, 2912984, 2912984, 2912984, 3163735, 3163735, 2912984, 3163735, 3163735, 2570437, 3681522, 2229916, 1954757, 1954757, 1954757, 3681522, 3681522, 3681522, 3681522, 4897921, 3066591, 3167367, 2363877, 2169861]⟩,
⟨49416,111825888651,10306061035,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 150004538, 107168382, 173295900, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2570437, 3681522, 2195628, 2195628, 2195628, 2195628, 3681522, 3681522, 3681522, 3681522, 5273951, 3066591, 3167367, 2381946, 2169861]⟩,
⟨48940,114124836182,10463753704,0,0,0,0,[121125925, 121125925, 121125925, 121125925, 121125925, 138765395, 138765395, 149907141, 138765395, 138765395, 154859348, 115173299, 176232895, 176232895, 176232895, 176232895, 115173299, 115173299, 115173299, 115173299, 76760870, 129900050, 126223634, 161485225, 176996177],[3236608, 3236608, 3236608, 3236608, 3236608, 2800969, 2800969, 2572059, 2800969, 2800969, 2489606, 3403244, 2160162, 2160162, 2160162, 2160162, 3403244, 3403244, 3403244, 3403244, 5216972, 2995615, 3093905, 2379286, 2150944]⟩,
⟨54848,111825888651,13103679841,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 150004538, 107168382, 170456466, 179757626, 170456466, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2570437, 3681522, 2229916, 2117598, 2229916, 2117598, 3681522, 3681522, 3681522, 3681522, 5148592, 3066591, 3167367, 2376093, 2169861]⟩,
⟨50132,114515634055,9861794880,0,0,0,0,[132326452, 132326452, 132326452, 132326452, 132326452, 146548147, 146548147, 170456466, 146548147, 146548147, 161689604, 122389716, 184005857, 184005857, 184005857, 184005857, 122389716, 122389716, 122389716, 122389716, 78941250, 130224409, 129543513, 161908129, 177346193],[2942342, 2942342, 2942342, 2942342, 2942342, 2630093, 2630093, 2229916, 2630093, 2630093, 2375883, 3201230, 2066298, 2066298, 2066298, 2066298, 3201230, 3201230, 3201230, 3201230, 5066175, 2988494, 3003444, 2372245, 2146718]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 157247331, 116625275, 170456466, 178950466, 178950466, 178950466, 116625275, 116625275, 116625275, 116625275, 77523171, 130389916, 126699636, 161633080, 177118549],[3126988, 3126988, 3126988, 3126988, 3126988, 2741088, 2741088, 2523003, 2741088, 2741088, 2449846, 3362598, 2229916, 2127345, 2127345, 2127345, 3362598, 3362598, 3362598, 3362598, 5164251, 2984860, 3080580, 2376824, 2149467]⟩]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 119148494505573353 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 119148494505573353 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 119148494505573353 ≤ 121678170589904342 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985781096256,13048278077,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41347803592,8233817692,616623375],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2002867436788,311540027707,0,2006314536],
![3491344688469,105722215895,58637477778,0],
![0,0,0,182425820],
![41655117377370,720635160687,39151626817,0],
![16137207159945,187455941834,22270812426,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398621880,133130302537,20976297960,428403445]
  | some i => match i.val with
    | 1 => ![440573157250,123385315426,18346722392,406453761]
    | 3 => ![415824991450,123385315426,18346722392,430989331]
    | 4 => ![415824991450,123385315426,18346722392,430989331]
    | 5 => ![1397962815879,110608952405,18316708253,537431397]
    | 7 => ![1410503067017,110608952405,18316708253,537431397]
    | 9 => ![1293878400293,110647875531,18333323539,536729085]
    | 10 => ![1529883476281,110825160124,19085207348,528252827]
    | 12 => ![1322676062328,111233023098,20136381938,510943452]
    | 13 => ![1820891146784,110608952405,18316708253,537431397]
    | 15 => ![1461524040733,110608952405,18316708253,537431397]
    | 16 => ![1661632275306,111373922505,19085017403,504966407]
    | 17 => ![1577940751879,110643957808,18316708253,537431397]
    | 18 => ![1660595143448,113500510363,23358212964,424901266]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 92583405, 95481128, 105361683, 105361683, 105361683, 105361683, 95481128, 95481128, 95481128, 95481128, 60738826, 103358206, 100432974, 148117535, 162860960],[5497168, 5497168, 5497168, 5497168, 5497168, 3744329, 3744329, 2912984, 3744329, 3744329, 4291125, 4151242, 3744329, 3744329, 3744329, 3744329, 4151242, 4151242, 4151242, 4151242, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 91376334, 95481128, 103988013, 103988013, 103988013, 103988013, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 4352080, 4151242, 3792083, 3792083, 3792083, 3792083, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 91376334, 95481128, 103988013, 103988013, 103988013, 103988013, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 4352080, 4151242, 3792083, 3792083, 3792083, 3792083, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,110581632622,12839693883,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726253, 133663588, 122726253, 122726253, 116263615, 95481128, 132310214, 132310214, 132310214, 132310214, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 3372722, 4151242, 2942698, 2942698, 2942698, 2942698, 4151242, 4151242, 4151242, 4151242, 5887095, 3818318, 3941953, 2577444, 2356380]⟩,
⟨49888,110581632622,10740159715,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 122726253, 122726253, 133663588, 122726253, 122726253, 116875241, 95481128, 133006257, 133006257, 133006257, 133006257, 95481128, 95481128, 95481128, 95481128, 68493359, 103358207, 100432974, 149621595, 162860960],[3485292, 3485292, 3485292, 3485292, 3485292, 3191809, 3191809, 2912984, 3191809, 3191809, 3355601, 4151242, 2927416, 2927416, 2927416, 2927416, 4151242, 4151242, 4151242, 4151242, 5869376, 3818318, 3941953, 2576813, 2356380]⟩,
⟨53272,110620546409,13852055203,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 111187050, 95540882, 126532986, 126532986, 126532986, 126532986, 95540882, 95540882, 95540882, 95540882, 66677553, 103378366, 100452563, 149269403, 162879417],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3541820, 4148717, 3085245, 3085245, 3085245, 3085245, 4148717, 4148717, 4148717, 4148717, 6034162, 3817466, 3941125, 2582677, 2356073]⟩,
⟨58946,110797788464,16369720512,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 122697843, 96262062, 139632488, 139632488, 139632488, 139632488, 96262062, 96262062, 96262062, 96262062, 70352072, 104290628, 101339006, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3192605, 4118236, 2781932, 2781932, 2781932, 2781932, 4118236, 4118236, 4118236, 4118236, 5706197, 3781563, 3903659, 2570811, 2342166]⟩,
⟨51784,111205553574,11073087752,0,0,0,0,[105788652, 105788652, 105788652, 105788652, 105788652, 128131397, 128131397, 146945236, 128131397, 128131397, 112591605, 97735247, 128131397, 128131397, 128131397, 128131397, 97735247, 97735247, 97735247, 97735247, 67125920, 105142089, 102578712, 149356368, 163948136],[3729486, 3729486, 3729486, 3729486, 3729486, 3040499, 3040499, 2621374, 3040499, 3040499, 3492993, 4055972, 3040499, 3040499, 3040499, 3040499, 4055972, 4055972, 4055972, 4055972, 5993472, 3751963, 3851263, 2581229, 2338279]⟩,
⟨46746,110581632622,8691146886,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 122726253, 122726253, 133663588, 122726253, 122726253, 136891323, 95481128, 155784940, 155784940, 155784940, 155784940, 95481128, 95481128, 95481128, 95481128, 74882969, 103358207, 100432974, 150860916, 162860960],[2912984, 2912984, 2912984, 2912984, 2912984, 3191809, 3191809, 2912984, 3191809, 3191809, 2842116, 4151242, 2474195, 2474195, 2474195, 2474195, 4151242, 4151242, 4151242, 4151242, 5346850, 3818318, 3941953, 2556179, 2356380]⟩,
⟨49416,110581632622,10574072664,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122726253, 122726253, 133663588, 122726253, 122726253, 119363717, 95481128, 135838190, 135838190, 135838190, 135838190, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3191809, 3191809, 2912984, 3191809, 3191809, 3285939, 4151242, 2865239, 2865239, 2865239, 2865239, 4151242, 4151242, 4151242, 4151242, 5797286, 3818318, 3941953, 2574248, 2356380]⟩,
⟨48940,111346419174,11041695052,0,0,0,0,[132898641, 132898641, 132898641, 132898641, 132898641, 128919170, 128919170, 139270344, 128919170, 128919170, 129123699, 98244170, 146945236, 146945236, 146945236, 146945236, 98244170, 98244170, 98244170, 98244170, 72403359, 104290398, 101338783, 150379974, 163714432],[2929779, 2929779, 2929779, 2929779, 2929779, 3018447, 3018447, 2789883, 3018447, 3018447, 3012721, 4034463, 2621374, 2621374, 2621374, 2621374, 4034463, 4034463, 4034463, 4034463, 5542936, 3781571, 3903669, 2564186, 2342170]⟩,
⟨54848,110616629626,13373076425,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 125041764, 95481128, 142299915, 142299915, 142299915, 142299915, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3126990, 4151242, 2723366, 2723366, 2723366, 2723366, 4151242, 4151242, 4151242, 4151242, 5646645, 3818318, 3941953, 2568394, 2356380]⟩,
⟨50132,113472496773,10089311894,0,0,0,0,[132815680, 132815680, 132815680, 132815680, 132815680, 146887662, 146887662, 170456466, 146887662, 146887662, 129073108, 105300116, 146887662, 146887662, 146887662, 146887662, 105300116, 105300116, 105300116, 105300116, 72387209, 109475469, 106377107, 150376841, 164792731],[2931600, 2931600, 2931600, 2931600, 2931600, 2622638, 2622638, 2229916, 2622638, 2622638, 3014137, 3746470, 2622638, 2622638, 2622638, 2622638, 3746470, 3746470, 3746470, 3746470, 5544221, 3601320, 3709030, 2564239, 2324216]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 124332497, 104938021, 141492755, 141492755, 141492755, 141492755, 104938021, 104938021, 104938021, 104938021, 70873893, 106548760, 103533229, 150083320, 164549798],[3126988, 3126988, 3126988, 3126988, 3126988, 2741088, 2741088, 2523003, 2741088, 2741088, 3146845, 3759057, 2741088, 2741088, 2741088, 2741088, 3759057, 3759057, 3759057, 3759057, 5664666, 3703063, 3810921, 2569126, 2328261]⟩]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 111118370364486163 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 111118370364486163 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 111118370364486163 ≤ 113648046448817152 := by decide +kernel
end p_26_24_24_0_0_v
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

namespace p_26_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1269436163751,10762195702,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![631606179100,82351868230,2381124474,487602989],
![0,0,9085914097,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1727856034325,426450066990,0,528934790],
![6101699898751,0,75037468764,1133536786],
![0,0,0,0],
![42442277363392,642050360560,28445160708,0],
![17341332898281,215824553544,24642041565,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1220837800164,132203884416,21150433687,457864176]
  | some i => match i.val with
    | 1 => ![440573275634,123311691921,18363337899,406453582]
    | 3 => ![415824746646,123311691921,18363337899,432160014]
    | 4 => ![415824746646,123311691921,18363337899,432160014]
    | 5 => ![1072010452517,112919335171,18333323208,535869212]
    | 7 => ![1190781896324,112919335171,18333323208,535869212]
    | 9 => ![1001774449681,112933957906,18333323208,563974382]
    | 10 => ![1173270579696,113023438827,18712821866,525248008]
    | 12 => ![1001774449681,112919335171,20234568225,563974382]
    | 13 => ![1376317014648,112919335171,18333323208,535869212]
    | 15 => ![1108946409540,112919335171,18333323208,535869212]
    | 16 => ![1109215957056,112933957906,18333323208,535869212]
    | 17 => ![1198202731497,112919335171,18333323208,535869212]
    | 18 => ![1063640081764,113118685799,19208849884,529538156]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123281324212,18357856043,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 109273199, 109273199, 133784840, 109273199, 109273199, 126826202, 96000129, 144330640, 144330640, 144330640, 144330640, 96000129, 96000129, 96000129, 96000129, 67388104, 127199363, 123599381, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 3608352, 3608352, 2910322, 3608352, 3608352, 3077037, 4129307, 2678780, 2678780, 2678780, 2678780, 4129307, 4129307, 4129307, 4129307, 5969679, 3066590, 3167367, 2409554, 2169861]⟩,
⟨66736,123281324212,18357856043,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 107899529, 107899529, 133784840, 107899529, 107899529, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3656105, 3656105, 2910322, 3656105, 3656105, 3110827, 4167924, 2708940, 2708940, 2708940, 2708940, 4167924, 4167924, 4167924, 4167924, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,123281324212,18357856043,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 107899529, 107899529, 133784840, 107899529, 107899529, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199363, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3656105, 3656105, 2910322, 3656105, 3656105, 3110827, 4167924, 2708940, 2708940, 2708940, 2708940, 4167924, 4167924, 4167924, 4167924, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨53888,112891461030,12327294602,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422441, 123422441, 133784840, 123422441, 123422441, 145006297, 107168382, 165019935, 165019935, 165019935, 165019935, 107168382, 107168382, 107168382, 107168382, 73191624, 127199362, 123599381, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2910322, 3172320, 3172320, 2663945, 3681522, 2320433, 2320433, 2320433, 2320433, 3681522, 3681522, 3681522, 3681522, 5480198, 3066591, 3167367, 2390812, 2169861]⟩,
⟨49888,112891461030,10239739691,0,0,0,0,[114470738, 114470738, 114470738, 114470738, 114470738, 123422441, 123422441, 133784840, 123422441, 123422441, 150799194, 107168382, 171612363, 171612363, 170456466, 171612363, 107168382, 107168382, 107168382, 107168382, 75040854, 127199363, 123599381, 161151613, 175429710],[3427668, 3427668, 3427668, 3427668, 3427668, 3172320, 3172320, 2910322, 3172320, 3172320, 2557206, 3681522, 2215958, 2215958, 2229916, 2215958, 3681522, 3681522, 3681522, 3681522, 5335930, 3066590, 3167367, 2384840, 2169861]⟩,
⟨53272,112906080256,13370235169,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841373, 123841373, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199363, 123599381, 160580834, 175429710],[4116578, 4116578, 4116578, 4116578, 4116578, 3160593, 3160593, 2910322, 3160593, 3160593, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5567234, 3066590, 3167367, 2394344, 2169861]⟩,
⟨58946,112995539707,15883339164,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149945107, 108533158, 170456466, 170640395, 170456466, 170456466, 108533158, 108533158, 108533158, 108533158, 74768209, 127345713, 124046795, 161098731, 175851274],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 2571427, 3634078, 2229916, 2227695, 2229916, 2229916, 3634078, 3634078, 3634078, 3634078, 5354786, 3062494, 3154842, 2385721, 2164770]⟩,
⟨51784,112891461030,10696925884,0,0,0,0,[96301307, 96301307, 96301307, 96301307, 96301307, 123422442, 123422442, 147661536, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199362, 125841252, 160580834, 176247657],[4116578, 4116578, 4116578, 4116578, 4116578, 3172320, 3172320, 2609448, 3172320, 3172320, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5567234, 3066591, 3104609, 2394344, 2159983]⟩,
⟨46746,112891461030,8193170431,0,0,0,0,[132306361, 132306361, 132306361, 132306361, 132306361, 123422442, 123422442, 133784840, 123422442, 123422442, 151161141, 107168382, 181910524, 170456466, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 77929574, 127199363, 123599381, 161711906, 175429710],[2942783, 2942783, 2942783, 2942783, 2942783, 3172320, 3172320, 2910322, 3172320, 3172320, 2551180, 3681522, 2091600, 2229916, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5136144, 3066590, 3167367, 2375512, 2169861]⟩,
⟨49416,112891461030,10076537703,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133784840, 123422442, 123422442, 146807789, 107168382, 167070068, 167070068, 167070068, 167070068, 107168382, 107168382, 107168382, 107168382, 73766703, 127199363, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2910322, 3172320, 3172320, 2624392, 3681522, 2286299, 2286299, 2286299, 2286299, 3681522, 3681522, 3681522, 3681522, 5434427, 3066590, 3167367, 2388955, 2169861]⟩,
⟨48940,112906080256,10717268364,0,0,0,0,[106629731, 106629731, 106629731, 106629731, 106629731, 123841373, 123841373, 133784840, 123841373, 123841373, 146820929, 107168383, 167085022, 167085022, 167085022, 167085022, 107168383, 107168383, 107168383, 107168383, 73770898, 127199363, 123599381, 160905294, 175429710],[3700248, 3700248, 3700248, 3700248, 3700248, 3160593, 3160593, 2910322, 3160593, 3160593, 2624104, 3681522, 2286050, 2286050, 2286050, 2286050, 3681522, 3681522, 3681522, 3681522, 5434094, 3066590, 3167367, 2388942, 2169861]⟩,
⟨54848,112891461030,12866293513,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 151161141, 107168382, 170456466, 172024265, 172024265, 170456466, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2910322, 3172320, 3172320, 2551180, 3681522, 2229916, 2210984, 2210984, 2229916, 3681522, 3681522, 3681522, 3681522, 5327939, 3066591, 3167367, 2384467, 2169861]⟩,
⟨50132,113090763825,10172571061,0,0,0,0,[102248492, 102248492, 102248492, 102248492, 102248492, 129133696, 129133696, 140174012, 129133696, 129133696, 144598035, 109452383, 164555325, 164555325, 164555325, 164555325, 109452383, 109452383, 109452383, 109452383, 73061297, 127479613, 124631593, 160767660, 176402284],[3865220, 3865220, 3865220, 3865220, 3865220, 3012441, 3012441, 2770042, 3012441, 3012441, 2672909, 3602123, 2328169, 2328169, 2328169, 2328169, 3602123, 3602123, 3602123, 3602123, 5490571, 3058745, 3138472, 2391233, 2158116]⟩,
⟨65075,132171383093,21144232591,0,0,0,0,[117360035, 117360035, 117360035, 117360035, 117360035, 138223181, 138223181, 154124246, 138223181, 138223181, 152265127, 115255930, 173280623, 173280623, 173280623, 173280623, 115255930, 115255930, 115255930, 115255930, 75508815, 130581036, 126885346, 161242378, 176795184],[3342029, 3342029, 3342029, 3342029, 3342029, 2812874, 2812874, 2501845, 2812874, 2812874, 2532799, 3400931, 2195812, 2195812, 2195812, 2195812, 3400931, 3400931, 3400931, 3400931, 5303566, 2980664, 3075381, 2383329, 2153372]⟩]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 117053826616221637 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 117053826616221637 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 117053826616221637 ≤ 119583502700552626 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691424649600,5464494295,4952720354,0],
![0,76876668923,6530933724,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141502,223173511929,0,452081362],
![6101699898752,203276555063,75037468764,1066964713],
![0,0,0,143425502],
![42442277363392,857874914103,29021085472,0],
![17341332898281,0,24066116801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322497111,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573028003,123385315426,18346722392,406453817]
    | 3 => ![437032656512,123385315426,18346722392,409963737]
    | 4 => ![437032656512,123385315426,18346722392,409963737]
    | 5 => ![1397962934263,100536561657,18316707703,482264553]
    | 7 => ![1410503185402,100536561657,18316707703,477487724]
    | 9 => ![1293878518677,100540479380,18333322989,522375996]
    | 10 => ![1529883263526,100717763973,19085207698,446731391]
    | 12 => ![1386197058965,100806869553,21330224047,486746488]
    | 13 => ![1820891265168,100536561657,18316707703,468239288]
    | 15 => ![1461524159117,100536561657,18316707703,468239288]
    | 16 => ![1569526285588,102038429261,19996779409,426521076]
    | 17 => ![1577940539124,100536561657,18316707703,468239288]
    | 18 => ![1746339072309,103427523469,23491966565,386487530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 127199363, 123599381, 159603249, 175429710],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 3143167, 4208885, 2737806, 2737806, 2737806, 2737806, 4208885, 4208885, 4208885, 4208885, 5999645, 3066590, 3167367, 2410620, 2169861]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 127199363, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 127199362, 123599381, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 3066591, 3167367, 2385142, 2169861]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168383, 170463967, 170463967, 170463967, 170456466, 107168383, 107168383, 107168383, 107168383, 75142637, 127199362, 123599381, 161171355, 175429710],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 2574008, 3681522, 2229826, 2229826, 2229826, 2229916, 3681522, 3681522, 3681522, 3681522, 5328891, 3066591, 3167367, 2384512, 2169861]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 127204870, 123618970, 160819163, 175448167],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 2683802, 3679445, 2337570, 2337570, 2337570, 2337570, 3679445, 3679445, 3679445, 3679445, 5469437, 3066436, 3166819, 2390376, 2169638]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 170456466, 177090198, 177090198, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2229916, 2149809, 2149809, 2229916, 3585446, 3585446, 3585446, 3585446, 5200341, 3059459, 3142004, 2378509, 2159552]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 127579366, 127152578, 161097953, 176675651],[3552873, 3552873, 3552873, 3552873, 3552873, 2999961, 2999961, 2476323, 2999961, 2999961, 2593747, 3496695, 2252254, 2252254, 2252254, 2252254, 3496695, 3496695, 3496695, 3496695, 5355064, 3055953, 3067900, 2385734, 2154815]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 169806158, 107168383, 193242650, 193242650, 193242650, 170456466, 107168383, 107168383, 107168383, 107168383, 81532247, 127199363, 123599381, 162410676, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240744, 3681522, 1954757, 1954757, 1954757, 2229916, 3681522, 3681522, 3681522, 3681522, 4897921, 3066590, 3167367, 2363877, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2229916, 2195628, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5273951, 3066591, 3167367, 2381946, 2169861]⟩,
⟨48940,102013165910,12983114553,0,0,0,0,[125531925, 125531925, 125531925, 125531925, 125531925, 135080394, 135080394, 145926265, 135080394, 135080394, 157546195, 113211500, 179290579, 179290579, 179290579, 179290579, 113211500, 113211500, 113211500, 113211500, 77618575, 129238181, 125580497, 161651585, 177133864],[3113268, 3113268, 3113268, 3113268, 3113268, 2881877, 2881877, 2643747, 2881877, 2881877, 2444870, 3471443, 2123238, 2123238, 2123238, 2123238, 3471443, 3471443, 3471443, 3471443, 5157653, 3010147, 3111909, 2376516, 2149282]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729132, 123729132, 157956599, 107168383, 179757626, 170456466, 170456466, 170456466, 107168382, 107168382, 107168383, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2229916, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 3066591, 3167367, 2376093, 2169861]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 129701191, 162185537, 177575790],[2781030, 2781030, 2781030, 2781030, 2781030, 2611385, 2611385, 2218130, 2611385, 2611385, 2301285, 3106293, 2229916, 2004727, 2004727, 2229916, 3106293, 3106293, 3106293, 3106293, 4967259, 2984840, 2999982, 2367626, 2143945]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 129127288, 125472742, 161300664, 176843424],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 2539236, 3482870, 2201125, 2201125, 2201125, 2201125, 3482870, 3482870, 3482870, 3482870, 5282782, 3012621, 3114925, 2382359, 2152789]⟩]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 115841007830143916 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 115841007830143916 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 115841007830143916 ≤ 118287694101427115 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674927,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1502592226750,31833515933,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5036427490,8732573192,0],
![0,36444483234,0,530357608],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2],
![0,0,0,0],
![0,0,0,0],
![1903048444794,458360799464,68529755265,631158778],
![4904546064763,0,0,1206031123],
![388707124938,0,0,0],
![43677789982604,866992546657,37834470168,0],
![17341332898281,0,25010281989,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![811350644529,112287169289,19784363784,541735121]
  | some i => match i.val with
    | 1 => ![440573235202,125595306909,17847966892,406961275]
    | 3 => ![440573235202,125595306909,17847966892,406961275]
    | 4 => ![440573235202,125595306909,17847966892,406961275]
    | 5 => ![757225826935,91690607417,17817952202,623696947]
    | 7 => ![911009356881,93065472274,19198500994,565345831]
    | 9 => ![716479779350,91741119800,17842200786,623694239]
    | 10 => ![828843012436,95418720753,19784274062,541735041]
    | 12 => ![663612795953,91690607417,18251985945,667959727]
    | 13 => ![1024560006704,91690607417,17817952202,623696947]
    | 15 => ![829478137909,91690607417,17817952202,623696947]
    | 16 => ![634924767684,91768421922,17817952202,699511685]
    | 17 => ![835422091116,91707551641,17817952202,623694239]
    | 18 => ![652139714500,91690607417,18226171351,679495703]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 3599477, 3599477, 2992896, 3599477, 3599477, 4118963, 4151242, 3599477, 3599477, 3599477, 3599477, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3510236, 2410798, 2169861]⟩,
⟨66736,125564391264,17842608695,135946601,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 3599477, 3599477, 2992896, 3599477, 3599477, 4118963, 4151242, 3599477, 3599477, 3599477, 3599477, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3510236, 2410798, 2169861]⟩,
⟨66736,125564391264,17842608695,135946601,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 3599477, 3599477, 2992896, 3599477, 3599477, 4118963, 4151242, 3599477, 3599477, 3599477, 3599477, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3510236, 2410798, 2169861]⟩,
⟨53888,91667826948,17035425647,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 130023911, 118912828, 118912828, 110219299, 95481128, 125431668, 125431668, 125431668, 125431668, 95481128, 95481128, 95481128, 95481128, 64814475, 110846351, 111602123, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2992896, 3298561, 3298561, 3575462, 4151242, 3116075, 3116075, 3116075, 3116075, 4151242, 4151242, 4151242, 4151242, 6212106, 3553664, 3527390, 2396392, 2169861]⟩,
⟨49888,93042361916,14540010052,0,0,0,0,[112443253, 112443253, 112443253, 112443253, 112443253, 129687917, 129687917, 140100816, 129687917, 129687917, 117719877, 100447085, 133967469, 133967469, 133967469, 133967469, 100447085, 100447085, 100447085, 100447085, 67208838, 112726311, 113723587, 160922210, 176530197],[3498150, 3498150, 3498150, 3498150, 3498150, 3000273, 3000273, 2771649, 3000273, 3000273, 3331956, 3941356, 2906312, 2906312, 2906312, 2906312, 3941356, 3941356, 3941356, 3941356, 5985948, 3488310, 3453641, 2388660, 2156571]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 108231976, 95481128, 123170056, 123170056, 123170056, 123170056, 95481128, 95481128, 95481128, 95481128, 64180074, 110348245, 111922456, 160334755, 175429710],[4500714, 4500714, 4500714, 4500714, 4500714, 3258050, 3258050, 2992896, 3258050, 3258050, 3644548, 4151242, 3179386, 3179386, 3179386, 3179386, 4151242, 4151242, 4151242, 4151242, 6277224, 3570980, 3516255, 2398441, 2169861]⟩,
⟨58946,95395045751,19778480619,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 129406794, 129406794, 144178889, 129406794, 129406794, 113712322, 102456783, 129406794, 129406794, 129406794, 129406794, 102456783, 102456783, 102456783, 102456783, 65929531, 111721849, 114382427, 160674078, 176324830],[3862973, 3862973, 3862973, 3862973, 3862973, 3006445, 3006445, 2682112, 3006445, 3006445, 3454033, 3856417, 3006445, 3006445, 3006445, 3006445, 3856417, 3856417, 3856417, 3856417, 6102046, 3523228, 3430738, 2392791, 2159051]⟩,
⟨51784,91667826948,15432370767,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 118912827, 118912828, 133191276, 118912828, 118912828, 105653454, 95481128, 120235648, 120235648, 120235648, 120235648, 95481128, 95481128, 95481128, 95481128, 63356948, 109701959, 111602123, 160175102, 175911854],[4875592, 4875592, 4875592, 4875592, 4875592, 3298561, 3298561, 2923354, 3298561, 3298561, 3734186, 4151242, 3261530, 3261530, 3261530, 3261530, 4151242, 4151242, 4151242, 4151242, 6361712, 3593447, 3527390, 2401099, 2164038]⟩,
⟨46746,91667826948,12768778742,0,0,0,0,[126458483, 126458483, 126458483, 126458483, 126458483, 118912827, 118912827, 130023911, 118912827, 118912827, 123258143, 95481128, 140270120, 140270120, 140270120, 140270120, 95481128, 95481128, 95481128, 95481128, 68976784, 111602123, 111602123, 161265119, 175429710],[3087330, 3087330, 3087330, 3087330, 3087330, 3298561, 3298561, 2992896, 3298561, 3298561, 3176920, 4151242, 2767932, 2767932, 2767932, 2767932, 4151242, 4151242, 4151242, 4151242, 5825505, 3527390, 3527390, 2382951, 2169861]⟩,
⟨49416,91667826948,14648089390,0,0,0,0,[102380079, 102380079, 102380079, 102380079, 102380079, 118912827, 118912827, 130023911, 118912827, 118912827, 113743308, 95481128, 129442057, 129442057, 129442057, 129442057, 95481128, 95481128, 95481128, 95481128, 65939422, 111602123, 111602123, 160675996, 175429710],[3859658, 3859658, 3859658, 3859658, 3859658, 3298561, 3298561, 2992896, 3298561, 3298561, 3452956, 4151242, 3005671, 3005671, 3005671, 3005671, 4151242, 4151242, 4151242, 4151242, 6101148, 3527390, 3527390, 2392759, 2169861]⟩,
⟨48940,91745622782,15118876640,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 118643332, 118643332, 130023911, 118643332, 118643332, 104254254, 95481128, 118643332, 118643332, 118643332, 118643332, 95481128, 95481128, 95481128, 95481128, 62910290, 109351261, 112095597, 160088469, 175429710],[5105897, 5105897, 5105897, 5105897, 5105897, 3306105, 3306105, 2992896, 3306105, 3306105, 3782827, 4151242, 3306105, 3306105, 3306105, 3306105, 4151242, 4151242, 4151242, 4151242, 6407559, 3605638, 3510236, 2402542, 2169861]⟩,
⟨54848,91684767106,17590683230,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 130023911, 119398268, 119398268, 114033215, 95481128, 129771976, 129771976, 129771976, 129771976, 95481128, 95481128, 95481128, 95481128, 66031967, 111709578, 111709578, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2992896, 3284972, 3284972, 3442877, 4151242, 2998427, 2998427, 2998427, 2998427, 4151242, 4151242, 4151242, 4151242, 6092750, 3523655, 3523655, 2392460, 2169861]⟩,
⟨50132,91667826948,14845093767,0,0,0,0,[80491693, 80491693, 80491693, 80491693, 80491693, 118912828, 118912828, 133002899, 118912828, 118912828, 105093883, 95481128, 119598846, 119598846, 119598846, 119598846, 95481128, 95481128, 95481128, 95481128, 63178320, 109561707, 111602123, 160140456, 175883178],[4959796, 4959796, 4959796, 4959796, 4959796, 3298561, 3298561, 2927490, 3298561, 3298561, 3753639, 4151242, 3279357, 3279357, 3279357, 3279357, 4151242, 4151242, 4151242, 4151242, 6380047, 3598322, 3527390, 2401676, 2164385]⟩,
⟨57995,112259446831,19778529406,0,0,0,0,[100142655, 100142655, 100142655, 100142655, 100142655, 128435888, 128435888, 144178889, 128435888, 128435888, 112859167, 102456783, 128435888, 128435888, 128435888, 128435888, 102456783, 102456783, 102456783, 102456783, 65657183, 111508013, 114382427, 160621253, 176281110],[3954223, 3954223, 3954223, 3954223, 3954223, 3031976, 3031976, 2682112, 3031976, 3031976, 3483691, 3856417, 3031976, 3031976, 3031976, 3031976, 3856417, 3856417, 3856417, 3856417, 6126761, 3530662, 3430738, 2393671, 2159579]⟩]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 107481960548591538 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 107481960548591538 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 107481960548591538 ≤ 109928646819874737 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1257189299768,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3638381711,0,0],
![0,37685121491,8279218852,644387923],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1944643167244,294905041954,0,1731913447],
![4904546064763,164224088021,71140273092,0],
![640468173146,0,0,0],
![43426028934397,650385039871,60234234330,0],
![17341332898281,215839176278,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1129254625477,113073699666,19635909423,497762561]
  | some i => match i.val with
    | 1 => ![440573235201,123586488507,18301321231,407624245]
    | 3 => ![440573235201,123586488507,18301321231,407624245]
    | 4 => ![440573235201,123586488507,18301321231,407624245]
    | 5 => ![1072010452518,91845292084,18271306541,524878901]
    | 7 => ![1138468036165,93252740970,19684582262,493544278]
    | 9 => ![1001774449682,91859914819,18333323321,563974382]
    | 10 => ![1173270786821,92600551093,20407959369,477614126]
    | 12 => ![996474765957,92050830137,18995711256,566924426]
    | 13 => ![1376391189887,91845292084,18271306541,509666609]
    | 15 => ![1108946409541,91845292084,18271306541,509666609]
    | 16 => ![1112158131109,91845292084,18271306541,509666609]
    | 17 => ![1198202731498,91845292084,18271306541,509666609]
    | 18 => ![1198090342085,93849649546,20905707789,468922961]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 4208675, 4151242, 3679736, 3679736, 3679736, 3679736, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 4208675, 4151242, 3679736, 3679736, 3679736, 3679736, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 4208675, 4151242, 3679736, 3679736, 3679736, 3679736, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422441, 133332273, 123422442, 123422442, 113603304, 95481128, 129282729, 129282729, 129282729, 129282729, 95481128, 95481128, 95481128, 95481128, 66542346, 112203008, 115173299, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2920258, 3172320, 3172320, 3457823, 4151242, 3009169, 3009169, 3009169, 3009169, 4151242, 4151242, 4151242, 4151242, 6046432, 3506502, 3403244, 2390812, 2169861]⟩,
⟨49888,93229585679,14499448373,0,0,0,0,[109441754, 109441754, 109441754, 109441754, 109441754, 132971458, 132971458, 143647998, 132971458, 132971458, 116844663, 100564777, 132971458, 132971458, 132971458, 132971458, 100564777, 100564777, 100564777, 100564777, 67577065, 113015428, 116839873, 160993631, 176589309],[3602492, 3602492, 3602492, 3602492, 3602492, 2928180, 2928180, 2693768, 2928180, 2928180, 3356457, 3936382, 2928180, 2928180, 2928180, 2928180, 3936382, 3936382, 3936382, 3936382, 5952531, 3478259, 3356591, 2387471, 2155858]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841372, 123841372, 110177639, 95533945, 125384257, 125384257, 125384257, 125384257, 95533945, 95533945, 95533945, 95533945, 65448792, 111344392, 115246414, 160580834, 175498601],[4116578, 4116578, 4116578, 4116578, 4116578, 3160593, 3160593, 2910322, 3160593, 3160593, 3576910, 4149010, 3117402, 3117402, 3117402, 3117402, 4149010, 4149010, 4149010, 4149010, 6146998, 3536350, 3401198, 2394344, 2169029]⟩,
⟨58946,92577552290,20402016277,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133003330, 133003330, 148730244, 133003330, 133003330, 118542114, 98209094, 134903189, 134903189, 134903189, 134903189, 98209094, 98209094, 98209094, 98209094, 68118931, 113440881, 116523531, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 2927480, 2927480, 2591654, 2927480, 2927480, 3308939, 4035945, 2885767, 2885767, 2885767, 2885767, 4035945, 4035945, 4035945, 4035945, 5903356, 3463469, 3365446, 2385721, 2154807]⟩,
⟨51784,91880669446,15384881071,0,0,0,0,[95791824, 95791824, 95791824, 95791824, 95791824, 125090086, 125090086, 138618627, 125090086, 125090086, 109919144, 95691377, 125090086, 125090086, 125090086, 125090086, 95691377, 95691377, 95691377, 95691377, 65366274, 111279603, 115543606, 160564829, 176234411],[4138111, 4138111, 4138111, 4138111, 4138111, 3125637, 3125637, 2804192, 3125637, 3125637, 3585897, 4142356, 3125637, 3125637, 3125637, 3125637, 4142356, 4142356, 4142356, 4142356, 6155468, 3538602, 3392878, 2394610, 2160143]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422441, 123422441, 128449016, 95481128, 146177434, 146177434, 146177434, 146177434, 95481128, 95481128, 95481128, 95481128, 71281451, 115461775, 115173299, 161712130, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3031608, 4151242, 2638232, 2638232, 2638232, 2638232, 4151242, 4151242, 4151242, 4151242, 5632228, 3395169, 3403244, 2375508, 2169861]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 115404796, 95481128, 131332862, 131332862, 131332862, 131332862, 95481128, 95481128, 95481128, 95481128, 67117425, 112654537, 115173299, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2920258, 3172320, 3172320, 3396764, 4151242, 2964157, 2964157, 2964157, 2964157, 4151242, 4151242, 4151242, 4151242, 5994243, 3490805, 3403244, 2388955, 2169861]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422442, 123422442, 133332273, 123422442, 123422442, 115561450, 95481128, 131511137, 131511137, 131511137, 131511137, 95481128, 95481128, 95481128, 95481128, 67167433, 112693801, 115173299, 160914179, 175429710],[3690415, 3690415, 3690415, 3690415, 3690415, 3172320, 3172320, 2920258, 3172320, 3172320, 3392378, 4151242, 2960243, 2960243, 2960243, 2960243, 4151242, 4151242, 4151242, 4151242, 5989705, 3489440, 3403244, 2388794, 2169861]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 119758147, 95481128, 136287059, 136287059, 136287059, 136287059, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3274898, 4151242, 2855383, 2855383, 2855383, 2855383, 4151242, 4151242, 4151242, 4151242, 5868128, 3452873, 3403244, 2384467, 2169861]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 136280811, 136280811, 152559187, 136280811, 136280811, 119752657, 102720787, 136280811, 136280811, 136280811, 136280811, 102720787, 102720787, 102720787, 102720787, 68505366, 113744294, 118279534, 161173683, 176738329],[3403244, 3403244, 3403244, 3403244, 3403244, 2855521, 2855521, 2527903, 2855521, 2855521, 3275051, 3845258, 2855521, 2855521, 2855521, 2855521, 3845258, 3845258, 3845258, 3845258, 5868287, 3452921, 3316289, 2384473, 2154058]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 116395289, 100292523, 132460061, 132460061, 132460061, 132460061, 100292523, 100292523, 100292523, 100292523, 67433614, 112902796, 116750619, 160965808, 176566281],[3633282, 3633282, 3633282, 3633282, 3633282, 2939408, 2939408, 2705898, 2939408, 2939408, 3369036, 3947889, 2939408, 2939408, 2939408, 2939408, 3947889, 3947889, 3947889, 3947889, 5965549, 3482175, 3359089, 2387934, 2156136]⟩]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 109670325115306630 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 109670325115306630 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 109670325115306630 ≤ 112117011386589829 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1223166744394,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4050626378,0,644387923],
![0,37272876825,8279218852,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978665722618,294858320824,71140273092,1731913447],
![4904546064762,164270809151,0,0],
![640468173146,0,0,0],
![43426028934397,650429286429,35592377324,0],
![17341332898281,215794929721,24641857006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985705128,94561382606,18702228684,537138548]
  | some i => match i.val with
    | 1 => ![440573235202,123586488507,18301321231,407624245]
    | 3 => ![440573235202,123586488507,18301321231,407624245]
    | 4 => ![440573235202,123586488507,18301321231,407624245]
    | 5 => ![1072010452519,91845292084,18271306541,524878901]
    | 7 => ![1150220055974,93070544531,19501589986,488163956]
    | 9 => ![1007999871426,91859914819,18333323321,560509094]
    | 10 => ![1173270786822,92600551093,20407959369,477614126]
    | 12 => ![997868700422,91976050373,18998847609,566148546]
    | 13 => ![1376391189888,91845292084,18271306541,509666609]
    | 15 => ![1108946409542,91845292084,18271306541,509666609]
    | 16 => ![1112158131110,91845292084,18271306541,509666609]
    | 17 => ![1198202731499,91845292084,18271306541,509666609]
    | 18 => ![1218025125286,93070162399,22084191840,461942438]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 4292472, 4151242, 3745384, 3745384, 3745384, 3745384, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 4292472, 4151242, 3745384, 3745384, 3745384, 3745384, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 4292472, 4151242, 3745384, 3745384, 3745384, 3745384, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 111943903, 95481128, 127394300, 127394300, 127394300, 127394300, 95481129, 95481128, 95481128, 95481128, 66542346, 112203008, 115173299, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2920258, 3172320, 3172320, 3515509, 4151242, 3061133, 3061133, 3061133, 3061133, 4151242, 4151242, 4151242, 4151242, 6046432, 3506502, 3403244, 2390812, 2169861]⟩,
⟨49888,93047432956,14538911421,0,0,0,0,[110571478, 110571478, 110571478, 110571478, 110571478, 131735323, 131735323, 142312611, 131735323, 131735323, 115758446, 99906691, 131735323, 131735323, 131735323, 131735323, 99906691, 99906691, 99906691, 99906691, 67760039, 113159092, 116624132, 161029121, 176618682],[3563219, 3563219, 3563219, 3563219, 3563219, 2955321, 2955321, 2723087, 2955321, 2955321, 3386864, 3964196, 2955321, 2955321, 2955321, 2955321, 3964196, 3964196, 3964196, 3964196, 5935926, 3473265, 3362630, 2386880, 2155503]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95533945, 123841372, 123841372, 123841372, 123841372, 95533945, 95533945, 95533945, 95533945, 65545720, 111420497, 115246414, 160599634, 175498601],[4091284, 4091284, 4091284, 4091284, 4091284, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4149010, 3160593, 3160593, 3160593, 3160593, 4149010, 4149010, 4149010, 4149010, 6137049, 3533704, 3401198, 2394031, 2169029]⟩,
⟨58946,92577552290,20402016277,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133003330, 133003330, 148730244, 133003330, 133003330, 116882713, 98209094, 133014760, 133014760, 133014760, 133014760, 98209094, 98209094, 98209094, 98209094, 68118931, 113440881, 116523531, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 2927480, 2927480, 2591654, 2927480, 2927480, 3355391, 4035945, 2927229, 2927229, 2927229, 2927229, 4035945, 4035945, 4035945, 4035945, 5903356, 3463469, 3365446, 2385721, 2154807]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[95925816, 95925816, 95925816, 95925816, 95925816, 123279022, 123279022, 138641513, 123279022, 123279022, 108327727, 95481129, 123279022, 123279022, 123279022, 123279022, 95481129, 95481129, 95481129, 95481129, 65387976, 111296642, 115461775, 160569038, 176237895],[4132448, 4132448, 4132448, 4132448, 4132448, 3176335, 3176335, 2803689, 3176335, 3176335, 3641220, 4151242, 3176335, 3176335, 3176335, 3176335, 4151242, 4151242, 4151242, 4151242, 6153240, 3538010, 3395169, 2394540, 2160101]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 126789616, 95481128, 144289004, 144289004, 144289004, 144289004, 95481129, 95481129, 95481128, 95481128, 71281451, 115461775, 115173299, 161712130, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3078061, 4151242, 2679694, 2679694, 2679694, 2679694, 4151242, 4151242, 4151242, 4151242, 5632228, 3395169, 3403244, 2375508, 2169861]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 113745396, 95481128, 129444432, 129444432, 129444432, 129444432, 95481128, 95481129, 95481129, 95481129, 67117425, 112654537, 115173299, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2920258, 3172320, 3172320, 3452883, 4151242, 3005619, 3005619, 3005619, 3005619, 4151242, 4151242, 4151242, 4151242, 5994243, 3490805, 3403244, 2388955, 2169861]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422441, 123422441, 133332273, 123422441, 123422441, 113902049, 95481128, 129622707, 129622707, 129622707, 129622707, 95481128, 95481128, 95481128, 95481128, 67167433, 112693801, 115173299, 160914179, 175429710],[3690415, 3690415, 3690415, 3690415, 3690415, 3172320, 3172320, 2920258, 3172320, 3172320, 3447437, 4151242, 3001705, 3001705, 3001705, 3001705, 4151242, 4151242, 4151242, 4151242, 5989705, 3489440, 3403244, 2388794, 2169861]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 118098747, 95481128, 134398629, 134398629, 134398629, 134398629, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3321350, 4151242, 2896845, 2896845, 2896845, 2896845, 4151242, 4151242, 4151242, 4151242, 5868128, 3452873, 3403244, 2384467, 2169861]⟩,
⟨50132,93047050916,14544273420,0,0,0,0,[117089639, 117089639, 117089639, 117089639, 117089639, 135498862, 135498862, 161159704, 135498862, 135498862, 119065543, 99905311, 135498862, 135498862, 135498862, 135498862, 99905311, 99905311, 99905311, 99905311, 68815743, 113987989, 117183718, 161233884, 176788154],[3349599, 3349599, 3349599, 3349599, 3349599, 2872689, 2872689, 2384706, 2872689, 2872689, 3294286, 3964254, 2872689, 2872689, 2872689, 2872689, 3964254, 3964254, 3964254, 3964254, 5840120, 3444450, 3346965, 2383471, 2153456]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 110869670, 96944817, 126171801, 126171801, 126171801, 126171801, 96944817, 96944817, 96944817, 96944817, 66199425, 111933760, 115653140, 160726426, 175881827],[3920697, 3920697, 3920697, 3920697, 3920697, 3095356, 3095356, 2855047, 3095356, 3095356, 3552853, 4089380, 3095356, 3095356, 3095356, 3095356, 4089380, 4089380, 4089380, 4089380, 6077553, 3515862, 3389812, 2391920, 2164401]⟩]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 107233002735645757 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 107233002735645757 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 107233002735645757 ≤ 109607858276087592 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1025416200132,31836238789,163170515,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5354264169,8279218852,637301869],
![0,35969239034,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2176416266881,459305486113,71140273092,1731913447],
![4904546064763,0,0,0],
![44066497107542,0,0,0],
![0,866047860010,35592862911,0],
![17341332898281,0,24641371420,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1087783287009,91845292084,18108136026,516752663]
  | some i => match i.val with
    | 1 => ![440573235200,124309498973,18138150716,407624245]
    | 3 => ![440573235200,124309498973,18138150716,407624245]
    | 4 => ![440573235200,124309498973,18138150716,407624245]
    | 5 => ![1185660162383,91845292084,18108136026,516752663]
    | 7 => ![1301098687581,93813513088,19171394647,486995139]
    | 9 => ![1205750393081,91859914819,18170152807,516129611]
    | 10 => ![1251936462052,93249641901,20264309962,457153019]
    | 12 => ![1109845568420,91845292084,19087625047,516749978]
    | 13 => ![1376586231025,91845292084,18108136026,516752663]
    | 15 => ![1108946409540,91845292084,18108136026,516752663]
    | 16 => ![1119900171552,91845292084,18108136026,516752663]
    | 17 => ![1198202731497,91845292084,18108136026,516752663]
    | 18 => ![1232548610084,92502265314,19363706891,488868506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124278891848,18132722892,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353501, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4201655, 4201655, 3055600, 4201655, 4201655, 4815891, 4151242, 4201655, 4201655, 4201655, 4201655, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨66736,124278891848,18132722892,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4201655, 4201655, 3055600, 4201655, 4201655, 4815891, 4151242, 4201655, 4201655, 4201655, 4201655, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨66736,124278891848,18132722892,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353501, 107343770, 115173299, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4201655, 4201655, 3055600, 4201655, 4201655, 4815891, 4151242, 4201655, 4201655, 4201655, 4201655, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3403244, 2410798, 2169861]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[113978375, 113978375, 113978375, 113978375, 113978375, 122726252, 122726252, 133332273, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481129, 95481128, 95481128, 95481128, 68311832, 113592338, 115173299, 161136146, 175429710],[3444784, 3444784, 3444784, 3444784, 3444784, 3191809, 3191809, 2920258, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5885850, 3458204, 3403244, 2385098, 2169861]⟩,
⟨49888,93790223244,14377987288,0,0,0,0,[125075574, 125075574, 125075574, 125075574, 125075574, 129133696, 129133696, 141091419, 129133696, 129133696, 113472345, 99304881, 129133696, 129133696, 129133696, 129133696, 99304881, 99304881, 99304881, 99304881, 70109173, 115003540, 116426840, 161484756, 176610825],[3126043, 3126043, 3126043, 3126043, 3126043, 3012441, 3012441, 2749900, 3012441, 3012441, 3462375, 3989632, 3012441, 3012441, 3012441, 3012441, 3989632, 3989632, 3989632, 3989632, 5725530, 3409146, 3368153, 2379294, 2155598]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[115257608, 115257608, 115257608, 115257608, 115257608, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95533945, 123841372, 123841372, 123841372, 123841372, 95533945, 95533945, 95533945, 95533945, 68624632, 113837937, 115246414, 161196816, 175498601],[3400884, 3400884, 3400884, 3400884, 3400884, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4149010, 3160593, 3160593, 3160593, 3160593, 4149010, 4149010, 4149010, 4149010, 5857463, 3449666, 3401198, 2384088, 2169029]⟩,
⟨58946,93226487353,20258401338,0,0,0,0,[120349574, 120349574, 120349574, 120349574, 120349574, 126404937, 126404937, 148872700, 126404937, 126404937, 111074531, 100553584, 126404937, 126404937, 126404937, 126404937, 100553584, 100553584, 100553584, 100553584, 69343733, 114402547, 117683958, 161336292, 176872912],[3258341, 3258341, 3258341, 3258341, 3258341, 3088829, 3088829, 2589282, 3088829, 3088829, 3545731, 3936855, 3088829, 3088829, 3088829, 3088829, 3936855, 3936855, 3936855, 3936855, 5792204, 3430038, 3332962, 2381766, 2152433]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[106690247, 106690247, 106690247, 106690247, 106690247, 118518140, 118518140, 140480109, 118518140, 118518140, 104144245, 95481128, 118518140, 118518140, 118518140, 118518140, 95481128, 95481128, 95481128, 95481128, 67131421, 112665526, 115709699, 160907195, 176517770],[3698144, 3698144, 3698144, 3698144, 3698144, 3309610, 3309610, 2763321, 3309610, 3309610, 3786652, 4151242, 3309610, 3309610, 3309610, 3309610, 4151242, 4151242, 4151242, 4151242, 5992973, 3490423, 3388228, 2388910, 2156722]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422442, 123422442, 117154137, 95481128, 133323645, 133323645, 133323645, 133323645, 95481128, 95481128, 95481128, 95481128, 71284488, 115709699, 115173299, 161712719, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3347793, 4151242, 2920448, 2920448, 2920448, 2920448, 4151242, 4151242, 4151242, 4151242, 5631987, 3388228, 3403244, 2375498, 2169861]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118468245, 118468245, 133332273, 118468245, 118468245, 104100401, 95481128, 118468245, 118468245, 118468245, 118468245, 95481129, 95481128, 95481128, 95481128, 67117425, 112654537, 115173299, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3311007, 3311007, 2920258, 3311007, 3311007, 3788176, 4151242, 3311007, 3311007, 3311007, 3311007, 4151242, 4151242, 4151242, 4151242, 5994243, 3490805, 3403244, 2388955, 2169861]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[107656818, 107656818, 107656818, 107656818, 107656818, 119076231, 119076231, 133332273, 119076231, 119076231, 104634651, 95481128, 119076231, 119076231, 119076231, 119076231, 95481128, 95481128, 95481128, 95481128, 67287970, 112788443, 115173299, 160937559, 175429710],[3664543, 3664543, 3664543, 3664543, 3664543, 3293987, 3293987, 2920258, 3293987, 3293987, 3769603, 4151242, 3293987, 3293987, 3293987, 3293987, 4151242, 4151242, 4151242, 4151242, 5978766, 3486150, 3403244, 2388404, 2169861]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 108453752, 95481128, 123422442, 123422442, 123422442, 123422442, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3636839, 4151242, 3172320, 3172320, 3172320, 3172320, 4151242, 4151242, 4151242, 4151242, 5868128, 3452873, 3403244, 2384467, 2169861]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 125328803, 125328803, 142494823, 125328803, 125328803, 110128910, 97854089, 125328803, 125328803, 125328803, 125328803, 97854089, 97854089, 97854089, 97854089, 69041869, 114165535, 116633283, 161277743, 176824454],[3310515, 3310515, 3310515, 3310515, 3310515, 3118954, 3118954, 2719087, 3118954, 3118954, 3578604, 4050949, 3118954, 3118954, 3118954, 3118954, 4050949, 4050949, 4050949, 4050949, 5819599, 3438278, 3362374, 2382740, 2153018]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[104569414, 104569414, 104569414, 104569414, 104569414, 117293586, 117293586, 133332273, 117293586, 117293586, 103068205, 95481128, 117293586, 117293586, 117293586, 117293586, 95481128, 95481128, 95481128, 95481128, 66787923, 112395826, 115173299, 160840570, 175429710],[3771871, 3771871, 3771871, 3771871, 3771871, 3343890, 3343890, 2920258, 3343890, 3343890, 3830575, 4151242, 3343890, 3343890, 3343890, 3343890, 4151242, 4151242, 4151242, 4151242, 6024146, 3499799, 3403244, 2390019, 2169861]⟩]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 106392779563583677 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 106392779563583677 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 106392779563583677 ≤ 108739034095009042 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691424649600,82341163218,11483654077,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,390193323862,0,451223381],
![4479647004648,0,71752575843,1303182795],
![42327724823549,0,0,0],
![0,894131657231,27983611217,0],
![16794677047302,0,23251146087,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322598930,111502783733,19932413319,462165204]
  | some i => match i.val with
    | 1 => ![440573224777,123385315426,18346722392,406453817]
    | 3 => ![437032890269,123385315426,18346722392,409963737]
    | 4 => ![437032890269,123385315426,18346722392,409963737]
    | 5 => ![1397962799897,100536561657,18316708228,482264553]
    | 7 => ![1410503051035,100536561657,18316708228,477487724]
    | 9 => ![1293878384311,100540479380,18333323514,522375996]
    | 10 => ![1529883460299,100717763973,19085207323,446731026]
    | 12 => ![1383207375314,100931721356,21366366733,487885231]
    | 13 => ![1820891130802,100536561657,18316708228,468238923]
    | 15 => ![1461524024751,100536561657,18316708228,468238923]
    | 16 => ![1614559130183,102042879701,19551159125,436309033]
    | 17 => ![1577940735898,100536561657,18316708228,468238923]
    | 18 => ![1746338905970,103427523469,23697905176,386487530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 123213799, 119726616, 154358917, 169722927],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 3143167, 4208885, 2737806, 2737806, 2737806, 2737806, 4208885, 4208885, 4208885, 4208885, 5999645, 3178161, 3275780, 2497938, 2242129]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 123213798, 119726616, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 3178161, 3275780, 2472460, 2242129]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170456466, 107168382, 107168382, 107168382, 107168382, 75142637, 123213798, 119726616, 155927022, 169722927],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 2574008, 3681522, 2229826, 2229826, 2229826, 2229916, 3681522, 3681522, 3681522, 3681522, 5328891, 3178161, 3275780, 2471829, 2242129]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 123217694, 119746205, 155574830, 169741384],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 2683802, 3679445, 2337570, 2337570, 2337570, 2337570, 3679445, 3679445, 3679445, 3679445, 5469437, 3178052, 3275232, 2477693, 2241822]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2149809, 2229916, 2149809, 2149809, 3585446, 3585446, 3585446, 3585446, 5200341, 3173117, 3250417, 2465826, 2228465]⟩,
⟨51784,100906723552,13370976122,0,0,0,0,[110629983, 110629983, 110629983, 110629983, 110629983, 130571224, 130571224, 155920956, 130571224, 130571224, 148458759, 112374728, 168948903, 168948903, 168948903, 168948903, 112374728, 112374728, 112374728, 112374728, 74717649, 123606713, 123322440, 155844592, 170961395],[3561185, 3561185, 3561185, 3561185, 3561185, 2980879, 2980879, 2471930, 2980879, 2980879, 2596174, 3500532, 2255017, 2255017, 2255017, 2255017, 3500532, 3500532, 3500532, 3500532, 5358742, 3167162, 3175120, 2473201, 2223819]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729132, 169806158, 107168382, 193242650, 193242650, 170456466, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 123213799, 119726616, 157166343, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240744, 3681522, 1954757, 1954757, 2229916, 1954757, 3681522, 3681522, 3681522, 3681522, 4897921, 3178161, 3275780, 2451194, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 123213799, 119726616, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2195628, 2195628, 2195628, 2229916, 3681522, 3681522, 3681522, 3681522, 5273951, 3178161, 3275780, 2469264, 2242129]⟩,
⟨48940,102017615283,12982189035,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 159742611, 111607789, 170456466, 181790142, 170456466, 181790142, 111607789, 111607789, 111607789, 111607789, 78319724, 124711559, 121181987, 156543246, 171094210],[3012441, 3012441, 3012441, 3012441, 3012441, 2948016, 2948016, 2715196, 2948016, 2948016, 2408300, 3527193, 2229916, 2093054, 2229916, 2093054, 3527193, 3527193, 3527193, 3527193, 5109161, 3136233, 3235039, 2461569, 2222215]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2229916, 2117598, 2117598, 2117598, 3681522, 3681522, 3681522, 3681522, 5148592, 3178161, 3275780, 2463410, 2242129]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 172935400, 147545180, 147545180, 166169974, 125781098, 189104604, 170456466, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 126071236, 156941204, 171869006],[2781030, 2781030, 2781030, 2781030, 2781030, 2611385, 2611385, 2199981, 2611385, 2611385, 2301285, 3106293, 2004727, 2229916, 2004727, 2004727, 3106293, 3106293, 3106293, 3106293, 4967259, 3097692, 3098171, 2454943, 2212859]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 170456466, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 125141724, 121599977, 156056331, 171136641],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 2539236, 3482870, 2201125, 2201125, 2229916, 2201125, 3482870, 3482870, 3482870, 3482870, 5282782, 3124191, 3223338, 2469676, 2221703]⟩]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 113810725954545081 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 113810725954545081 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 113810725954545081 ≤ 116257412225828280 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691424649600,5464494295,11483654077,0],
![0,76876668923,0,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,223173511929,71752575843,451223381],
![4479647004648,167019811935,0,1161477260],
![40239749151029,0,0,141705536],
![0,894131657231,22786692367,0],
![16137207159945,0,22270812426,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322609975,111502783733,19932413319,462165204]
  | some i => match i.val with
    | 1 => ![440573240757,123385315426,18346722392,406453817]
    | 3 => ![437032901314,123385315426,18346722392,409963737]
    | 4 => ![437032901314,123385315426,18346722392,409963737]
    | 5 => ![1397962815878,100536561657,18316708253,482264553]
    | 7 => ![1410503067016,100536561657,18316708253,477487724]
    | 9 => ![1293878400292,100540479380,18333323539,522375996]
    | 10 => ![1529883476280,100717763973,19085207348,446731344]
    | 12 => ![1386196903671,100806869553,21330194224,486746488]
    | 13 => ![1820891146783,100536561657,18316708253,468238923]
    | 15 => ![1461524040732,100536561657,18316708253,468238923]
    | 16 => ![1581563417510,102441577678,19877897948,429136860]
    | 17 => ![1577940751878,100536561657,18316708253,468238923]
    | 18 => ![1746338917015,103427523469,23491936742,386487530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 123213798, 119726616, 148053490, 162860960],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 3143167, 4208885, 2737806, 2737806, 2737806, 2737806, 4208885, 4208885, 4208885, 4208885, 5999645, 3178161, 3275780, 2602922, 2356380]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168383, 107168383, 74947391, 123213799, 119726616, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 3178161, 3275780, 2577444, 2356380]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168382, 170463967, 170463967, 170456466, 170463967, 107168382, 107168382, 107168382, 107168382, 75142637, 123213798, 119726616, 149621595, 162860960],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 2574008, 3681522, 2229826, 2229826, 2229916, 2229826, 3681522, 3681522, 3681522, 3681522, 5328891, 3178161, 3275780, 2576813, 2356380]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 123217694, 119746205, 149269403, 162879417],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 2683802, 3679445, 2337570, 2337570, 2337570, 2337570, 3679445, 3679445, 3679445, 3679445, 5469437, 3178052, 3275232, 2582677, 2356073]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2149809, 2149809, 2149809, 2149809, 3585446, 3585446, 3585446, 3585446, 5200341, 3173117, 3250417, 2570811, 2342166]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 123279813, 149548193, 164106900],[3552873, 3552873, 3552873, 3552873, 3552873, 2999961, 2999961, 2476323, 2999961, 2999961, 2593747, 3496695, 2252254, 2252254, 2252254, 2252254, 3496695, 3496695, 3496695, 3496695, 5355064, 3170637, 3176313, 2578035, 2335635]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 193242650, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 123213798, 119726616, 150860916, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240744, 3681522, 1954757, 1954757, 1954757, 1954757, 3681522, 3681522, 3681522, 3681522, 4897921, 3178161, 3275780, 2556179, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 123213799, 119726616, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2229916, 2195628, 2195628, 2195628, 3681522, 3681522, 3681522, 3681522, 5273951, 3178161, 3275780, 2574248, 2356380]⟩,
⟨48940,102416217595,12899275363,0,0,0,0,[126494678, 126494678, 126494678, 126494678, 126494678, 134275186, 134275186, 145056405, 134275186, 134275186, 158133297, 112782828, 179958712, 179958712, 179958712, 179958712, 112782828, 112782828, 112782828, 112782828, 77805992, 125107993, 121567200, 150138176, 164595199],[3086317, 3086317, 3086317, 3086317, 3086317, 2899556, 2899556, 2662845, 2899556, 2899556, 2435095, 3486345, 2115170, 2115170, 2115170, 2115170, 3486345, 3486345, 3486345, 3486345, 5144691, 3125136, 3224255, 2568212, 2327505]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 123213799, 119726616, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2117598, 2117598, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 3178161, 3275780, 2568394, 2356380]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2781030, 2781030, 2781030, 2781030, 2781030, 2611385, 2611385, 2218130, 2611385, 2611385, 2301285, 3106293, 2229916, 2004727, 2004727, 2229916, 3106293, 3106293, 3106293, 3106293, 4967259, 3097692, 3104968, 2559927, 2320648]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 170456466, 170456466, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 125141724, 121599977, 149750904, 164274674],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 2539236, 3482870, 2229916, 2229916, 2201125, 2201125, 3482870, 3482870, 3482870, 3482870, 5282782, 3124191, 3223338, 2574660, 2332842]⟩]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 111804015660128926 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 111804015660128926 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 111804015660128926 ≤ 114250701931412125 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23198158660,490879384,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847517950299,82298678786,4956643087,0],
![0,0,6527010990,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,220998419617,71752575843,451335549],
![4479647004648,169194904247,0,1162339509],
![0,0,0,140731119],
![42327724823549,894131657231,27985072048,0],
![16794677047302,0,23249685255,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039195437,100579338287,18187430307,460105072]
  | some i => match i.val with
    | 1 => ![440573468958,125560407738,17855843010,406453841]
    | 3 => ![440573468958,125560407738,17855843010,406453841]
    | 4 => ![440573468958,125560407738,17855843010,406453841]
    | 5 => ![1397962799897,100536561657,17825828844,482264553]
    | 7 => ![1468514378633,100646876685,18429177913,457505254]
    | 9 => ![1418053361735,100536561657,17842444131,474611815]
    | 10 => ![1529883460299,100675279542,18620952163,446731129]
    | 12 => ![1385448313010,100805464152,19645518452,487031653]
    | 13 => ![1821478241054,100536561657,17825828844,468238923]
    | 15 => ![1461524024751,100536561657,17825828844,468238923]
    | 16 => ![1605388222994,102435120266,19381727070,429253068]
    | 17 => ![1577940735898,100536561657,17825828844,468238923]
    | 18 => ![1746338905970,103427523469,23001073496,403830780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168383, 107168383, 107168383, 74947391, 123213798, 119726616, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 3178161, 3275780, 2472460, 2242129]⟩,
⟨49888,100621947227,12897907009,0,0,0,0,[117452916, 117452916, 117452916, 117452916, 117452916, 126642222, 126642222, 138066541, 126642222, 126642222, 152619490, 109338183, 173683894, 173683894, 173683894, 173683894, 109338183, 109338183, 109338183, 109338183, 76045853, 123323487, 120437942, 156102209, 170393154],[3339429, 3339429, 3339429, 3339429, 3339429, 3082187, 3082187, 2816313, 3082187, 3082187, 2526899, 3606093, 2190943, 2190943, 2190943, 2190943, 3606093, 3606093, 3606093, 3606093, 5266424, 3175091, 3255868, 2468912, 2230970]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 150158328, 107168383, 170456466, 170883044, 170883044, 170456466, 107168382, 107168383, 107168383, 107168383, 75260192, 123213798, 119746205, 155949823, 169741384],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2567877, 3681522, 2229916, 2224765, 2224765, 2229916, 3681522, 3681522, 3681522, 3681522, 5320760, 3178161, 3275232, 2471449, 2241822]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109896842, 177090198, 177090198, 177090198, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 123351728, 120632647, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3586672, 2149809, 2149809, 2149809, 2149809, 3586672, 3586672, 3586672, 3586672, 5200341, 3174300, 3250417, 2465826, 2228465]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 146945236, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 123481173, 121872353, 155851359, 170966996],[3554955, 3554955, 3554955, 3554955, 3554955, 3211255, 3211255, 2621374, 3211255, 3211255, 2594355, 3497656, 2252946, 2252946, 2252946, 2252946, 3497656, 3497656, 3497656, 3497656, 5355965, 3170676, 3215713, 2473089, 2223751]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 193275227, 193275227, 193275227, 193275227, 107168383, 107168383, 107168383, 107168383, 81541385, 123213798, 119726616, 157168116, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240267, 3681522, 1954363, 1954363, 1954363, 1954363, 3681522, 3681522, 3681522, 3681522, 4897377, 3178161, 3275780, 2451165, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168382, 107168383, 107168383, 107168383, 75937018, 123213798, 119726616, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2195628, 2195628, 2195628, 2229916, 3681522, 3681522, 3681522, 3681522, 5273951, 3178161, 3275780, 2469264, 2242129]⟩,
⟨48940,102409761732,12900618253,0,0,0,0,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 181281110, 181281110, 181281110, 112763797, 112763797, 112763797, 112763797, 78176936, 125101572, 121560961, 156515551, 171451288],[3032975, 3032975, 3032975, 3032975, 3032975, 2900341, 2900341, 2663693, 2900341, 2900341, 2415747, 3487007, 2099201, 2099201, 2099201, 2099201, 3487007, 3487007, 3487007, 3487007, 5119036, 3125315, 3224430, 2462030, 2217903]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 170456466, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2229916, 2117598, 2117598, 3681522, 3681522, 3681522, 3681522, 5148592, 3178161, 3275780, 2463410, 2242129]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 156941204, 171869006],[2781030, 2781030, 2781030, 2781030, 2781030, 2728569, 2728569, 2218130, 2728569, 2728569, 2301285, 3106293, 2229916, 2004727, 2004727, 2004727, 3106293, 3106293, 3106293, 3106293, 4967259, 3097692, 3104968, 2454943, 2212859]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171801, 126171802, 152206122, 108009761, 173213473, 173213473, 173213473, 170456466, 108009761, 108009761, 108009761, 108009761, 75913897, 123256332, 120152930, 156076615, 170124610],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 2533781, 3652273, 2196623, 2196623, 2196623, 2229916, 3652273, 3652273, 3652273, 3652273, 5275550, 3176970, 3263846, 2469338, 2235441]⟩]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 111807139816234610 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 111807139816234610 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 111807139816234610 ≤ 114181995356676445 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23198158660,490879384,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847517950299,82298678786,11483654077,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,220998419617,71752575843,451335549],
![4479647004648,169194904247,0,1162339509],
![40239749151029,0,0,140731119],
![0,705925250154,22788153199,0],
![16137207159945,188206407077,22269351593,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039211418,100579338287,18187430333,460105072]
  | some i => match i.val with
    | 1 => ![440573480003,125560407738,17855843010,406453841]
    | 3 => ![440573480003,125560407738,17855843010,406453841]
    | 4 => ![440573480003,125560407738,17855843010,406453841]
    | 5 => ![1397962815878,100536561657,17825828870,482264553]
    | 7 => ![1468514394614,100646876685,18429177939,457505254]
    | 9 => ![1418053377716,100536561657,17842444157,474611815]
    | 10 => ![1529883476280,100675279542,18620952163,446731129]
    | 12 => ![1385448324055,100805464152,20961721635,487031653]
    | 13 => ![1821477925896,100536561657,17825828870,468238923]
    | 15 => ![1461524040732,100536561657,17825828870,468238923]
    | 16 => ![1605388238975,102435120266,19381727096,429253068]
    | 17 => ![1577940751878,100536561657,17825828870,468238923]
    | 18 => ![1746338917015,103427523469,23001057358,403830780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168383, 169767924, 169767924, 169767924, 169767924, 107168382, 107168383, 107168383, 107168383, 74947391, 123213798, 119726616, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 3178161, 3275780, 2577444, 2356380]⟩,
⟨49888,100621947227,12897907009,0,0,0,0,[117452916, 117452916, 117452916, 117452916, 117452916, 126642222, 126642222, 138066541, 126642222, 126642222, 152619490, 109338183, 173683894, 173683894, 170456466, 173683894, 109338183, 109338183, 109338183, 109338183, 76045853, 123323487, 120437942, 149796782, 163531187],[3339429, 3339429, 3339429, 3339429, 3339429, 3082187, 3082187, 2816313, 3082187, 3082187, 2526899, 3606093, 2190943, 2190943, 2229916, 2190943, 3606093, 3606093, 3606093, 3606093, 5266424, 3175091, 3255868, 2573896, 2345221]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 150158328, 107168383, 170456466, 170456466, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 75260192, 123213799, 119746205, 149644396, 162879417],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2567877, 3681522, 2229916, 2229916, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5320760, 3178161, 3275232, 2576434, 2356073]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109896842, 177090198, 177090198, 170456466, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 123351728, 120632647, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3586672, 2149809, 2149809, 2229916, 2149809, 3586672, 3586672, 3586672, 3586672, 5200341, 3174300, 3250417, 2570811, 2342166]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 156550368, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 123481173, 123424126, 149545932, 164105029],[3554955, 3554955, 3554955, 3554955, 3554955, 3211255, 3211255, 2461450, 3211255, 3211255, 2594355, 3497656, 2252946, 2252946, 2252946, 2252946, 3497656, 3497656, 3497656, 3497656, 5355965, 3170676, 3172273, 2578073, 2335666]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 193275227, 193275227, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 81541385, 123213798, 119726616, 150862688, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240267, 3681522, 1954363, 1954363, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 4897377, 3178161, 3275780, 2556149, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 170456466, 173295900, 173295900, 107168382, 107168383, 107168382, 107168382, 75937018, 123213798, 119726616, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2229916, 2229916, 2195628, 2195628, 3681522, 3681522, 3681522, 3681522, 5273951, 3178161, 3275780, 2574248, 2356380]⟩,
⟨48940,102409761732,12900618253,0,0,0,0,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 170456466, 170456466, 170456466, 112763797, 112763797, 112763797, 112763797, 78176936, 125101572, 121560961, 150210124, 164589321],[3032975, 3032975, 3032975, 3032975, 3032975, 2900341, 2900341, 2663693, 2900341, 2900341, 2415747, 3487007, 2099201, 2229916, 2229916, 2229916, 3487007, 3487007, 3487007, 3487007, 5119036, 3125315, 3224430, 2567014, 2327603]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 123213799, 119726616, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2117598, 2117598, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 3178161, 3275780, 2568394, 2356380]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2781030, 2781030, 2781030, 2781030, 2781030, 2728569, 2728569, 2218130, 2728569, 2728569, 2301285, 3106293, 2229916, 2004727, 2004727, 2229916, 3106293, 3106293, 3106293, 3106293, 4967259, 3097692, 3104968, 2559927, 2320648]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 152206122, 108009761, 173213473, 173213473, 170456466, 173213473, 108009761, 108009761, 108009761, 108009761, 75913897, 123256332, 120152930, 149771188, 163262643],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 2533781, 3652273, 2196623, 2196623, 2229916, 2196623, 3652273, 3652273, 3652273, 3652273, 5275550, 3176970, 3263846, 2574323, 2349692]⟩]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 109800429493551974 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 109800429493551974 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 109800429493551974 ≤ 112175285033993809 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867841732461,82341163218,3328941146,555232913],
![0,0,8154712932,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,220956758482,71752575843,1612700640],
![4479647004648,169236565382,0,0],
![0,0,0,141705536],
![40239749151029,894131657231,22788181180,0],
![16137207159945,0,22269323614,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605412161,100536561657,17816426698,514016853]
  | some i => match i.val with
    | 1 => ![440573480003,125602068872,17846440838,406453841]
    | 3 => ![440573480003,125602068872,17846440838,406453841]
    | 4 => ![440573480003,125602068872,17846440838,406453841]
    | 5 => ![1418286831031,100536561657,17816426698,474522881]
    | 7 => ![1487281392053,101154582205,18322903523,456524467]
    | 9 => ![1438377061730,100540479380,17833041985,467774108]
    | 10 => ![1529883476280,100717763973,18611549992,446731345]
    | 12 => ![1386196903671,100806869553,20945435444,486746488]
    | 13 => ![1821489184637,100536561657,17816426698,468238924]
    | 15 => ![1461524040732,100536561657,17816426698,468238924]
    | 16 => ![1614848562047,102326198906,19283062206,431212466]
    | 17 => ![1577940751878,100536561657,17816426698,468238924]
    | 18 => ![1746338917015,103427523469,22991655187,407496435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 75263826, 123213799, 119726616, 149645101, 162860960],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 2567687, 3681522, 2224608, 2224608, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5320509, 3178161, 3275780, 2576422, 2356380]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 153534821, 108989807, 170456466, 174725559, 170456466, 174725559, 108989807, 108989807, 108989807, 108989807, 76338049, 123828308, 120323733, 149853456, 163423577],[3297411, 3297411, 3297411, 3297411, 3297411, 3084606, 3084606, 2831834, 3084606, 3084606, 2511659, 3618203, 2229916, 2178364, 2229916, 2178364, 3618203, 3618203, 3618203, 3618203, 5246215, 3160959, 3259065, 2572953, 2347013]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 170456466, 172011120, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 123217694, 119746205, 149705771, 162879417],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 2551372, 3679445, 2229916, 2211143, 2211143, 2229916, 3679445, 3679445, 3679445, 3679445, 5298876, 3178052, 3275232, 2575412, 2356073]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920450, 155612677, 109932106, 177090198, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2149809, 2149809, 2149809, 2149809, 3585446, 3585446, 3585446, 3585446, 5200341, 3173117, 3250417, 2570811, 2342166]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 123416010, 149548193, 164106900],[3552873, 3552873, 3552873, 3552873, 3552873, 3241670, 3241670, 2462287, 3241670, 3241670, 2593747, 3496695, 2252254, 2252254, 2252254, 2252254, 3496695, 3496695, 3496695, 3496695, 5355064, 3170637, 3172500, 2578035, 2335635]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168383, 193275851, 193275851, 193275851, 193275851, 107168383, 107168382, 107168382, 107168382, 81541560, 123213799, 119726616, 150862722, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 1954356, 1954356, 1954356, 1954356, 3681522, 3681522, 3681522, 3681522, 4897367, 3178161, 3275780, 2556149, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 123213798, 119726616, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2229916, 2195628, 2195628, 2229916, 3681522, 3681522, 3681522, 3681522, 5273951, 3178161, 3275780, 2574248, 2356380]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 181806204, 181806204, 181806204, 170456466, 112442785, 112442785, 112442785, 112442785, 78324229, 124993269, 121455724, 150238693, 164490164],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2408065, 3498166, 2092860, 2092860, 2092860, 2229916, 3498166, 3498166, 3498166, 3498166, 5108849, 3128347, 3227376, 2566539, 2329254]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 170456466, 170456466, 107168383, 107168383, 107168382, 107168382, 77749586, 123213798, 119726616, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2117598, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 3178161, 3275780, 2568394, 2356380]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 171432456, 140934856, 140934856, 166169974, 125781098, 189104604, 170456466, 170456466, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2781030, 2781030, 2781030, 2781030, 2781030, 2753337, 2753337, 2218130, 2753337, 2753337, 2301285, 3106293, 2004727, 2229916, 2229916, 2229916, 3106293, 3106293, 3106293, 3106293, 4967259, 3097692, 3104968, 2559927, 2320648]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 123213798, 119726616, 149331996, 162860960],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 2661607, 3681522, 2318415, 2318415, 2318415, 2318415, 3681522, 3681522, 3681522, 3681522, 5443752, 3178161, 3275780, 2581635, 2356380]⟩]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 109349958982003575 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 109349958982003575 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 109349958982003575 ≤ 111696213513428940 := by decide +kernel
end p_27_17_17_0_0_v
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

namespace p_27_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867841732462,3170909613,2550862062,0],
![0,79170253605,8932792016,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141502,220956758482,0,450091305],
![4479647004648,169236565382,71752575843,1304314871],
![0,0,0,0],
![42327724823549,894131657231,51234757302,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605396180,100536561657,17816426674,514016853]
  | some i => match i.val with
    | 1 => ![440573468958,125602068872,17846440838,406453841]
    | 3 => ![440573468958,125602068872,17846440838,406453841]
    | 4 => ![440573468958,125602068872,17846440838,406453841]
    | 5 => ![1418286815050,100536561657,17816426674,474522881]
    | 7 => ![1487281376072,101154582205,18322903499,456524467]
    | 9 => ![1438377045749,100540479380,17833041961,467774107]
    | 10 => ![1529883460299,100717763973,18611549992,446731026]
    | 12 => ![1386196892626,100806869553,19294497224,486746488]
    | 13 => ![1821489168656,100536561657,17816426674,468238923]
    | 15 => ![1461524024751,100536561657,17816426674,468238923]
    | 16 => ![1614848546067,102326198906,19283062182,431212466]
    | 17 => ![1577940735898,100536561657,17816426674,468238923]
    | 18 => ![1746338905970,103427523469,22991671325,407496435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213799, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 123213799, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170896000, 170896000, 107168382, 107168383, 107168383, 107168383, 75263826, 123213798, 119726616, 155950528, 169722927],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 2567687, 3681522, 2224608, 2224608, 2224608, 2224608, 3681522, 3681522, 3681522, 3681522, 5320509, 3178161, 3275780, 2471438, 2242129]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 153534821, 108989807, 170456466, 174725559, 174725559, 174725559, 108989807, 108989807, 108989807, 108989807, 76338049, 123828308, 120323733, 156158883, 170285544],[3297411, 3297411, 3297411, 3297411, 3297411, 3084606, 3084606, 2831834, 3084606, 3084606, 2511659, 3618203, 2229916, 2178364, 2178364, 2178364, 3618203, 3618203, 3618203, 3618203, 5246215, 3160959, 3259065, 2467969, 2232762]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 170456466, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 123217694, 119746205, 156011198, 169741384],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 2551372, 3679445, 2211143, 2229916, 2211143, 2229916, 3679445, 3679445, 3679445, 3679445, 5298876, 3178052, 3275232, 2470427, 2241822]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 170456466, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2229916, 2149809, 2149809, 2149809, 3585446, 3585446, 3585446, 3585446, 5200341, 3173117, 3250417, 2465826, 2228465]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 144452262, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 121469597, 155853620, 170968867],[3552873, 3552873, 3552873, 3552873, 3552873, 3241670, 3241670, 2676110, 3241670, 3241670, 2593747, 3496695, 2252254, 2252254, 2252254, 2252254, 3496695, 3496695, 3496695, 3496695, 5355064, 3170637, 3226988, 2473051, 2223728]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 193275851, 193275851, 193275851, 193275851, 107168382, 107168382, 107168382, 107168382, 81541560, 123213798, 119726616, 157168149, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 1954356, 1954356, 1954356, 1954356, 3681522, 3681522, 3681522, 3681522, 4897367, 3178161, 3275780, 2451164, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 173295900, 170456466, 170456466, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 123213798, 119726616, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2195628, 2229916, 2229916, 2195628, 3681522, 3681522, 3681522, 3681522, 5273951, 3178161, 3275780, 2469264, 2242129]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 181806204, 181806204, 181806204, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 124993269, 121455724, 156544120, 171352131],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2408065, 3498166, 2092860, 2092860, 2092860, 2092860, 3498166, 3498166, 3498166, 3498166, 5108849, 3128347, 3227376, 2461554, 2219100]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 179757626, 179757626, 170456466, 170456466, 107168382, 107168383, 107168383, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2117598, 2117598, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 3178161, 3275780, 2463410, 2242129]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 170456466, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 156941204, 171869006],[2781030, 2781030, 2781030, 2781030, 2781030, 2753337, 2753337, 2229916, 2753337, 2753337, 2301285, 3106293, 2004727, 2004727, 2004727, 2004727, 3106293, 3106293, 3106293, 3106293, 4967259, 3097692, 3104968, 2454943, 2212859]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 123213798, 119726616, 155637423, 169722927],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 2661607, 3681522, 2318415, 2318415, 2318415, 2318415, 3681522, 3681522, 3681522, 3681522, 5443752, 3178161, 3275780, 2476651, 2242129]⟩]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 111356669233426445 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 111356669233426445 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 111356669233426445 ≤ 113702923764851810 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23198158660,490879384,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847517950299,82298678786,11483654077,0],
![0,0,0,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,426450066990,75037468764,451355950],
![6101699898751,0,0,1211115626],
![0,0,0,0],
![42442277363392,640662432482,29022546304,0],
![17341332898281,217212481622,24064655969,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460038998664,100579338287,18187429781,460105072]
  | some i => match i.val with
    | 1 => ![440573235201,125560407738,17855843010,406453841]
    | 3 => ![440573235201,125560407738,17855843010,406453841]
    | 4 => ![440573235201,125560407738,17855843010,406453841]
    | 5 => ![1397962934263,100536561657,17825828318,482264553]
    | 7 => ![1471277540607,100995675607,18357790258,456657605]
    | 9 => ![1418053164962,100536561657,17842443604,474611815]
    | 10 => ![1529883263526,100675279542,18620952163,446731392]
    | 12 => ![1385448180863,100805464152,20961751458,487031653]
    | 13 => ![1821478044281,100536561657,17825828318,468239289]
    | 15 => ![1461524159117,100536561657,17825828318,468239289]
    | 16 => ![1605388357360,101879392092,19381727444,429253068]
    | 17 => ![1577940539124,100536561657,17825828318,468239289]
    | 18 => ![1746339072309,103427523469,23001087181,403830780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,125529500467,17850482923,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168383, 169767924, 169767924, 169767924, 169767924, 107168383, 107168382, 107168383, 107168383, 74947391, 127199362, 123599381, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 3066591, 3167367, 2385142, 2169861]⟩,
⟨49888,100970662457,12822358504,0,0,0,0,[117673911, 117673911, 117673911, 117673911, 117673911, 126795589, 126795589, 137545591, 126795589, 126795589, 152754256, 109081456, 170456466, 170456466, 173837261, 173837261, 109081456, 109081456, 109081456, 109081456, 76088874, 127844793, 124226544, 161354886, 176020637],[3333243, 3333243, 3333243, 3333243, 3333243, 3077894, 3077894, 2827751, 3077894, 3077894, 2524655, 3615017, 2229916, 2229916, 2189091, 2189091, 3615017, 3615017, 3615017, 3615017, 5263448, 3048523, 3149811, 2381456, 2162725]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841373, 123841372, 150158328, 107168382, 170883044, 170883044, 170883044, 170883044, 107168383, 107168383, 107168383, 107168383, 75260192, 127199363, 123618970, 161194155, 175448167],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2567877, 3681522, 2224765, 2224765, 2224765, 2224765, 3681522, 3681522, 3681522, 3681522, 5320760, 3066590, 3166819, 2384132, 2169638]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 155612677, 109896842, 170456466, 177090198, 177090198, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 127394374, 124505412, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3586672, 2229916, 2149809, 2149809, 2149809, 3586672, 3586672, 3586672, 3586672, 5200341, 3061131, 3142004, 2378509, 2159552]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 156550368, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 127577390, 127296891, 161095692, 176673779],[3554955, 3554955, 3554955, 3554955, 3554955, 3211255, 3211255, 2461450, 3211255, 3211255, 2594355, 3497656, 2252946, 2252946, 2252946, 2252946, 3497656, 3497656, 3497656, 3497656, 5355965, 3056008, 3063860, 2385771, 2154838]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 170456466, 193275227, 193275227, 170456466, 107168382, 107168382, 107168382, 107168382, 81541385, 127199363, 123599381, 162412448, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240267, 3681522, 2229916, 1954363, 1954363, 2229916, 3681522, 3681522, 3681522, 3681522, 4897377, 3066590, 3167367, 2363848, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 173295900, 173295900, 173295900, 173295900, 107168383, 107168382, 107168383, 107168383, 75937018, 127199363, 123599381, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2195628, 2195628, 2195628, 2195628, 3681522, 3681522, 3681522, 3681522, 5273951, 3066590, 3167367, 2381946, 2169861]⟩,
⟨48940,101854166901,13016188099,0,0,0,0,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 181281110, 170456466, 170456466, 112763797, 112763797, 112763797, 112763797, 78176936, 129087136, 125433726, 161759884, 177158072],[3032975, 3032975, 3032975, 3032975, 3032975, 2900341, 2900341, 2663693, 2900341, 2900341, 2415747, 3487007, 2099201, 2099201, 2229916, 2229916, 3487007, 3487007, 3487007, 3487007, 5119036, 3013745, 3116017, 2374713, 2148989]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 127199363, 123599381, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2117598, 2117598, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 3066590, 3167367, 2376093, 2169861]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 129701191, 162185537, 177575790],[2781030, 2781030, 2781030, 2781030, 2781030, 2728569, 2728569, 2218130, 2728569, 2728569, 2301285, 3106293, 2229916, 2004727, 2004727, 2229916, 3106293, 3106293, 3106293, 3106293, 4967259, 2984840, 2999982, 2367626, 2143945]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 152206122, 108009761, 170456466, 170456466, 173213473, 170456466, 108009761, 108009761, 108009761, 108009761, 75913897, 127259499, 124025695, 161320947, 175831393],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 2533781, 3652273, 2229916, 2229916, 2196623, 2229916, 3652273, 3652273, 3652273, 3652273, 5275550, 3064907, 3155433, 2382021, 2165010]⟩]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 113837423104172618 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 113837423104172618 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 113837423104172618 ≤ 116212278644614453 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867841732462,82341163218,11483654077,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,220956758482,75037468764,1519046073],
![6101699898751,205493308509,0,0],
![42442277363392,0,0,143425502],
![0,857874914103,53087202272,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605530546,100536561657,17816426148,514016853]
  | some i => match i.val with
    | 1 => ![440573235200,125602068872,17846440838,406453841]
    | 3 => ![440573235200,125602068872,17846440838,406453841]
    | 4 => ![440573235200,125602068872,17846440838,406453841]
    | 5 => ![1418286618276,100536561657,17816426148,474522881]
    | 7 => ![1486038412925,101001392608,18355012778,456810324]
    | 9 => ![1438377180114,100540479380,17833041435,467774473]
    | 10 => ![1529883263525,100717763973,18611549992,446731392]
    | 12 => ![1386197058964,100806869553,20945465267,486746488]
    | 13 => ![1821489303022,100536561657,17816426148,468239289]
    | 15 => ![1461524159116,100536561657,17816426148,468239289]
    | 16 => ![1614848349292,101802353165,19283061656,431212466]
    | 17 => ![1577940539123,100536561657,17816426148,468239289]
    | 18 => ![1746339072308,103427523469,23365290670,407496435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170456466, 170896000, 107168383, 107168383, 107168383, 107168383, 75263826, 127199362, 123599381, 161194860, 175429710],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 2567687, 3681522, 2224608, 2224608, 2229916, 2224608, 3681522, 3681522, 3681522, 3681522, 5320509, 3066591, 3167367, 2384120, 2169861]⟩,
⟨49888,100976378087,12821120223,0,0,0,0,[118854514, 118854514, 118854514, 118854514, 118854514, 126486829, 126486829, 137593930, 126486829, 126486829, 153474206, 109105278, 174656577, 174656577, 170456466, 174656577, 109105278, 109105278, 109105278, 109105278, 76318699, 127852830, 124234353, 161399462, 176027996],[3300194, 3300194, 3300194, 3300194, 3300194, 3086537, 3086537, 2826690, 3086537, 3086537, 2512668, 3614189, 2179197, 2179197, 2229916, 2179197, 3614189, 3614189, 3614189, 3614189, 5247553, 3048298, 3149592, 2380714, 2162636]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 172011120, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 127204870, 123618970, 161255531, 175448167],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 2551372, 3679445, 2211143, 2211143, 2211143, 2229916, 3679445, 3679445, 3679445, 3679445, 5298876, 3066436, 3166819, 2383110, 2169638]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 155612677, 109932106, 170456466, 177090198, 170456466, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2229916, 2149809, 2229916, 2229916, 3585446, 3585446, 3585446, 3585446, 5200341, 3059459, 3142004, 2378509, 2159552]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 127579366, 127288775, 161097953, 176675651],[3552873, 3552873, 3552873, 3552873, 3552873, 3241670, 3241670, 2462287, 3241670, 3241670, 2593747, 3496695, 2252254, 2252254, 2252254, 2252254, 3496695, 3496695, 3496695, 3496695, 5355064, 3055953, 3064088, 2385734, 2154815]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729133, 133663588, 123729133, 123729133, 169835332, 107168382, 193275851, 193275851, 193275851, 170456466, 107168382, 107168382, 107168382, 107168383, 81541560, 127199363, 123599381, 162412482, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240258, 3681522, 1954356, 1954356, 1954356, 2229916, 3681522, 3681522, 3681522, 3681522, 4897367, 3066590, 3167367, 2363847, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729132, 133663588, 123729133, 123729133, 152278552, 107168382, 170456466, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2229916, 2195628, 2195628, 2195628, 3681522, 3681522, 3681522, 3681522, 5273951, 3066591, 3167367, 2381946, 2169861]⟩,
⟨48940,101777146459,13032209199,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 170456466, 170456466, 170456466, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 128978833, 125328489, 161788452, 177058914],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2408065, 3498166, 2229916, 2229916, 2229916, 2092860, 3498166, 3498166, 3498166, 3498166, 5108849, 3016777, 3118963, 2374237, 2150187]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2117598, 2117598, 2117598, 3681522, 3681522, 3681522, 3681522, 5148592, 3066591, 3167367, 2376093, 2169861]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 174158851, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 130141658, 162185537, 177575790],[2781030, 2781030, 2781030, 2781030, 2781030, 2753337, 2753337, 2185207, 2753337, 2753337, 2301285, 3106293, 2004727, 2004727, 2004727, 2229916, 3106293, 3106293, 3106293, 3106293, 4967259, 2984840, 2990311, 2367626, 2143945]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 127199362, 123599381, 160881756, 175429710],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 2661607, 3681522, 2318415, 2318415, 2318415, 2318415, 3681522, 3681522, 3681522, 3681522, 5443752, 3066591, 3167367, 2389333, 2169861]⟩]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 113386952976521642 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 113386952976521642 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 113386952976521642 ≤ 115733207507947007 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![128954230426,2387975508,0,606746732],
![0,61888236879,9981956980,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,400464109828,66866832610,1893548478],
![4093671169650,0,0,0],
![42880160894602,0,0,0],
![0,698669431713,34371051547,0],
![16794677047302,203256390385,23251146087,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322598931,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573224778,123385315426,18346722392,406453817]
    | 3 => ![437032890270,123385315426,18346722392,409963737]
    | 4 => ![437032890270,123385315426,18346722392,409963737]
    | 5 => ![1397962799898,100536561657,18316708228,482264553]
    | 7 => ![1410503051036,100536561657,18316708228,477487724]
    | 9 => ![1293878384312,100540479380,18333323514,522375996]
    | 10 => ![1529883460300,100717763973,19085207323,446730700]
    | 12 => ![1360314682387,101887739752,21643222523,496605455]
    | 13 => ![1820891130803,100536561657,18316708228,473440629]
    | 15 => ![1461524024752,100536561657,18316708228,473440629]
    | 16 => ![1614559130184,102042879701,19551159125,436309033]
    | 17 => ![1577940735899,100536561657,18316708228,473440629]
    | 18 => ![1731807419251,103995737161,23857782673,384499541]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 115463910, 112196064, 154358917, 169722927],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 4085772, 4480218, 3568409, 3568409, 3568409, 3568409, 4480218, 4480218, 4480218, 4480218, 6247857, 3395109, 3506743, 2497938, 2242129]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 3219284, 3885533, 2805745, 2805745, 2805745, 2805745, 3885533, 3885533, 3885533, 3885533, 5546732, 3395109, 3506743, 2472460, 2242129]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 115463910, 112196064, 155927022, 169722927],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 3202163, 3885533, 2790463, 2790463, 2790463, 2790463, 3885533, 3885533, 3885533, 3885533, 5531193, 3395109, 3506743, 2471829, 2242129]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 115467806, 112215653, 155574830, 169741384],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3361396, 3883007, 2932589, 2932589, 2932589, 2932589, 3883007, 3883007, 3883007, 3883007, 5675712, 3395000, 3506062, 2477693, 2241822]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3780632, 2644979, 2644979, 2644979, 2644979, 3780632, 3780632, 3780632, 3780632, 5383258, 3390065, 3475246, 2465826, 2228465]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116118291, 155775459, 170904177],[3624836, 3624836, 3624836, 3624836, 3624836, 3008778, 3008778, 2438291, 3008778, 3008778, 3270688, 3590531, 2851626, 2851626, 2851626, 2851626, 3590531, 3590531, 3590531, 3590531, 5593386, 3357499, 3376790, 2474352, 2224510]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 133663588, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 115463910, 112196064, 157166343, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2912984, 3885533, 2370339, 2370339, 2370339, 2370339, 3885533, 3885533, 3885533, 3885533, 5066226, 3395109, 3506743, 2451194, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3395109, 3506743, 2469264, 2242129]⟩,
⟨48940,102017615283,12982189035,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 132308937, 106207297, 150570097, 150570097, 150570097, 150570097, 106207297, 106207297, 106207297, 106207297, 75727992, 116961671, 113651436, 156543246, 171094210],[3012441, 3012441, 3012441, 3012441, 3012441, 2948016, 2948016, 2715196, 2948016, 2948016, 2942726, 3714933, 2561021, 2561021, 2561021, 2561021, 3714933, 3714933, 3714933, 3714933, 5288407, 3353181, 3456149, 2461569, 2222215]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463910, 112196064, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3395109, 3506743, 2463410, 2242129]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 174102110, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 118903435, 118729174, 156897321, 171832686],[2806548, 2806548, 2806548, 2806548, 2806548, 2571839, 2571839, 2185892, 2571839, 2571839, 2817170, 3330077, 2452666, 2452666, 2452666, 2452666, 3330077, 3330077, 3330077, 3330077, 5162153, 3298824, 3303702, 2455674, 2213297]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 117391836, 114069425, 156056331, 171136641],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 3143699, 3670609, 2738281, 2738281, 2738281, 2738281, 3670609, 3670609, 3670609, 3670609, 5478131, 3341139, 3441619, 2469676, 2221703]⟩]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 111955130835248376 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 111955130835248376 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 111955130835248376 ≤ 114401817106531575 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![128954230426,2387975508,1193404937,1455109],
![0,61888236879,8788552044,605291625],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,253769681337,0,454016864],
![4093671169651,146694428491,66866832610,1285935837],
![0,0,0,153595779],
![40792185222082,714504885667,29174132697,0],
![16137207159945,187420936430,22270812426,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322609975,111502783733,19932413319,462165166]
  | some i => match i.val with
    | 1 => ![440573240757,123953488137,18346722392,406453817]
    | 3 => ![437032901314,124262124484,18346722392,409963737]
    | 4 => ![437032901314,124262124484,18346722392,409963737]
    | 5 => ![1397962815878,100536561657,18316708253,482264553]
    | 7 => ![1410503067016,100536561657,18316708253,477487724]
    | 9 => ![1293878400292,100540479380,18333323539,522375996]
    | 10 => ![1529883476280,100717763973,19085207348,446730698]
    | 12 => ![1360314693431,101887739752,21643206385,496605455]
    | 13 => ![1820891146783,100536561657,18316708253,473440627]
    | 15 => ![1461524040732,100536561657,18316708253,473440627]
    | 16 => ![1581563417510,102441577678,19877897948,429136860]
    | 17 => ![1577940751878,100536561657,18316708253,473440627]
    | 18 => ![1731807430295,103995737161,22770739440,384499585]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 115463910, 112196064, 148053490, 162860960],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 4085772, 4480218, 3568409, 3568409, 3568409, 3568409, 4480218, 4480218, 4480218, 4480218, 6247857, 3395109, 3506743, 2602922, 2356380]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 3219284, 3885533, 2805745, 2805745, 2805745, 2805745, 3885533, 3885533, 3885533, 3885533, 5546732, 3395109, 3506743, 2577444, 2356380]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 115463910, 112196064, 149621595, 162860960],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 3202163, 3885533, 2790463, 2790463, 2790463, 2790463, 3885533, 3885533, 3885533, 3885533, 5531193, 3395109, 3506743, 2576813, 2356380]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 115467806, 112215653, 149269403, 162879417],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3361396, 3883007, 2932589, 2932589, 2932589, 2932589, 3883007, 3883007, 3883007, 3883007, 5675712, 3395000, 3506062, 2582677, 2356073]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3780632, 2644979, 2644979, 2644979, 2644979, 3780632, 3780632, 3780632, 3780632, 5383258, 3390065, 3475246, 2570811, 2342166]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116118291, 149470032, 164042210],[3624836, 3624836, 3624836, 3624836, 3624836, 3008778, 3008778, 2438291, 3008778, 3008778, 3270688, 3590531, 2851626, 2851626, 2851626, 2851626, 3590531, 3590531, 3590531, 3590531, 5593386, 3357499, 3376790, 2579337, 2336712]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729133, 123729133, 133663588, 123729133, 123729133, 142372483, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 115463910, 112196064, 150860916, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721773, 3885533, 2370339, 2370339, 2370339, 2370339, 3885533, 3885533, 3885533, 3885533, 5066226, 3395109, 3506743, 2556179, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3395109, 3506743, 2574248, 2356380]⟩,
⟨48940,102416217595,12899275363,0,0,0,0,[126494678, 126494678, 126494678, 126494678, 126494678, 134275186, 134275186, 145056405, 134275186, 134275186, 130699623, 107382336, 148738667, 148738667, 148738667, 148738667, 107382336, 107382336, 107382336, 107382336, 75214260, 117358105, 114036649, 150138176, 164595199],[3086317, 3086317, 3086317, 3086317, 3086317, 2899556, 2899556, 2662845, 2899556, 2899556, 2978060, 3674085, 2591514, 2591514, 2591514, 2591514, 3674085, 3674085, 3674085, 3674085, 5323937, 3342084, 3442758, 2568212, 2327505]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463910, 112196064, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3395109, 3506743, 2568394, 2356380]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 166169509, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 118903435, 117447610, 150591894, 164970719],[2806548, 2806548, 2806548, 2806548, 2806548, 2571839, 2571839, 2301293, 2571839, 2571839, 2817170, 3330077, 2452666, 2452666, 2452666, 2452666, 3330077, 3330077, 3330077, 3330077, 5162153, 3298824, 3339578, 2560658, 2321253]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 117391836, 114069425, 149750904, 164274674],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 3143699, 3670609, 2738281, 2738281, 2738281, 2738281, 3670609, 3670609, 3670609, 3670609, 5478131, 3341139, 3441619, 2574660, 2332842]⟩]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 110009048544105567 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 110009048544105567 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 110009048544105567 ≤ 112455734815388766 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41312798189,0,685815684],
![0,0,8233817692,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2019441880940,301467636959,0,1992257492],
![3491344688470,115794606644,58637477778,0],
![41655117377370,0,0,196482865],
![0,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322609975,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573240757,123385315426,18346722392,406453817]
    | 3 => ![437032901314,123385315426,18346722392,409963737]
    | 4 => ![437032901314,123385315426,18346722392,409963737]
    | 5 => ![1397962815878,100536561657,18316708254,482264553]
    | 7 => ![1410503067016,100536561657,18316708254,477487724]
    | 9 => ![1293878400292,100540479380,18333323540,522375996]
    | 10 => ![1529883476280,100717763973,19085207349,460546228]
    | 12 => ![1357308372087,102013292178,21679566101,497750639]
    | 13 => ![1820891146783,100536561657,18316708254,468239088]
    | 15 => ![1461524040732,100536561657,18316708254,468239088]
    | 16 => ![1658425189689,101703822376,19116775224,445844000]
    | 17 => ![1577940751878,100536561657,18316708254,468239088]
    | 18 => ![1731807430295,103995737161,23857785600,384499541]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 103358206, 100432974, 148053490, 162860960],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 4384183, 4151242, 3822276, 3822276, 3822276, 3822276, 4151242, 4151242, 4151242, 4151242, 6681394, 3818318, 3941953, 2602922, 2356380]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729133, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 3395352, 4151242, 2962897, 2962897, 2962897, 2962897, 4151242, 4151242, 4151242, 4151242, 5887095, 3818318, 3941953, 2577444, 2356380]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481128, 95481128, 95481128, 95481128, 68493359, 103358207, 100432974, 149621595, 162860960],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 3378231, 4151242, 2947615, 2947615, 2947615, 2947615, 4151242, 4151242, 4151242, 4151242, 5869376, 3818318, 3941953, 2576813, 2356380]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 103378366, 100452563, 149269403, 162879417],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3569922, 4150644, 3110998, 3110998, 3110998, 3110998, 4150644, 4150644, 4150644, 4150644, 6034162, 3817466, 3941125, 2582677, 2356073]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 104290628, 101339006, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3215235, 4123580, 2802130, 2802130, 2802130, 2802130, 4123580, 4123580, 4123580, 4123580, 5706197, 3781563, 3903659, 2570811, 2342166]⟩,
⟨51784,101988034859,13129712534,0,0,0,0,[108558562, 108558562, 108558562, 108558562, 108558562, 129133696, 129133696, 158206649, 129133696, 129133696, 113472345, 100815020, 129133696, 129133696, 129133696, 129133696, 100815020, 100815020, 100815020, 100815020, 67665132, 106771602, 104398068, 149460953, 164034696],[3633195, 3633195, 3633195, 3633195, 3633195, 3012441, 3012441, 2433874, 3012441, 3012441, 3462375, 3925806, 3012441, 3012441, 3012441, 3012441, 3925806, 3925806, 3925806, 3925806, 5944539, 3695316, 3777828, 2579488, 2336838]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 133663588, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 103358207, 100432974, 150860916, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2912984, 4151242, 2489512, 2489512, 2489512, 2489512, 4151242, 4151242, 4151242, 4151242, 5346850, 3818318, 3941953, 2556179, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729133, 133663588, 123729133, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3308569, 4151242, 2885437, 2885437, 2885437, 2885437, 4151242, 4151242, 4151242, 4151242, 5797286, 3818318, 3941953, 2574248, 2356380]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 104328929, 101376224, 150370289, 163749710],[2935411, 2935411, 2935411, 2935411, 2935411, 3012441, 3012441, 2784795, 3012441, 3012441, 3039730, 4029636, 2645481, 2645481, 2645481, 2645481, 4029636, 4029636, 4029636, 4029636, 5546910, 3780231, 3902086, 2564348, 2341583]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3149620, 4151242, 2743565, 2743565, 2743565, 2743565, 4151242, 4151242, 4151242, 4151242, 5646645, 3818318, 3941953, 2568394, 2356380]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 174102110, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 110081601, 106966084, 150591894, 164970719],[2806548, 2806548, 2806548, 2806548, 2806548, 2571839, 2571839, 2185892, 2571839, 2571839, 2955262, 3697607, 2571839, 2571839, 2571839, 2571839, 3697607, 3697607, 3697607, 3697607, 5455976, 3580249, 3688555, 2560658, 2321253]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 105286132, 102306335, 149750904, 164274674],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 3909722, 2895432, 2895432, 2895432, 2895432, 3909722, 3909722, 3909722, 3909722, 5808874, 3746956, 3862775, 2574660, 2332842]⟩]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 107804390987712669 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 107804390987712669 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 107804390987712669 ≤ 110251077258995868 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3579742425,331529165,685815684],
![0,37733055765,7902288527,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2019441880940,301467636959,61609504300,2063157322],
![3491344688470,115788039371,0,0],
![0,0,0,0],
![43743093049890,704841279408,41376519145,0],
![16794677047302,203256390385,23251146087,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322598930,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573224777,123385315426,18346722392,406453817]
    | 3 => ![437032890269,123385315426,18346722392,409963737]
    | 4 => ![437032890269,123385315426,18346722392,409963737]
    | 5 => ![1397962799897,100536561657,18316708228,482264553]
    | 7 => ![1410503051035,100536561657,18316708228,477487724]
    | 9 => ![1293878384311,100540479380,18333323514,522375996]
    | 10 => ![1529883460299,100717763973,19085207323,460546228]
    | 12 => ![1336611795058,102877604556,21929880890,505634278]
    | 13 => ![1820891130802,100536561657,18316708228,468238805]
    | 15 => ![1461524024751,100536561657,18316708228,468238805]
    | 16 => ![1658425173708,102628563411,19116775198,445844000]
    | 17 => ![1577940735898,100536561657,18316708228,468238805]
    | 18 => ![1680651585027,105996030019,24420605631,396806601]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 103407876, 103936882, 154358917, 169722927],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 4384183, 4151242, 3822276, 3822276, 3822276, 3822276, 4151242, 4151242, 4151242, 4151242, 6681394, 3816219, 3793860, 2497938, 2242129]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481128, 95481128, 95481128, 68298113, 103936882, 103936882, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 3395352, 4151242, 2962897, 2962897, 2962897, 2962897, 4151242, 4151242, 4151242, 4151242, 5887095, 3793860, 3793860, 2472460, 2242129]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481128, 95481128, 95481128, 95481128, 68493359, 103936882, 103936882, 155927022, 169722927],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 3378231, 4151242, 2947615, 2947615, 2947615, 2947615, 4151242, 4151242, 4151242, 4151242, 5869376, 3793860, 3793860, 2471829, 2242129]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 103944369, 103956471, 155574830, 169741384],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3569922, 4150644, 3110998, 3110998, 3110998, 3110998, 4150644, 4150644, 4150644, 4150644, 6034162, 3793600, 3793179, 2477693, 2241822]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 104283176, 104842913, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3215235, 4123580, 2802130, 2802130, 2802130, 2802130, 4123580, 4123580, 4123580, 4123580, 5706197, 3781822, 3762364, 2465826, 2228465]⟩,
⟨51784,102852139852,12936912303,0,0,0,0,[106903234, 106903234, 106903234, 106903234, 106903234, 127984928, 127984928, 160033207, 127984928, 127984928, 112462900, 103936882, 127984928, 127984928, 127984928, 127984928, 103936882, 103936882, 103936882, 103936882, 67342894, 108410833, 108197068, 155703879, 170844934],[3690740, 3690740, 3690740, 3690740, 3690740, 3044600, 3044600, 2403462, 3044600, 3044600, 3497467, 3793860, 3044600, 3044600, 3044600, 3044600, 3793860, 3793860, 3793860, 3793860, 5973782, 3638331, 3645762, 2475544, 2225225]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 103936882, 103936882, 157166343, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2859865, 4151242, 2489512, 2489512, 2489512, 2489512, 4151242, 4151242, 4151242, 4151242, 5346850, 3793860, 3793860, 2451194, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729132, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3308569, 4151242, 2885437, 2885437, 2885437, 2885437, 4151242, 4151242, 4151242, 4151242, 5797286, 3793860, 3793860, 2469264, 2242129]⟩,
⟨48940,102603158462,12860389603,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 107934892, 104880131, 156675716, 170611677],[2935411, 2935411, 2935411, 2935411, 2935411, 3012441, 3012441, 2784795, 3012441, 3012441, 3039730, 4029636, 2645481, 2645481, 2645481, 2645481, 4029636, 4029636, 4029636, 4029636, 5546910, 3654876, 3761070, 2459363, 2228042]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3149620, 4151242, 2743565, 2743565, 2743565, 2743565, 4151242, 4151242, 4151242, 4151242, 5646645, 3793860, 3793860, 2463410, 2242129]⟩,
⟨50132,105969817072,11725709437,0,0,0,0,[134419814, 134419814, 134419814, 134419814, 134419814, 147080934, 147080934, 178209299, 147080934, 147080934, 129242940, 111659002, 147080934, 147080934, 147080934, 147080934, 111659002, 111659002, 111659002, 111659002, 72699482, 114370434, 111133535, 156742837, 171704827],[2896380, 2896380, 2896380, 2896380, 2896380, 2619115, 2619115, 2136295, 2619115, 2619115, 3010043, 3525413, 2619115, 2619115, 2619115, 2619115, 3525413, 3525413, 3525413, 3525413, 5519367, 3431155, 3543680, 2458246, 2214841]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 108892094, 105810243, 156056331, 171136641],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 3909722, 2895432, 2895432, 2895432, 2895432, 3909722, 3909722, 3909722, 3909722, 5808874, 3621600, 3728736, 2469676, 2221703]⟩]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 109892464883827296 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 109892464883827296 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 109892464883827296 ≤ 112339151155110495 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23191727386,492302680,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![285047531125,1930934183,9981956980,606746732],
![0,62309225046,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,251588282382,0,453719650],
![4093671169650,148875827446,66866832610,1439828829],
![0,0,0,0],
![42880160894602,901925822097,57622197632,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039195438,100585769560,18186007013,460872797]
  | some i => match i.val with
    | 1 => ![440573468959,126443523440,17854419713,406453841]
    | 3 => ![440573468959,126443523440,17854419713,406453841]
    | 4 => ![440573468959,126443523440,17854419713,406453841]
    | 5 => ![1397962799898,100536561657,17824405549,482264553]
    | 7 => ![1472410896594,101148868402,18326200351,456309292]
    | 9 => ![1418053361736,100536561657,17841020836,474612506]
    | 10 => ![1529883460300,100681710815,18619528867,446730700]
    | 12 => ![1359774552787,101882577176,20046885419,496811279]
    | 13 => ![1821479896753,100536561657,17824405549,473440629]
    | 15 => ![1461524024752,100536561657,17824405549,473440629]
    | 16 => ![1605424979474,102435490301,19380607148,429246406]
    | 17 => ![1577940735899,100536561657,17824405549,473440629]
    | 18 => ![1750016691099,103283713734,23330118389,403167432]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125535805597,17849059968,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,125535805597,17849059968,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,125535805597,17849059968,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 3219284, 3885533, 2805745, 2805745, 2805745, 2805745, 3885533, 3885533, 3885533, 3885533, 5546732, 3395109, 3506743, 2472460, 2242129]⟩,
⟨49888,101123818495,12789177533,0,0,0,0,[117764572, 117764572, 117764572, 117764572, 117764572, 126858505, 126858505, 137325447, 126858505, 126858505, 125375868, 103572475, 142680132, 142680132, 142680132, 142680132, 103572475, 103572475, 103572475, 103572475, 73514791, 116072739, 112787661, 156113976, 170280343],[3330705, 3330705, 3330705, 3330705, 3330705, 3076132, 3076132, 2832585, 3076132, 3076132, 3117637, 3809262, 2715018, 2715018, 2715018, 2715018, 3809262, 3809262, 3809262, 3809262, 5454477, 3378066, 3486177, 2468716, 2232849]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 122724653, 101767890, 139662999, 139662999, 139662999, 139662999, 101767891, 101767891, 101767891, 101767891, 72668460, 115463910, 112215653, 155949823, 169741384],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 3191854, 3885533, 2781262, 2781262, 2781262, 2781262, 3885533, 3885533, 3885533, 3885533, 5521836, 3395109, 3506062, 2471449, 2241822]⟩,
⟨58946,100656772999,18614014896,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 128179003, 104148907, 145870153, 145870153, 145870153, 145870153, 104148907, 104148907, 104148907, 104148907, 74409618, 115608235, 113102096, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3786490, 2644979, 2644979, 2644979, 2644979, 3786490, 3786490, 3786490, 3786490, 5383258, 3391069, 3475246, 2465826, 2228465]⟩,
⟨51784,101857351221,13158870838,0,0,0,0,[108755803, 108755803, 108755803, 108755803, 108755803, 120606584, 120606584, 149884602, 120606584, 120606584, 119882180, 109761699, 136428210, 136428210, 136428210, 136428210, 109761699, 109761699, 109761699, 109761699, 71761075, 116802280, 114816676, 155773827, 170902827],[3626338, 3626338, 3626338, 3626338, 3626338, 3251147, 3251147, 2572434, 3251147, 3251147, 3271425, 3591370, 2852284, 2852284, 2852284, 2852284, 3591370, 3591370, 3591370, 3591370, 5594055, 3357643, 3415642, 2474380, 2224526]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142401192, 101767890, 162055276, 162055276, 162055276, 162055276, 101767890, 101767890, 101767890, 101767890, 78949680, 115463910, 112196064, 157168121, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721143, 3885533, 2369795, 2369795, 2369795, 2369795, 3885533, 3885533, 3885533, 3885533, 5065592, 3395109, 3506743, 2451165, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3395109, 3506743, 2469264, 2242129]⟩,
⟨48940,102410131679,12900541300,0,0,0,0,[128403152, 128403152, 128403152, 128403152, 128403152, 134241487, 134241487, 145020000, 134241487, 134241487, 131863440, 107364396, 150063113, 150063113, 150063113, 150063113, 107364396, 107364396, 107364396, 107364396, 75585778, 117352052, 114030767, 156515662, 171451625],[3032892, 3032892, 3032892, 3032892, 3032892, 2900296, 2900296, 2663644, 2900296, 2900296, 2952508, 3674708, 2569462, 2569462, 2569462, 2569462, 3674708, 3674708, 3674708, 3674708, 5298243, 3342253, 3442963, 2462028, 2217899]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463911, 112196064, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3395109, 3506743, 2463410, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 173844055, 142267070, 142267070, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 118687484, 156952311, 171878198],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2189009, 2724087, 2724087, 2797670, 3384609, 2435837, 2435837, 2435837, 2435837, 3384609, 3384609, 3384609, 3384609, 5142545, 3318643, 3304869, 2454758, 2212748]⟩,
⟨51867,100560854764,17554741609,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 124772447, 102837495, 141993428, 141993428, 141993428, 141993428, 102837495, 102837495, 102837495, 102837495, 73322165, 115512839, 112622379, 156076615, 170124610],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 3134529, 3840326, 2730095, 2730095, 2730095, 2730095, 3840326, 3840326, 3840326, 3840326, 5469808, 3393739, 3491923, 2469338, 2235441]⟩]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 110071182676987508 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 110071182676987508 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 110071182676987508 ≤ 112446038217429343 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305371313288,64276212386,1197402805,0],
![0,0,8784554176,606746732],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,400464109828,0,453728152],
![4093671169650,0,66866832610,1439820327],
![40792185222082,0,0,0],
![0,714351607926,51444945122,0],
![16137207159945,187574214173,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605412161,100536561657,17816426699,514016853]
  | some i => match i.val with
    | 1 => ![440573480003,125602068872,17846440838,406453841]
    | 3 => ![440573480003,125602068872,17846440838,406453841]
    | 4 => ![440573480003,125602068872,17846440838,406453841]
    | 5 => ![1418286831031,100536561657,17816426699,474523643]
    | 7 => ![1487281392053,101154582205,18322903524,456524467]
    | 9 => ![1438377061730,100540479380,17833041986,472863001]
    | 10 => ![1529883476280,100717763973,18611549992,446730699]
    | 12 => ![1360314693431,101887739752,21258447605,496605455]
    | 13 => ![1821489184637,100536561657,17816426699,473440628]
    | 15 => ![1461524040732,100536561657,17816426699,473440628]
    | 16 => ![1614848562047,102326198906,19283062207,431212466]
    | 17 => ![1577940751878,100536561657,17816426699,473440628]
    | 18 => ![1750016707078,103283713734,21728780698,406833088]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,125571151605,17841083007,135946601,2862858,100334165,3946129,[70999002, 70999001, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 115463911, 112196064, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767890, 139675955, 139675955, 139675955, 139675955, 101767890, 101767891, 101767891, 101767891, 72672094, 115463910, 112196064, 149645101, 162860960],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 3191535, 3885533, 2780977, 2780977, 2780977, 2780977, 3885533, 3885533, 3885533, 3885533, 5521547, 3395109, 3506743, 2576422, 2356380]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 126101147, 103589315, 143505513, 143505513, 143505513, 143505513, 103589315, 103589315, 103589315, 103589315, 73746317, 116078420, 112793182, 149853456, 163423577],[3297411, 3297411, 3297411, 3297411, 3297411, 3084606, 3084606, 2831834, 3084606, 3084606, 3097334, 3808550, 2696896, 2696896, 2696896, 2696896, 3808550, 3808550, 3808550, 3808550, 5436050, 3377907, 3485985, 2572953, 2347013]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 115467806, 112215653, 149705771, 162879417],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 3164105, 3883007, 2756494, 2756494, 2756494, 2756494, 3883007, 3883007, 3883007, 3883007, 5496651, 3395000, 3506062, 2575412, 2356073]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3780632, 2644979, 2644979, 2644979, 2644979, 3780632, 3780632, 3780632, 3780632, 5383258, 3390065, 3475246, 2570811, 2342166]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 158784344, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116254488, 149470032, 164042210],[3624836, 3624836, 3624836, 3624836, 3624836, 3281886, 3281886, 2424255, 3281886, 3281886, 3270688, 3590531, 2851626, 2851626, 2851626, 2851626, 3590531, 3590531, 3590531, 3590531, 5593386, 3357499, 3372978, 2579337, 2336712]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767891, 162055806, 162055806, 162055806, 162055806, 101767891, 101767891, 101767891, 101767891, 78949828, 115463910, 112196064, 150862722, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721132, 3885533, 2369786, 2369786, 2369786, 2369786, 3885533, 3885533, 3885533, 3885533, 5065582, 3395109, 3506743, 2556149, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767891, 101767891, 101767891, 73345286, 115463910, 112196064, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3395109, 3506743, 2574248, 2356380]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 117243381, 113925172, 150238693, 164490164],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2942416, 3685906, 2560753, 2560753, 2560753, 2560753, 3685906, 3685906, 3685906, 3685906, 5288095, 3345295, 3446633, 2566539, 2329254]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767891, 101767891, 75157854, 115463910, 112196064, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3395109, 3506743, 2568394, 2356380]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 162216607, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 116808993, 150646884, 165016231],[2774572, 2774572, 2774572, 2774572, 2774572, 2748855, 2748855, 2367108, 2748855, 2748855, 2797670, 3384609, 2435837, 2435837, 2435837, 2435837, 3384609, 3384609, 3384609, 3384609, 5142545, 3318643, 3357455, 2559742, 2320495]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767891, 133921104, 133921104, 133921104, 133921104, 101767891, 101767891, 101767891, 101767891, 71057811, 115463910, 112196064, 149331996, 162860960],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 3333097, 3885533, 2907330, 2907330, 2907330, 2907330, 3885533, 3885533, 3885533, 3885533, 5650028, 3395109, 3506743, 2581635, 2356380]⟩]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 107457701399101014 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 107457701399101014 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 107457701399101014 ≤ 109803955930526379 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813427,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305371313288,64276212386,9981956980,0],
![0,0,0,606746732],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,251552927891,66866832610,453728152],
![4093671169651,148911181937,0,1286224549],
![0,0,0,153595779],
![42880160894602,698516153971,57622197632,0],
![16794677047302,203409668127,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605396179,100536561657,17816426674,514016853]
  | some i => match i.val with
    | 1 => ![440573468958,126478877931,17846440838,406453841]
    | 3 => ![440573468958,126478877931,17846440838,406453841]
    | 4 => ![440573468958,126478877931,17846440838,406453841]
    | 5 => ![1418286815049,100536561657,17816426674,474523643]
    | 7 => ![1487281376071,101154582205,18322903499,456524467]
    | 9 => ![1438377045748,100540479380,17833041961,472863001]
    | 10 => ![1529883460298,100717763973,18611549992,446730699]
    | 12 => ![1360314682385,101887739752,20045615833,496605455]
    | 13 => ![1821489168655,100536561657,17816426674,473440628]
    | 15 => ![1461524024750,100536561657,17816426674,473440628]
    | 16 => ![1614848546066,102326198906,19283062182,431212466]
    | 17 => ![1577940735897,100536561657,17816426674,473440628]
    | 18 => ![1750016691097,103283713734,23324813051,406833088]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,125571151605,17841083007,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,125571151605,17841083007,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767891, 139675955, 139675955, 139675955, 139675955, 101767891, 101767891, 101767891, 101767891, 72672094, 115463910, 112196064, 155950528, 169722927],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 3191535, 3885533, 2780977, 2780977, 2780977, 2780977, 3885533, 3885533, 3885533, 3885533, 5521547, 3395109, 3506743, 2471438, 2242129]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 126101147, 103589315, 143505513, 143505513, 143505513, 143505513, 103589315, 103589315, 103589315, 103589315, 73746317, 116078420, 112793182, 156158883, 170285544],[3297411, 3297411, 3297411, 3297411, 3297411, 3084606, 3084606, 2831834, 3084606, 3084606, 3097334, 3808550, 2696896, 2696896, 2696896, 2696896, 3808550, 3808550, 3808550, 3808550, 5436050, 3377907, 3485985, 2467969, 2232762]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 115467806, 112215653, 156011198, 169741384],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 3164105, 3883007, 2756494, 2756494, 2756494, 2756494, 3883007, 3883007, 3883007, 3883007, 5496651, 3395000, 3506062, 2470427, 2241822]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3780632, 2644979, 2644979, 2644979, 2644979, 3780632, 3780632, 3780632, 3780632, 5383258, 3390065, 3475246, 2465826, 2228465]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 149933566, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 114824586, 155775459, 170904177],[3624836, 3624836, 3624836, 3624836, 3624836, 3281886, 3281886, 2571619, 3281886, 3281886, 3270688, 3590531, 2851626, 2851626, 2851626, 2851626, 3590531, 3590531, 3590531, 3590531, 5593386, 3357499, 3415367, 2474352, 2224510]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767890, 162055806, 162055806, 162055806, 162055806, 101767890, 101767890, 101767890, 101767890, 78949828, 115463910, 112196064, 157168149, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721132, 3885533, 2369786, 2369786, 2369786, 2369786, 3885533, 3885533, 3885533, 3885533, 5065582, 3395109, 3506743, 2451164, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3395109, 3506743, 2469264, 2242129]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 117243381, 113925172, 156544120, 171352131],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2942416, 3685906, 2560753, 2560753, 2560753, 2560753, 3685906, 3685906, 3685906, 3685906, 5288095, 3345295, 3446633, 2461554, 2219100]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767891, 101767890, 101767890, 75157854, 115463910, 112196064, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3395109, 3506743, 2463410, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173863568, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 118690636, 156952311, 171878198],[2774572, 2774572, 2774572, 2774572, 2774572, 2748855, 2748855, 2188773, 2748855, 2748855, 2797670, 3384609, 2435837, 2435837, 2435837, 2435837, 3384609, 3384609, 3384609, 3384609, 5142545, 3318643, 3304781, 2454758, 2212748]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767890, 101767890, 101767890, 101767890, 71057811, 115463910, 112196064, 155637423, 169722927],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 3333097, 3885533, 2907330, 2907330, 2907330, 2907330, 3885533, 3885533, 3885533, 3885533, 5650028, 3395109, 3506743, 2476651, 2242129]⟩]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 109620648084313097 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 109620648084313097 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 109620648084313097 ≤ 111966902615738462 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23155674228,572337721,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41312798189,0,685815684],
![0,0,8233817692,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175535181639,298931601801,0,468540287],
![3491344688469,118330641801,58637477779,1720200070],
![41655117377370,0,0,0],
![0,719884695444,61422439242,0],
![16137207159945,188206407077,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039211419,100621822718,18105971996,464617959]
  | some i => match i.val with
    | 1 => ![440573480004,125921350584,17774384673,406453841]
    | 3 => ![440573480004,125921350584,17774384673,406453841]
    | 4 => ![440573480004,125921350584,17774384673,406453841]
    | 5 => ![1397962815879,100536561657,17744370533,482265375]
    | 7 => ![1467605747952,101110429921,18320743729,457783218]
    | 9 => ![1418053377717,100540479380,17760985819,474611815]
    | 10 => ![1529883476281,101043355252,18539493826,446728259]
    | 12 => ![1398665895512,100536561657,20739222560,481996791]
    | 13 => ![1821575612036,100536561657,17744370533,468239087]
    | 15 => ![1461524040733,100536561657,17744370533,468239087]
    | 16 => ![1614559146165,102033382592,19247725851,430406412]
    | 17 => ![1577940751879,100536561657,17744370533,468239087]
    | 18 => ![1750016707079,103283713734,22785856226,403167432]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5887095, 3818318, 3941953, 2577444, 2356380]⟩,
⟨49888,101085389237,12797503161,0,0,0,0,[117380254, 117380254, 117380254, 117380254, 117380254, 126591796, 126591796, 137869686, 126591796, 126591796, 111238727, 97553918, 126591796, 126591796, 126591796, 126591796, 97553918, 97553918, 97553918, 97553918, 69382431, 104057521, 101112497, 149794038, 163501221],[3341463, 3341463, 3341463, 3341463, 3341463, 3083599, 3083599, 2820635, 3083599, 3083599, 3540023, 4063636, 3083599, 3083599, 3083599, 3083599, 4063636, 4063636, 4063636, 4063636, 5788692, 3789666, 3913233, 2573942, 2345720]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 103378366, 100452563, 149644396, 162879417],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4150644, 3160593, 3160593, 3160593, 3160593, 4150644, 4150644, 4150644, 4150644, 5858708, 3817466, 3941125, 2576434, 2356073]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 104290628, 101339006, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3434430, 4073876, 2992356, 2992356, 2992356, 2992356, 4073876, 4073876, 4073876, 4073876, 5706197, 3781563, 3903659, 2570811, 2342166]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111866371, 111866371, 111866371, 111866371, 111866371, 122765261, 122765261, 155521121, 122765261, 122765261, 107876275, 95481128, 122765261, 122765261, 122765261, 122765261, 95481128, 95481128, 95481128, 95481128, 68309056, 103949432, 103964203, 149585848, 164138065],[3518204, 3518204, 3518204, 3518204, 3518204, 3190717, 3190717, 2478587, 3190717, 3190717, 3656914, 4151242, 3190717, 3190717, 3190717, 3190717, 4151242, 4151242, 4151242, 4151242, 5886102, 3793424, 3792910, 2577409, 2335116]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 103358207, 100432974, 150862983, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3030095, 4151242, 2636881, 2636881, 2636881, 2636881, 4151242, 4151242, 4151242, 4151242, 5346113, 3818318, 3941953, 2556144, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3550335, 4151242, 3093048, 3093048, 3093048, 3093048, 4151242, 4151242, 4151242, 4151242, 5797286, 3818318, 3941953, 2574248, 2356380]⟩,
⟨48940,102008120452,12984164064,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 133884505, 133884505, 144634356, 133884505, 133884505, 118406159, 100887586, 134748471, 134748471, 134748471, 134748471, 100887586, 100887586, 100887586, 100887586, 71670446, 105182230, 102205374, 150237819, 164530954],[3012441, 3012441, 3012441, 3012441, 3012441, 2908133, 2908133, 2672112, 2908133, 2908133, 3312745, 3922739, 2889164, 2889164, 2889164, 2889164, 3922739, 3922739, 3922739, 3922739, 5601268, 3750568, 3867042, 2566553, 2328575]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3362742, 4151242, 2933790, 2933790, 2933790, 2933790, 4151242, 4151242, 4151242, 4151242, 5646645, 3818318, 3941953, 2568394, 2356380]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 109199496, 106377107, 150646884, 165016231],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2229916, 2724087, 2724087, 3127798, 3758901, 2724087, 2724087, 2724087, 2724087, 3758901, 3758901, 3758901, 3758901, 5433411, 3610914, 3709030, 2559742, 2320495]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 103796938, 100859289, 149771188, 163262643],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 3552853, 4138226, 3095356, 3095356, 3095356, 3095356, 4138226, 4138226, 4138226, 4138226, 5799384, 3799775, 3923935, 2574323, 2349692]⟩]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 105705843033733496 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 105705843033733496 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 105705843033733496 ≤ 108080698574175331 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

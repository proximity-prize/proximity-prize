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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1],
![794839467060,82140247241,10665033501,576602593],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,390099699934,71735359356,1594965813],
![4478572147333,0,0,0],
![0,0,0,159019405],
![42317568607083,689940944348,51222463910,0],
![16790647291951,203976172774,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401886504,131090973441,21348586416,397464011]
  | some i => match i.val with
    | 1 => ![440467756696,119740601946,19158185395,406637967]
    | 3 => ![440467756696,119740601946,19158185395,406637967]
    | 4 => ![440467756696,119740601946,19158185395,406637967]
    | 5 => ![1843888917455,110384027710,19128178433,447743876]
    | 7 => ![1866722787775,110384027710,19128178433,447743876]
    | 9 => ![1689727517855,110623023652,20572039627,480345917]
    | 10 => ![2017716274235,110384027710,19128178433,447743876]
    | 12 => ![1923317494775,111733594716,22334298955,418104077]
    | 13 => ![2433960991775,110384027710,19128178433,447743876]
    | 15 => ![1948521423635,110384027710,19128178433,447743876]
    | 16 => ![2201138286504,114835401878,22778735697,370864267]
    | 17 => ![2102101150815,110384027710,19128178433,447743876]
    | 18 => ![2438655091515,117763900554,26829415515,338364651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 2461177, 3682141, 2136715, 2136715, 2136715, 2136715, 3682141, 3682141, 3682141, 3682141, 5179597, 3178695, 3276330, 2465231, 2242506]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985281, 123985280, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 2442626, 3682141, 2121404, 2121404, 2230291, 2121404, 3682141, 3682141, 3682141, 3682141, 5154999, 3178695, 3276330, 2464083, 2242506]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 149070833, 107168383, 169645455, 169645455, 169645455, 169645455, 107168382, 107168383, 107168383, 107168383, 74913038, 123213798, 121429674, 155882489, 170992760],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 2586418, 3682141, 2243796, 2243796, 2243796, 2243796, 3682141, 3682141, 3682141, 3682141, 5345668, 3178695, 3228648, 2472986, 2223813]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 187854911, 187854911, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2319959, 3682141, 2230291, 2020157, 2020157, 2230291, 3682141, 3682141, 3682141, 3682141, 4992342, 3178695, 3276330, 2456488, 2242506]⟩,
⟨51784,111643255684,10975427087,0,61995776,0,61995776,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 160466576, 118702385, 182614028, 182614028, 182614028, 182614028, 118702385, 118702385, 118702385, 118702385, 78550830, 124557068, 123507810, 156588071, 171576735],[3051850, 3051850, 3051850, 3051850, 3051850, 2807582, 2807582, 2354068, 2807582, 2807582, 2396649, 3305007, 2083455, 2083455, 2083455, 2083455, 3305007, 3305007, 3305007, 3305007, 5094033, 3141086, 3170463, 2461236, 2216760]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 185378446, 107168382, 201302772, 201302772, 170456466, 201302772, 107168382, 107168382, 107168382, 107168382, 86503293, 123213798, 119726616, 158130521, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2050067, 3682141, 1857737, 1857737, 2230291, 1857737, 3682141, 3682141, 3682141, 3682141, 4603097, 3178695, 3276330, 2435550, 2242506]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 161696154, 107168382, 184013311, 170456466, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 2376173, 3682141, 2066555, 2230291, 2066555, 2066555, 3682141, 3682141, 3682141, 3682141, 5066882, 3178695, 3276330, 2459968, 2242506]⟩,
⟨48940,114747567969,10334218632,0,61995776,0,61995776,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 174020119, 120301069, 198038219, 198038219, 198038219, 198038219, 120301069, 120301069, 120301069, 120301069, 82877444, 127644486, 124031907, 157427256, 172271287],[2638252, 2638252, 2638252, 2638252, 2638252, 2505835, 2505835, 2300046, 2505835, 2505835, 2187250, 3260247, 1897166, 1897166, 1897166, 1897166, 3260247, 3260247, 3260247, 3260247, 4818740, 3054643, 3155789, 2447261, 2208372]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168383, 192539842, 170456466, 192539842, 192539842, 107168383, 107168383, 107168383, 107168383, 81335104, 123213798, 119726616, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2251404, 3682141, 1963574, 2230291, 1963574, 1963574, 3682141, 3682141, 3682141, 3682141, 4910468, 3178695, 3276330, 2452243, 2242506]⟩,
⟨50132,117677903023,9172077422,0,61995776,0,61995776,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 185607443, 134871871, 170456466, 170456466, 211224815, 211224815, 134871871, 134871871, 134871871, 134871871, 86576394, 130131824, 128808655, 158144700, 172865079],[2371575, 2371575, 2371575, 2371575, 2371575, 2286243, 2286243, 1923780, 2286243, 2286243, 2047301, 2886940, 2230291, 2230291, 1769799, 1769799, 2886940, 2886940, 2886940, 2886940, 4598749, 2991029, 3022048, 2435314, 2201200]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 165349206, 115047780, 170456466, 188170555, 188170555, 188170555, 115047780, 115047780, 115047780, 115047780, 80109482, 125872139, 122309720, 156890385, 171826946],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 2315340, 3408180, 2230291, 2016345, 2016345, 2016345, 3408180, 3408180, 3408180, 3408180, 4986217, 3104266, 3204008, 2456202, 2213738]⟩]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 120102765157290907 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 120102765157290907 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 120102765157290907 ≤ 122632449999596371 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![794839467060,8997818625,6269070352,576602593],
![0,73142428617,4395963149,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,236516048298,0,1594965813],
![4478572147332,153583651636,71735359356,0],
![0,0,0,159019405],
![40230093928486,705772598705,23575707548,0],
![16133335159506,188144518417,21470986038,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401897547,131090973441,21348586416,397464011]
  | some i => match i.val with
    | 1 => ![440467767739,119895344315,19158185395,406637967]
    | 3 => ![440467767739,119895345307,19158185395,406637967]
    | 4 => ![440467767739,119895345307,19158185395,406637967]
    | 5 => ![1843888933433,110384027709,19128178457,447743877]
    | 7 => ![1866722803753,110384027709,19128178457,447743877]
    | 9 => ![1689727533833,110637050414,20572023493,480345917]
    | 10 => ![2017716290213,110384027709,19128178457,447743877]
    | 12 => ![1923317510753,111733594715,22334282821,418104077]
    | 13 => ![2433961007753,110384027709,19128178457,447743877]
    | 15 => ![1948521439613,110384030709,19128178457,447743877]
    | 16 => ![2201138297547,114835401877,22778735697,370864267]
    | 17 => ![2102101166793,110384027709,19128178457,447743877]
    | 18 => ![2438655107493,117763900553,26829399381,338364651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213799, 119726616, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 150042722, 162860960],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 2461177, 3682141, 2136715, 2136715, 2136715, 2136715, 3682141, 3682141, 3682141, 3682141, 5179597, 3178695, 3276330, 2570233, 2356776]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 157705592, 107168382, 179471976, 179471976, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 150111694, 162860960],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 2442626, 3682141, 2121404, 2121404, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5154999, 3178695, 3276330, 2569085, 2356776]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229483, 112229482, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 149070833, 107168383, 169645455, 169645455, 169645455, 169645455, 107168383, 107168383, 107168383, 107168383, 74913038, 123213799, 121429674, 149577062, 164130793],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 2586418, 3682141, 2243796, 2243796, 2243796, 2243796, 3682141, 3682141, 3682141, 3682141, 5345668, 3178695, 3228648, 2577988, 2335630]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 170456466, 187854911, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 150567785, 162860960],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2319959, 3682141, 2230291, 2230291, 2020157, 2020157, 3682141, 3682141, 3682141, 3682141, 4992342, 3178695, 3276330, 2561490, 2356776]⟩,
⟨51784,111643255684,10975427087,0,61995776,0,61995776,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 160466576, 118702385, 170456466, 182614028, 182614028, 182614028, 118702385, 118702385, 118702385, 118702385, 78550830, 124557068, 123507810, 150282644, 164714768],[3051850, 3051850, 3051850, 3051850, 3051850, 2807582, 2807582, 2354068, 2807582, 2807582, 2396649, 3305007, 2230291, 2083455, 2083455, 2083455, 3305007, 3305007, 3305007, 3305007, 5094033, 3141086, 3170463, 2566238, 2325905]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 185378446, 107168382, 201302772, 170456466, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 86503293, 123213798, 119726616, 151825094, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2050067, 3682141, 1857737, 2230291, 1857737, 1857737, 3682141, 3682141, 3682141, 3682141, 4603097, 3178695, 3276330, 2540552, 2356776]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 161696154, 107168383, 170456466, 184013311, 170456466, 184013311, 107168383, 107168383, 107168383, 107168383, 78943341, 123213799, 119726616, 150358775, 162860960],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 2376173, 3682141, 2230291, 2066555, 2230291, 2066555, 3682141, 3682141, 3682141, 3682141, 5066882, 3178695, 3276330, 2564970, 2356776]⟩,
⟨48940,114747567969,10334218632,0,61995776,0,61995776,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 174020119, 120301069, 198038219, 170456466, 198038219, 198038219, 120301069, 120301069, 120301069, 120301069, 82877444, 127644486, 124031907, 151121829, 165409320],[2638252, 2638252, 2638252, 2638252, 2638252, 2505835, 2505835, 2300046, 2505835, 2505835, 2187250, 3260247, 1897166, 2230291, 1897166, 1897166, 3260247, 3260247, 3260247, 3260247, 4818740, 3054643, 3155789, 2552263, 2314339]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168383, 170456466, 192539842, 192539842, 192539842, 107168382, 107168383, 107168383, 107168383, 81335104, 123213798, 119726616, 150822678, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2251404, 3682141, 2230291, 1963574, 1963574, 1963574, 3682141, 3682141, 3682141, 3682141, 4910468, 3178695, 3276330, 2557245, 2356776]⟩,
⟨50132,117677903023,9172077422,0,61995776,0,61995776,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 185607443, 134871871, 170456466, 211224815, 211224815, 211224815, 134871871, 134871871, 134871871, 134871871, 86576394, 130131824, 128808655, 151839273, 166003112],[2371575, 2371575, 2371575, 2371575, 2371575, 2286243, 2286243, 1923780, 2286243, 2286243, 2047301, 2886940, 2230291, 1769799, 1769799, 1769799, 2886940, 2886940, 2886940, 2886940, 4598749, 2991029, 3022048, 2540316, 2304451]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 165349206, 115047780, 188170555, 188170555, 188170555, 188170555, 115047780, 115047780, 115047780, 115047780, 80109482, 125872139, 122309720, 150584958, 164964979],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 2315340, 3408180, 2016345, 2016345, 2016345, 2016345, 3408180, 3408180, 3408180, 3408180, 4986217, 3104266, 3204008, 2561204, 2321738]⟩]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 118117245906637983 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 118117245906637983 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 118117245906637983 ≤ 120646930748943447 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4132981567,956698073,707154031],
![0,36988745091,6459278816,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2122538050740,314791387247,58623408160,2188215184],
![3490506966797,102370737444,0,0],
![0,0,0,0],
![41645122547958,719728694532,61407701393,0],
![16133335159506,188144518417,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401897547,131090973441,21348586416,397464011]
  | some i => match i.val with
    | 1 => ![440467767739,119913043754,19158185395,406637967]
    | 3 => ![440467767739,119913043754,19158185395,406637967]
    | 4 => ![440467767739,119913043754,19158185395,406637967]
    | 5 => ![1843888933433,110402404760,19128178458,447972153]
    | 7 => ![1866722803753,110402401760,19128178458,447972153]
    | 9 => ![1689727533833,110637050414,21376249125,480345917]
    | 10 => ![2017716290213,110402404760,19128178458,447972153]
    | 12 => ![1906177097547,112385264141,22541594265,422470952]
    | 13 => ![2433961007753,110402404760,19128178458,447972153]
    | 15 => ![1948521439613,110402404760,19128178458,447972153]
    | 16 => ![2308113497547,113008631299,21719414481,388656235]
    | 17 => ![2102101166793,110402404760,19128178458,447972153]
    | 18 => ![2438655107493,117700961055,24874897761,338364651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3329847, 4151940, 2904418, 2904418, 2904418, 2904418, 4151940, 4151940, 4151940, 4151940, 5682280, 3818959, 3942615, 2570233, 2356776]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985281, 123985280, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481129, 71020181, 103358206, 100432974, 150111694, 162860960],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 3298658, 4151940, 2876580, 2876580, 2876580, 2876580, 4151940, 4151940, 4151940, 4151940, 5653972, 3818959, 3942615, 2569085, 2356776]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 103949432, 103084412, 149577062, 164130793],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 3573452, 4151940, 3114206, 3114206, 3114206, 3114206, 4151940, 4151940, 4151940, 4151940, 5891202, 3794061, 3830533, 2577988, 2335630]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481129, 95481129, 95481129, 73371664, 103358207, 100432974, 150567785, 162860960],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3092415, 4151940, 2692495, 2692495, 2692495, 2692495, 4151940, 4151940, 4151940, 4151940, 5466787, 3818959, 3942615, 2561490, 2356776]⟩,
⟨51784,112359062321,10815715378,0,61995776,0,61995776,[126605774, 126605774, 126605774, 126605774, 126605774, 137534083, 137534083, 164536657, 137534083, 137534083, 120853933, 102946770, 137534083, 137534083, 137534083, 137534083, 102946770, 102946770, 102946770, 102946770, 71634616, 107501101, 104458617, 150230869, 164671917],[3083725, 3083725, 3083725, 3083725, 3083725, 2828479, 2828479, 2328871, 2828479, 2828479, 3244767, 3836352, 2828479, 2828479, 2828479, 2828479, 3836352, 3836352, 3836352, 3836352, 5605061, 3670572, 3776357, 2567100, 2326619]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481129, 95481129, 95481129, 79854015, 103358207, 100432974, 151825094, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2629352, 4151940, 2290583, 2290583, 2290583, 2290583, 4151940, 4151940, 4151940, 4151940, 5003888, 3818959, 3942615, 2540552, 2356776]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920450, 139618808, 128920450, 128920451, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481129, 95481129, 95481129, 72294063, 103358207, 100432974, 150358775, 162860960],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 3186929, 4151940, 2776854, 2776854, 2776854, 2776854, 4151940, 4151940, 4151940, 4151940, 5552567, 3818959, 3942615, 2564970, 2356776]⟩,
⟨48940,112982921416,10701284556,0,61995776,0,61995776,[153301854, 153301854, 153301854, 153301854, 153301854, 146752312, 146752312, 158535344, 146752312, 146752312, 140462489, 104803306, 159848995, 159848995, 159848995, 159848995, 104803306, 104803306, 104803306, 104803306, 77894134, 106503310, 103489066, 151444958, 165676758],[2515960, 2515960, 2515960, 2515960, 2515960, 2626051, 2626051, 2428809, 2626051, 2626051, 2764173, 3764373, 2406933, 2406933, 2406933, 2406933, 3764373, 3764373, 3764373, 3764373, 5139458, 3705265, 3813428, 2546882, 2309885]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 130412146, 95481129, 148411512, 148411512, 148411512, 148411512, 95481128, 95481128, 95481128, 95481128, 74685826, 103358207, 100432974, 150822678, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2984873, 4151940, 2597397, 2597397, 2597397, 2597397, 4151940, 4151940, 4151940, 4151940, 5362175, 3818959, 3942615, 2557245, 2356776]⟩,
⟨50132,117677903023,9172077422,0,61995776,0,61995776,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 181568069, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 110332780, 107210154, 151839273, 166003112],[2371575, 2371575, 2371575, 2371575, 2371575, 2286243, 2286243, 2096088, 2286243, 2286243, 2624323, 3376359, 2286243, 2286243, 2286243, 2286243, 3376359, 3376359, 3376359, 3376359, 4998832, 3572117, 3680688, 2540316, 2304451]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 106016547, 103016079, 150584958, 164964979],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 3084649, 3818861, 2685563, 2685563, 2685563, 2685563, 3818861, 3818861, 3818861, 3818861, 5459739, 3722189, 3833422, 2561204, 2321738]⟩]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 114055556013104889 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 114055556013104889 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 114055556013104889 ≤ 116585240855410353 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4132981567,956698073,707154031],
![0,36988745091,6459278816,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2122538050740,417155558994,0,453455193],
![3490506966797,0,61594721566,1609207091],
![0,0,0,0],
![43732597226555,907879778645,42161073838,0],
![16790647291951,0,22451084475,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401886505,131090973441,21348586416,397464011]
  | some i => match i.val with
    | 1 => ![440467756696,119778377376,19158185395,407106784]
    | 3 => ![440467756696,119778377376,19158185395,407106784]
    | 4 => ![440467756696,119778377376,19158185395,407106784]
    | 5 => ![1843888917456,110401757831,19128178432,447921837]
    | 7 => ![1866722787776,110401757831,19128178432,447921837]
    | 9 => ![1689727517856,110401757831,21376265837,480345917]
    | 10 => ![2017716274236,110401757831,19128178432,447921837]
    | 12 => ![1899614686505,112737756935,22481877213,424142900]
    | 13 => ![2433960991776,110401757831,19128178432,447921837]
    | 15 => ![1948521423636,110401757831,19128178432,447921837]
    | 16 => ![2241559513696,114042146377,22378462971,377529891]
    | 17 => ![2102101150816,110401757831,19128178432,447921837]
    | 18 => ![2438655091516,117700961055,24874897867,338364651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103936882, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3329847, 4151940, 2904418, 2904418, 2904418, 2904418, 4151940, 4151940, 4151940, 4151940, 5682280, 3794498, 3794498, 2465231, 2242506]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481128, 71020181, 103936882, 103936882, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 3298658, 4151940, 2876580, 2876580, 2876580, 2876580, 4151940, 4151940, 4151940, 4151940, 5653972, 3794498, 3794498, 2464083, 2242506]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 103936882, 106588320, 155882489, 170992760],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 3573452, 4151940, 3114206, 3114206, 3114206, 3114206, 4151940, 4151940, 4151940, 4151940, 5891202, 3794498, 3702309, 2472986, 2223813]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481128, 95481128, 95481128, 73371664, 103936882, 103936882, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3092415, 4151940, 2692495, 2692495, 2692495, 2692495, 4151940, 4151940, 4151940, 4151940, 5466787, 3794498, 3794498, 2456488, 2242506]⟩,
⟨51784,112633116905,10754567962,0,61995776,0,61995776,[126169906, 126169906, 126169906, 126169906, 126169906, 137169747, 137169747, 164100789, 137169747, 137169747, 120533783, 103936882, 137169747, 137169747, 137169747, 137169747, 103936882, 103936882, 103936882, 103936882, 71532417, 108410833, 107892107, 156516474, 171517478],[3095929, 3095929, 3095929, 3095929, 3095929, 2836480, 2836480, 2336129, 2836480, 2836480, 3253731, 3794498, 2836480, 2836480, 2836480, 2836480, 3794498, 3794498, 3794498, 3794498, 5613197, 3638942, 3656977, 2462428, 2217476]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481128, 95481128, 95481128, 79854015, 103936882, 103936882, 158130521, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2629352, 4151940, 2290583, 2290583, 2290583, 2290583, 4151940, 4151940, 4151940, 4151940, 5003888, 3794498, 3794498, 2435550, 2242506]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481128, 95481128, 95481128, 72294063, 103936882, 103936882, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 3186929, 4151940, 2776854, 2776854, 2776854, 2776854, 4151940, 4151940, 4151940, 4151940, 5552567, 3794498, 3794498, 2459968, 2242506]⟩,
⟨48940,113940042389,10502192849,0,61995776,0,61995776,[148881443, 148881443, 148881443, 148881443, 148881443, 151205339, 151205339, 163345914, 151205339, 151205339, 137215649, 107173983, 156154030, 156154030, 156154030, 156154030, 107173983, 107173983, 107173983, 107173983, 76857666, 110909089, 107770152, 157549353, 172372340],[2589572, 2589572, 2589572, 2589572, 2589572, 2550873, 2550873, 2348700, 2550873, 2550873, 2835472, 3681946, 2468464, 2468464, 2468464, 2468464, 3681946, 3681946, 3681946, 3681946, 5211153, 3552079, 3661218, 2445228, 2207151]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 130412146, 95481129, 148411512, 148411512, 148411512, 148411512, 95481129, 95481129, 95481129, 95481129, 74685826, 103936882, 103936882, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2984873, 4151940, 2597397, 2597397, 2597397, 2597397, 4151940, 4151940, 4151940, 4151940, 5362175, 3794498, 3794498, 2452243, 2242506]⟩,
⟨50132,117677903023,9172077422,0,61995776,0,61995776,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 181568069, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 113938743, 110714062, 158144700, 172865079],[2371575, 2371575, 2371575, 2371575, 2371575, 2286243, 2286243, 2096088, 2286243, 2286243, 2624323, 3376359, 2286243, 2286243, 2286243, 2286243, 3376359, 3376359, 3376359, 3376359, 4998832, 3446741, 3558860, 2435314, 2201200]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 109622510, 106519986, 156890385, 171826946],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 3084649, 3818861, 2685563, 2685563, 2685563, 2685563, 3818861, 3818861, 3818861, 3818861, 5459739, 3596813, 3704685, 2456202, 2213738]⟩]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 116125829726485156 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 116125829726485156 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 116125829726485156 ≤ 118655514568790620 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4132981567,956698073,25123455],
![0,36988745091,6459278816,682030577],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2122538050740,314791387247,0,453455193],
![4903369256141,146692417795,74306951790,1188938839],
![44055923685857,0,0,0],
![0,646407899424,57036033315,0],
![17337171977006,217143633174,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401701950,131090973441,21348586416,398415008]
  | some i => match i.val with
    | 1 => ![440467522995,119913043754,19158185395,407106783]
    | 3 => ![440467522995,119913043754,19158185395,407106783]
    | 4 => ![440467522995,119913043754,19158185395,407106783]
    | 5 => ![1843889051790,110401448151,19128177906,449055576]
    | 7 => ![1866722922110,110401448151,19128177906,447751688]
    | 9 => ![1689727652804,110611351131,20571985335,501575688]
    | 10 => ![2017716408570,110401448151,19128177906,447751688]
    | 12 => ![1922204852804,111796791805,20794102206,426963312]
    | 13 => ![2433961126110,110401448151,19128177906,447751688]
    | 15 => ![1948521557970,110401448151,19128177906,447751688]
    | 16 => ![2312832452804,113073205166,21673014306,389682467]
    | 17 => ![2102101285150,110401448151,19128177906,447751688]
    | 18 => ![2438655252804,117700961055,26829429583,338364651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 118927719, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3298698, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 118927719, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3298698, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 118927719, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 4661891, 4151940, 4074317, 4074317, 4074317, 4074317, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3298698, 2411203, 2170225]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481129, 95481129, 95481129, 70664578, 115439622, 118927719, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3329847, 4151940, 2904418, 2904418, 2904418, 2904418, 4151940, 4151940, 4151940, 4151940, 5682280, 3396359, 3298698, 2377899, 2170225]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920451, 139618809, 128920450, 128920451, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 118927719, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 3298658, 4151940, 2876580, 2876580, 2876580, 2876580, 4151940, 4151940, 4151940, 4151940, 5653972, 3388542, 3298698, 2376751, 2170225]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 113554594, 118927719, 161126822, 176699544],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 3573452, 4151940, 3114206, 3114206, 3114206, 3114206, 4151940, 4151940, 4151940, 4151940, 5891202, 3460097, 3298698, 2385654, 2154888]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 118927719, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3092415, 4151940, 2692495, 2692495, 2692495, 2692495, 4151940, 4151940, 4151940, 4151940, 5466787, 3336849, 3298698, 2369156, 2170225]⟩,
⟨51784,111689732198,10965057187,0,61995776,0,61995776,[127670305, 127670305, 127670305, 127670305, 127670305, 138423911, 138423911, 151778836, 138423911, 138423911, 121635842, 100528596, 138423911, 138423911, 138423911, 138423911, 100528596, 100528596, 100528596, 100528596, 71884220, 116397237, 120892252, 161829042, 177280737],[3053920, 3053920, 3053920, 3053920, 3053920, 2808939, 2808939, 2541322, 2808939, 2808939, 3222875, 3938573, 2808939, 2808939, 2808939, 2808939, 3938573, 3938573, 3938573, 3938573, 5585192, 3369548, 3243695, 2373960, 2147869]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920450, 139618809, 128920450, 128920450, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481128, 95481128, 95481128, 79854015, 118927719, 118927719, 163374854, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2629352, 4151940, 2290583, 2290583, 2290583, 2290583, 4151940, 4151940, 4151940, 4151940, 5003888, 3298698, 3298698, 2348218, 2170225]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920451, 139618809, 128920451, 128920450, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 118927719, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 3186929, 4151940, 2776854, 2776854, 2776854, 2776854, 4151940, 4151940, 4151940, 4151940, 5552567, 3360538, 3298698, 2372636, 2170225]⟩,
⟨48940,113057949435,10685677902,0,61995776,0,61995776,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 140692705, 104635214, 160110985, 160110985, 160110985, 160110985, 104635214, 104635214, 104635214, 104635214, 77967625, 121173686, 121928705, 163008972, 178257306],[2510741, 2510741, 2510741, 2510741, 2510741, 2632985, 2632985, 2434489, 2632985, 2632985, 2759117, 3770217, 2402570, 2402570, 2402570, 2402570, 3770217, 3770217, 3770217, 3770217, 5134375, 3235815, 3214676, 2354311, 2136074]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920451, 130412146, 95481128, 148411512, 148411512, 148411512, 148411512, 95481128, 95481128, 95481128, 95481128, 74685826, 118596947, 118927719, 162372438, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2984873, 4151940, 2597397, 2597397, 2597397, 2597397, 4151940, 4151940, 4151940, 4151940, 5362175, 3307959, 3298698, 2364911, 2170225]⟩,
⟨50132,117677903023,9172077422,0,61995776,0,61995776,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 122712201, 128009759, 163389032, 178571863],[2371575, 2371575, 2371575, 2371575, 2371575, 2286243, 2286243, 1923780, 2286243, 2286243, 2624323, 3376359, 2286243, 2286243, 2286243, 2286243, 3376359, 3376359, 3376359, 3376359, 4998832, 3192739, 3044416, 2347982, 2132275]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 117634637, 121510824, 162134718, 177533729],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 3084649, 3818861, 2685563, 2685563, 2685563, 2685563, 3818861, 3818861, 3818861, 3818861, 5459739, 3334902, 3226376, 2368870, 2144813]⟩]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 118060525564905974 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 118060525564905974 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 118060525564905974 ≤ 120590210407211438 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![834828015060,82140247241,5105981550,0],
![0,0,5559051951,576602593],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,390099699934,0,428907749],
![4478572147332,0,71735359356,1325077469],
![0,0,0,0],
![42317568607083,893917117122,28338243420,0],
![16790647291951,0,22884220490,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890849116336,111476029485,19927630687,428596699]
  | some i => match i.val with
    | 1 => ![440467756697,119740601946,19158185395,406637967]
    | 3 => ![440467756697,119740601946,19158185395,406637967]
    | 4 => ![440467756697,119740601946,19158185395,406637967]
    | 5 => ![1843888917456,110384027710,19128178433,447743877]
    | 7 => ![1866722787776,110384027710,19128178433,447743877]
    | 9 => ![1699532686505,110384027710,21258938283,477650396]
    | 10 => ![2017716274236,110384027710,19128178433,447743877]
    | 12 => ![1927040286505,111578269230,22289279483,422066495]
    | 13 => ![2259939302776,110384027710,19128178433,447743877]
    | 15 => ![1948521423636,110384027710,19128178433,447743877]
    | 16 => ![2219272286505,114616483010,22599163025,373854607]
    | 17 => ![2102101150816,110384027710,19128178433,447743877]
    | 18 => ![2429028286505,118140153926,26935332411,345153559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213799, 119726616, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618809, 128920450, 128920450, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 2461177, 3682141, 2136715, 2136715, 2136715, 2136715, 3682141, 3682141, 3682141, 3682141, 5179597, 3178695, 3276330, 2465231, 2242506]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168383, 77669459, 123213798, 119726616, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 2442626, 3682141, 2121404, 2121404, 2230291, 2121404, 3682141, 3682141, 3682141, 3682141, 5154999, 3178695, 3276330, 2464083, 2242506]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 149549167, 107168382, 170189808, 170189808, 170189808, 170189808, 107168383, 107168383, 107168383, 107168383, 75065733, 123213798, 122239696, 155912106, 171017273],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 2578452, 3682141, 2234731, 2234731, 2234731, 2234731, 3682141, 3682141, 3682141, 3682141, 5335106, 3178695, 3205968, 2472493, 2223517]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 165071844, 107168382, 187854911, 187854911, 187854911, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2319959, 3682141, 2020157, 2020157, 2020157, 2230291, 3682141, 3682141, 3682141, 3682141, 4992342, 3178695, 3276330, 2456488, 2242506]⟩,
⟨51784,111487797850,11010113042,0,61995776,0,61995776,[127991470, 127991470, 127991470, 127991470, 127991470, 136472263, 136472263, 162694964, 136472263, 136472263, 160648181, 118540445, 182820698, 182820698, 182820698, 182820698, 118540445, 118540445, 118540445, 118540445, 78608803, 124402456, 123454721, 156599315, 171586042],[3044928, 3044928, 3044928, 3044928, 3044928, 2851796, 2851796, 2359540, 2851796, 2851796, 2393624, 3309541, 2080959, 2080959, 2080959, 2080959, 3309541, 3309541, 3309541, 3309541, 5090023, 3145415, 3171950, 2461049, 2216648]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920451, 139618809, 128920451, 128920451, 176888747, 107168382, 201302772, 201302772, 201302772, 201302772, 107168383, 107168383, 107168383, 107168383, 83793178, 123213798, 119726616, 157604871, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2152603, 3682141, 1857737, 1857737, 1857737, 1857737, 3682141, 3682141, 3682141, 3682141, 4764278, 3178695, 3276330, 2444304, 2242506]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 161696154, 107168382, 170456466, 184013311, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 2376173, 3682141, 2230291, 2066555, 2066555, 2066555, 3682141, 3682141, 3682141, 3682141, 5066882, 3178695, 3276330, 2459968, 2242506]⟩,
⟨48940,114528447534,10379798097,0,61995776,0,61995776,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 174904794, 119655124, 170456466, 199044996, 199044996, 199044996, 119655124, 119655124, 119655124, 119655124, 83159853, 127426558, 123820146, 157482032, 172316622],[2614223, 2614223, 2614223, 2614223, 2614223, 2526040, 2526040, 2321873, 2526040, 2526040, 2176565, 3278332, 2230291, 1885006, 1885006, 1885006, 3278332, 3278332, 3278332, 3278332, 4801944, 3060745, 3161718, 2446349, 2207824]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920450, 169188586, 107168382, 192539842, 192539842, 192539842, 192539842, 107168382, 107168382, 107168382, 107168382, 81335104, 123213798, 119726616, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2251404, 3682141, 1963574, 1963574, 1963574, 1963574, 3682141, 3682141, 3682141, 3682141, 4910468, 3178695, 3276330, 2452243, 2242506]⟩,
⟨50132,118054335403,9089974354,0,61995776,0,61995776,[161332863, 161332863, 161332863, 161332863, 161332863, 164341906, 164341906, 196607759, 164341906, 164341906, 185137791, 135252865, 202924354, 202924354, 210690341, 210690341, 135252865, 135252865, 135252865, 135252865, 86426470, 130394025, 128933557, 158115621, 172841012],[2382223, 2382223, 2382223, 2382223, 2382223, 2332114, 2332114, 1914442, 2332114, 2332114, 2052974, 2878573, 1838152, 1838152, 1774201, 1774201, 2878573, 2878573, 2878573, 2878573, 4607666, 2985271, 3018551, 2435798, 2201491]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587703, 125587704, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 158882589, 109948041, 180811421, 180811421, 180811421, 170456466, 109948041, 109948041, 109948041, 109948041, 78045184, 124151596, 120637872, 156489997, 170581532],[3112230, 3112229, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 2423026, 3585494, 2105226, 2105226, 2105226, 2230291, 3585494, 3585494, 3585494, 3585494, 5129010, 3152438, 3250817, 2462869, 2228780]⟩]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 116787276234058112 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 116787276234058112 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 116787276234058112 ≤ 119233971263315786 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951417,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922693893096,9004972824,6317000432,0],
![0,73231192653,4395583165,575833261],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,236201993516,71735359356,1595287638],
![4478572147332,153897706419,0,0],
![0,0,0,159019405],
![40230093928486,893917117122,45046693585,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829373938792,110280670959,19080628362,458190335]
  | some i => match i.val with
    | 1 => ![440467767738,120106040340,19110635299,406637967]
    | 3 => ![440467767738,120106040340,19110635299,406637967]
    | 4 => ![440467767738,120106040340,19110635299,406637967]
    | 5 => ![1843888933432,110280667959,19080628362,458190335]
    | 7 => ![1866722803752,110283719225,19080628362,449598047]
    | 9 => ![1787398179272,110280667959,20178484362,467847039]
    | 10 => ![2017716290212,110307133145,19080628362,448191384]
    | 12 => ![1929839497546,111455637055,22218840149,437415575]
    | 13 => ![2434017950072,110300683841,19080628362,448191384]
    | 15 => ![1948521439612,110300683841,19080628362,448191384]
    | 16 => ![2289147097546,113696648025,21882017345,385797023]
    | 17 => ![2102101166792,110338623103,19128178062,446860872]
    | 18 => ![2471208697546,116491510277,26471244693,351404783]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171801, 126171801, 139271728, 126171801, 126171801, 156591633, 107168383, 178204269, 178204269, 178204269, 170456466, 107168383, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 150042722, 162860960],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 2461177, 3682141, 2136715, 2136715, 2136715, 2230291, 3682141, 3682141, 3682141, 3682141, 5179597, 3178695, 3276330, 2570233, 2356776]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985281, 123985281, 123985280, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 157705592, 107168382, 179471976, 179471976, 179471976, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 150111694, 162860960],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 2442626, 3682141, 2121404, 2121404, 2121404, 2121404, 3682141, 3682141, 3682141, 3682141, 5154999, 3178695, 3276330, 2569085, 2356776]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 153835725, 107168382, 175067993, 170456466, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 123213798, 121021257, 149872086, 164080800],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 2507070, 3682141, 2174594, 2230291, 2174594, 2174594, 3682141, 3682141, 3682141, 3682141, 5240452, 3178695, 3240083, 2573075, 2336462]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 165071844, 107168382, 170456466, 187854911, 170456466, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 150567785, 162860960],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2319959, 3682141, 2230291, 2020157, 2230291, 2020157, 3682141, 3682141, 3682141, 3682141, 4992342, 3178695, 3276330, 2561490, 2356776]⟩,
⟨51784,111365176359,11037472508,0,61995776,0,61995776,[128177390, 128177390, 128177390, 128177390, 128177390, 131749486, 131749486, 157616348, 131749486, 131749486, 160784741, 118458168, 182976106, 182976106, 182976106, 182976106, 118458168, 118458168, 118458168, 118458168, 78652396, 124383299, 123427748, 150302344, 164731073],[3039722, 3039722, 3039722, 3039722, 3039722, 2955506, 2955506, 2444112, 2955506, 2955506, 2391350, 3311845, 2079082, 2079082, 2079082, 2079082, 3311845, 3311845, 3311845, 3311845, 5087007, 3145951, 3172705, 2565910, 2325634]⟩,
⟨46746,110278712691,8756453466,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128734715, 128734715, 139271728, 128734715, 128734715, 185381220, 107168382, 201302772, 201302772, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 86504178, 123213798, 119726616, 151825266, 162860960],[2790321, 2790321, 2790321, 2790321, 2790321, 3024118, 3024118, 2790321, 3024118, 3024118, 2050033, 3682141, 1857737, 1857737, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 4603044, 3178695, 3276330, 2540549, 2356776]⟩,
⟨49416,110278712691,10639321345,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128734715, 128734715, 139271728, 128734715, 128734715, 161696154, 107168382, 184013311, 184013311, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 150358775, 162860960],[3006699, 3006699, 3006699, 3006699, 3006699, 3024118, 3024118, 2790321, 3024118, 3024118, 2376173, 3682141, 2066555, 2066555, 2066555, 2066555, 3682141, 3682141, 3682141, 3682141, 5066882, 3178695, 3276330, 2564970, 2356776]⟩,
⟨48940,113608024369,10571256255,0,61995776,0,61995776,[152042150, 152042150, 152042150, 152042150, 152042150, 147850977, 147850977, 159722223, 147850977, 147850977, 170456466, 117246505, 202924354, 202924354, 202924354, 170456466, 117246505, 117246505, 117246505, 117246505, 84248046, 126613942, 123030528, 151387669, 165629342],[2536938, 2536938, 2536938, 2536938, 2536938, 2606732, 2606732, 2409044, 2606732, 2606732, 2230291, 3345770, 1838152, 1838152, 1838152, 2230291, 3345770, 3345770, 3345770, 3345770, 4737225, 3083496, 3183826, 2547836, 2310675]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 169188586, 107339426, 192539842, 192539842, 170456466, 192539842, 107339426, 107339426, 107339426, 107339426, 81335104, 123271505, 119782689, 150822678, 162913793],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 2251404, 3676194, 1963574, 1963574, 2230291, 1963574, 3676194, 3676194, 3676194, 3676194, 4910468, 3177079, 3274761, 2557245, 2355896]⟩,
⟨50132,116404999806,9449708319,0,61995776,0,61995776,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 187195569, 133754586, 213032133, 213032133, 170456466, 213032133, 133754586, 133754586, 133754586, 133754586, 87083362, 129317188, 128442376, 151937604, 166084496],[2335569, 2335569, 2335569, 2335569, 2335569, 2374352, 2374352, 1955354, 2374352, 2374352, 2028120, 2911475, 1754916, 1754916, 2230291, 1754916, 2911475, 2911475, 2911475, 2911475, 4569636, 3008918, 3032303, 2538679, 2303096]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171801, 155883520, 107168382, 170456466, 177398422, 170456466, 177398422, 107168383, 107168383, 107168383, 107168383, 77087810, 123213799, 119726616, 149998878, 162860960],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 2472969, 3682141, 2230291, 2146448, 2230291, 2146448, 3682141, 3682141, 3682141, 3682141, 5195233, 3178695, 3276330, 2570963, 2356776]⟩]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 113713198967661887 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 113713198967661887 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 113713198967661887 ≤ 116088063266078197 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![817902676281,0,0,247829265],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366656804944,13392305694,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922693893096,7105496752,10712583597,0],
![0,75201438734,0,556196624],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,390099699934,71735359356,1596419024],
![4478572147332,0,0,0],
![42317568607083,0,0,157888019],
![0,893917117122,51222463910,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1740232689328,110375333756,19080628337,496314543]
  | some i => match i.val with
    | 1 => ![440467756696,119951296980,19110635299,406620225]
    | 3 => ![440467756696,119951296980,19110635299,406620225]
    | 4 => ![440467756696,119951296980,19110635299,406620225]
    | 5 => ![1843888899568,110375336756,19080628337,472467895]
    | 7 => ![1866722769888,110375333756,19080628337,467828021]
    | 9 => ![1863974640828,110375336756,19262157437,467847039]
    | 10 => ![2017716256348,110472568411,19080628337,467828021]
    | 12 => ![1930870832977,111539771524,22206383051,452457259]
    | 13 => ![2336515449248,110375333756,19080628337,467828021]
    | 15 => ![1948521405748,110375336756,19080628337,467828021]
    | 16 => ![2292452432977,113751472880,21849288065,390301317]
    | 17 => ![2102101132928,110384028384,19128178037,466497509]
    | 18 => ![2486280832977,115902613180,26305435275,359820359]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,110283941767,12905731940,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139271728, 122726252, 122726252, 152855847, 107168382, 173952873, 173952873, 173952873, 170456466, 107168383, 107168383, 107168383, 107168383, 76121304, 123213799, 119726616, 156116843, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3192346, 3192346, 2790321, 3192346, 3192346, 2523387, 3682141, 2188062, 2188062, 2188062, 2230291, 3682141, 3682141, 3682141, 3682141, 5262089, 3178695, 3276330, 2469083, 2242506]⟩,
⟨49888,110283941767,10804653884,0,61995776,0,61995776,[123985281, 123985280, 123985281, 123985281, 123985281, 123993959, 123993959, 139271728, 123993959, 123993959, 153969806, 107168382, 170456466, 175220580, 175220580, 175220580, 107168382, 107168382, 107168382, 107168382, 76476907, 123213798, 119726616, 156185815, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3156852, 3156852, 2790321, 3156852, 3156852, 2504837, 3682141, 2230291, 2172751, 2172751, 2172751, 3682141, 3682141, 3682141, 3682141, 5237491, 3178695, 3276330, 2467935, 2242506]⟩,
⟨53272,110283941767,13923015806,0,61995776,0,61995776,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140596761, 123841372, 123841372, 153835725, 107168383, 170456466, 175067993, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 123213799, 119940683, 156177514, 169924626],[3162206, 3162206, 3162206, 3162206, 3162206, 3161124, 3161124, 2761224, 3161124, 3161124, 2507070, 3682141, 2230291, 2174594, 2174594, 2174594, 3682141, 3682141, 3682141, 3682141, 5240452, 3178695, 3270337, 2468073, 2239147]⟩,
⟨58946,110450630011,16446549679,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920450, 161336058, 107168382, 183603515, 170456466, 170456466, 183603515, 107168382, 107168382, 107168382, 107168382, 78828390, 123213799, 119726616, 156641906, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2382170, 3682141, 2071504, 2230291, 2230291, 2071504, 3682141, 3682141, 3682141, 3682141, 5074833, 3178695, 3276330, 2460340, 2242506]⟩,
⟨51784,111449337927,11018694270,0,61995776,0,61995776,[128245895, 128245895, 128245895, 128245895, 128245895, 127555352, 127555352, 152598764, 127555352, 127555352, 157099273, 118413299, 178781972, 178781972, 170456466, 170456466, 118413299, 118413299, 118413299, 118413299, 77475907, 124372852, 123413039, 156379580, 171404178],[3037804, 3037804, 3037804, 3037804, 3037804, 3057139, 3057139, 2527668, 3057139, 3057139, 2452723, 3313101, 2129737, 2129737, 2230291, 2230291, 3313101, 3313101, 3313101, 3313101, 5168388, 3146243, 3173117, 2464708, 2218844]⟩,
⟨46746,110283941767,8755326128,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 124143804, 124143804, 139271728, 124143804, 124143804, 176888747, 107168382, 201302772, 201302772, 170456466, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 123213798, 119726616, 157604871, 169722927],[2790321, 2790321, 2790321, 2790321, 2790321, 3152656, 3152656, 2790321, 3152656, 3152656, 2152603, 3682141, 1857737, 1857737, 2230291, 1857737, 3682141, 3682141, 3682141, 3682141, 4764278, 3178695, 3276330, 2444304, 2242506]⟩,
⟨49416,110283941767,10638195006,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 124143804, 124143804, 139271728, 124143804, 124143804, 157960367, 107168382, 179761915, 170456466, 179761915, 170456466, 107168383, 107168382, 107168382, 107168382, 77750789, 123213799, 119726616, 156432896, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3152656, 3152656, 2790321, 3152656, 3152656, 2438384, 3682141, 2117902, 2230291, 2117902, 2230291, 3682141, 3682141, 3682141, 3682141, 5149374, 3178695, 3276330, 2463820, 2242506]⟩,
⟨48940,113662752906,10559872117,0,61995776,0,61995776,[152261674, 152261674, 152261674, 152261674, 152261674, 147629834, 147629834, 159483324, 147629834, 147629834, 174739119, 117128774, 198856454, 198856454, 170456466, 198856454, 117128774, 117128774, 117128774, 117128774, 83106966, 126574222, 122991932, 157471774, 172308132],[2533282, 2533282, 2533282, 2533282, 2533282, 2610414, 2610414, 2413022, 2610414, 2610414, 2178566, 3349066, 1887283, 1887283, 2230291, 1887283, 3349066, 3349066, 3349066, 3349066, 4805089, 3084609, 3184907, 2446520, 2207927]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 124392940, 124392940, 139618808, 124392940, 124392940, 165452799, 107339426, 188288445, 170456466, 188288445, 170456466, 107339426, 107339426, 107339426, 107339426, 80142552, 123222445, 119782689, 156896799, 169775760],[2782699, 2782699, 2782699, 2782699, 2782699, 3145681, 3145681, 2782699, 3145681, 3145681, 2313615, 3676194, 2014921, 2230291, 2014921, 2230291, 3676194, 3676194, 3676194, 3676194, 4983929, 3178453, 3274761, 2456095, 2241626]⟩,
⟨50132,115815648285,9578250843,0,61995776,0,61995776,[165135500, 165135500, 165135500, 165135500, 165135500, 158390900, 158390900, 189488370, 158390900, 158390900, 184195082, 133158093, 209617521, 209617521, 170456466, 209617521, 133158093, 133158093, 133158093, 133158093, 86125535, 128715401, 128246827, 158057252, 172792703],[2318899, 2318899, 2318899, 2318899, 2318899, 2431214, 2431214, 2000428, 2431214, 2431214, 2064359, 2924574, 1783035, 1783035, 2230291, 1783035, 2924574, 2924574, 2924574, 2924574, 4625564, 3024659, 3037778, 2436770, 2202074]⟩,
⟨45067,110283941767,10752507906,0,61995776,0,61995776,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139271728, 116971401, 116971401, 147798945, 107168382, 168198022, 168198022, 168198022, 168198022, 107168382, 107168382, 107168382, 107168382, 74507021, 123213798, 119726616, 155803739, 169722927],[3392318, 3392318, 3392318, 3392318, 3392318, 3353472, 3353472, 2790321, 3353472, 3353472, 2607598, 3682141, 2267900, 2267900, 2267900, 2267900, 3682141, 3682141, 3682141, 3682141, 5376409, 3178695, 3276330, 2474297, 2242506]⟩]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 115534184657301158 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 115534184657301158 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 115534184657301158 ≤ 117880447946700998 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951417,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922693893096,5182693046,4063683508,0],
![0,77053472431,6648900089,575833261],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,426347743531,0,412767127],
![6100235842148,0,75019464092,1090607970],
![42432093660913,0,0,159019405],
![0,857669073525,28969607660,0],
![17337171977006,0,24104856741,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829374057149,110290501385,19080627810,458190335]
  | some i => match i.val with
    | 1 => ![440467522994,119951296980,19110635299,406637967]
    | 3 => ![440467522994,119951296980,19110635299,406637967]
    | 4 => ![440467522994,119951296980,19110635299,406637967]
    | 5 => ![1843889051789,110290501385,19080627810,458190335]
    | 7 => ![1866722922109,110290501385,19080627810,449598047]
    | 9 => ![1787398297629,110290501385,20178483810,468246538]
    | 10 => ![2017716408569,110307133145,19080627810,448154437]
    | 12 => ![1929839252803,111464815913,22218869965,437415575]
    | 13 => ![2096875503049,110300683841,19080627810,448154437]
    | 15 => ![1948521557969,110300683841,19080627810,448154437]
    | 16 => ![2257726452803,113883969687,22193171325,380615543]
    | 17 => ![2102101285149,110331462673,19128178410,446823077]
    | 18 => ![2471208452803,116501532135,26471274509,351404783]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 127199362, 123599381, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199362, 123599381, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 127199362, 123599381, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 156591633, 107168382, 170456466, 178204269, 170456466, 178204269, 107168382, 107168383, 107168383, 107168383, 77313856, 127199362, 123599381, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 2461177, 3682141, 2230291, 2136715, 2230291, 2136715, 3682141, 3682141, 3682141, 3682141, 5179597, 3067106, 3167899, 2377899, 2170225]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 127199362, 123599381, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 2442626, 3682141, 2121404, 2121404, 2230291, 2121404, 3682141, 3682141, 3682141, 3682141, 5154999, 3067106, 3167899, 2376751, 2170225]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 153835725, 107168382, 175067993, 175067993, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 127199362, 124894022, 161421846, 176649550],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 2507070, 3682141, 2174594, 2174594, 2174594, 2174594, 3682141, 3682141, 3682141, 3682141, 5240452, 3067106, 3131651, 2380741, 2155492]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 165071844, 107168382, 187854911, 187854911, 170456466, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 127199362, 123599381, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2319959, 3682141, 2020157, 2020157, 2230291, 2020157, 3682141, 3682141, 3682141, 3682141, 4992342, 3067106, 3167899, 2369156, 2170225]⟩,
⟨51784,111365176359,11037472508,0,61995776,0,61995776,[128177390, 128177390, 128177390, 128177390, 128177390, 131749486, 131749486, 157616348, 131749486, 131749486, 160784741, 118458168, 182976106, 182976106, 182976106, 182976106, 118458168, 118458168, 118458168, 118458168, 78652396, 128852860, 127300513, 161852103, 177299823],[3039722, 3039722, 3039722, 3039722, 3039722, 2955506, 2955506, 2444112, 2955506, 2955506, 2391350, 3311845, 2079082, 2079082, 2079082, 2079082, 3311845, 3311845, 3311845, 3311845, 5087007, 3020810, 3064274, 2373576, 2147638]⟩,
⟨46746,110278712691,8756453466,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128734715, 128734715, 139271728, 128734715, 128734715, 168933651, 107168382, 170456466, 192249721, 192249721, 170456466, 107168382, 107168382, 107168382, 107168382, 81253722, 127199362, 123599381, 162356653, 175429710],[2790321, 2790321, 2790321, 2790321, 2790321, 3024118, 3024118, 2790321, 3024118, 3024118, 2255650, 3682141, 2230291, 1967078, 1967078, 2230291, 3682141, 3682141, 3682141, 3682141, 4915308, 3067106, 3167899, 2365174, 2170225]⟩,
⟨49416,110278712691,10639321345,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128734715, 128734715, 139271728, 128734715, 128734715, 161696154, 107168382, 184013311, 170456466, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 127199362, 123599381, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3024118, 3024118, 2790321, 3024118, 3024118, 2376173, 3682141, 2066555, 2230291, 2066555, 2066555, 3682141, 3682141, 3682141, 3682141, 5066882, 3067106, 3167899, 2372636, 2170225]⟩,
⟨48940,113785895051,10534257194,0,61995776,0,61995776,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 176780795, 118365727, 201179920, 201179920, 201179920, 201179920, 118365727, 118365727, 118365727, 118365727, 83758718, 130977107, 127270208, 162842519, 178119541],[2571690, 2571690, 2571690, 2571690, 2571690, 2571722, 2571722, 2371224, 2571722, 2571722, 2153907, 3314433, 1859221, 1859221, 1859221, 1859221, 3314433, 3314433, 3314433, 3314433, 4766327, 2972467, 3065122, 2357083, 2137738]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 169188586, 107339426, 192539842, 170456466, 192539842, 170456466, 107339426, 107339426, 107339426, 107339426, 81335104, 127257069, 123655454, 162372438, 175482544],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 2251404, 3676194, 1963574, 2230291, 1963574, 2230291, 3676194, 3676194, 3676194, 3676194, 4910468, 3065490, 3166329, 2364911, 2169587]⟩,
⟨50132,116404999806,9449708319,0,61995776,0,61995776,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 187195569, 133754586, 170456466, 213032133, 213032133, 213032133, 133754586, 133754586, 133754586, 133754586, 87083362, 133150943, 132315141, 163487363, 178653246],[2335569, 2335569, 2335569, 2335569, 2335569, 2374352, 2374352, 1955354, 2374352, 2374352, 2028120, 2911475, 2230291, 1754916, 1754916, 1754916, 2911475, 2911475, 2911475, 2911475, 4569636, 2924731, 2943084, 2346345, 2131292]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171802, 155883520, 107168382, 170456466, 170456466, 177398422, 170456466, 107168383, 107168382, 107168382, 107168382, 77087810, 127199362, 123599381, 161548638, 175429710],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 2472969, 3682141, 2230291, 2230291, 2146448, 2230291, 3682141, 3682141, 3682141, 3682141, 5195233, 3067106, 3167899, 2378630, 2170225]⟩]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 117728816203318641 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 117728816203318641 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 117728816203318641 ≤ 120103680501734951 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![272492556397,64080056533,9211246821,632178150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,400368021502,0,429781813],
![4092688924308,0,66850788420,1463668938],
![40782397446694,0,0,0],
![0,901709411838,29961756767,0],
![16133335159506,0,21470844531,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890848801253,111476029485,19927630687,428596699]
  | some i => match i.val with
    | 1 => ![440467767738,119951296980,19110635299,406637967]
    | 3 => ![440467767738,119951296980,19110635299,406637967]
    | 4 => ![440467767738,119951296980,19110635299,406637967]
    | 5 => ![1843888933433,110382376080,19080628361,448592483]
    | 7 => ![1866722803753,110382373080,19080628361,448592483]
    | 9 => ![1699532697547,110382373080,20297370981,477673139]
    | 10 => ![2017716290213,110382373080,19080628361,448592483]
    | 12 => ![1899943497547,112709423980,22580391349,426955675]
    | 13 => ![2434017950073,110382373080,19080628361,448592483]
    | 15 => ![1948521439613,110382373080,19080628361,448592483]
    | 16 => ![2302684297547,113634995042,21747967377,388029307]
    | 17 => ![2102101166793,110390240826,19128178061,446939731]
    | 18 => ![2429028297547,118145754714,26935315701,345153559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,110284768631,12905548513,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128908255, 128908255, 139271728, 128908255, 128908255, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767891, 101767891, 101767891, 101767891, 74722124, 115463911, 112196064, 150042722, 162860960],[3199557, 3199557, 3199557, 3199557, 3199557, 3019259, 3019259, 2790321, 3019259, 3019259, 3012415, 3886185, 2621165, 2621165, 2621165, 2621165, 3886185, 3886185, 3886185, 3886185, 5359286, 3395679, 3507332, 2570233, 2356776]⟩,
⟨49888,110284768631,10804474745,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128908255, 128908255, 139271728, 128908255, 128908255, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767891, 101767891, 101767891, 75077727, 115463910, 112196064, 150111694, 162860960],[3157095, 3157095, 3157095, 3157095, 3157095, 3019259, 3019259, 2790321, 3019259, 3019259, 2987953, 3886185, 2600055, 2600055, 2600055, 2600055, 3886185, 3886185, 3886185, 3886185, 5334276, 3395679, 3507332, 2569085, 2356776]⟩,
⟨53272,110284768631,13922841493,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 122115492, 101767891, 138969762, 138969762, 138969762, 138969762, 101767891, 101767891, 101767891, 101767891, 72474001, 115463910, 113631313, 149606679, 164155306],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 3209446, 3886185, 2796952, 2796952, 2796952, 2796952, 3886185, 3886185, 3886185, 3886185, 5538244, 3395679, 3457430, 2577495, 2335222]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 115463910, 112196064, 150567785, 162860960],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2826193, 3886185, 2460457, 2460457, 2460457, 2460457, 3886185, 3886185, 3886185, 3886185, 5171618, 3395679, 3507332, 2561490, 2356776]⟩,
⟨51784,112613658814,10758909477,0,61995776,0,61995776,[126191750, 126191750, 126191750, 126191750, 126191750, 134967901, 134967901, 161466646, 134967901, 134967901, 131892594, 114358221, 150096290, 150096290, 150096290, 150096290, 114358221, 114358221, 114358221, 114358221, 75595085, 117780127, 116323554, 150212040, 164656333],[3095317, 3095317, 3095317, 3095317, 3095317, 2884831, 2884831, 2379995, 2884831, 2884831, 2952363, 3432156, 2569341, 2569341, 2569341, 2569341, 3432156, 3432156, 3432156, 3432156, 5298489, 3330829, 3371611, 2567414, 2326878]⟩,
⟨46746,110284768631,8755147864,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128908255, 128908255, 139271728, 128908255, 128908255, 157947545, 101767891, 179747323, 179747323, 170456466, 179747323, 101767891, 101767891, 101767891, 101767891, 83912446, 115463910, 112196064, 151825266, 162860960],[2790321, 2790321, 2790321, 2790321, 2790321, 3019259, 3019259, 2790321, 3019259, 3019259, 2438597, 3886185, 2118078, 2118078, 2230291, 2118078, 3886185, 3886185, 3886185, 3886185, 4757184, 3395679, 3507332, 2540549, 2356776]⟩,
⟨49416,110284768631,10638016901,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128908255, 128908255, 139271728, 128908255, 128908255, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767891, 101767890, 101767891, 76351609, 115463910, 112196064, 150358775, 162860960],[3006699, 3006699, 3006699, 3006699, 3006699, 3019259, 3019259, 2790321, 3019259, 3019259, 2900322, 3886185, 2524430, 2524430, 2524430, 2524430, 3886185, 3886185, 3886185, 3886185, 5246158, 3395679, 3507332, 2564970, 2356776]⟩,
⟨48940,113539945130,10585417487,0,61995776,0,61995776,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 151540392, 111363819, 172455861, 172455861, 172455861, 172455861, 111363819, 111363819, 111363819, 111363819, 81867130, 118701372, 115341899, 151428559, 165663185],[2521965, 2521965, 2521965, 2521965, 2521965, 2621815, 2621815, 2425338, 2621815, 2621815, 2545293, 3536269, 2206143, 2206143, 2206143, 2206143, 3536269, 3536269, 3536269, 3536269, 4878827, 3305036, 3399095, 2547155, 2310111]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 115471735, 112252137, 150822678, 162913793],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 2735792, 3878955, 2382440, 2382440, 2382440, 2382440, 3878955, 3878955, 3878955, 3878955, 5080714, 3395460, 3505383, 2557245, 2355896]⟩,
⟨50132,118054335403,9089974354,0,61995776,0,61995776,[161332863, 161332863, 161332863, 161332863, 161332863, 164341906, 164341906, 196607759, 164341906, 164341906, 157704116, 129463028, 179470296, 170456466, 179470296, 179470296, 129463028, 129463028, 129463028, 129463028, 83834738, 123191194, 121459078, 151810194, 165979045],[2382223, 2382223, 2382223, 2382223, 2382223, 2332114, 2332114, 1914442, 2332114, 2332114, 2442651, 3005715, 2121424, 2230291, 2121424, 2121424, 3005715, 3005715, 3005715, 3005715, 4761806, 3179328, 3227824, 2540800, 2304852]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587704, 125587704, 125587703, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 131448915, 104718593, 149591375, 149591375, 149591375, 149591375, 104718593, 104718593, 104718593, 104718593, 75453452, 116459414, 113163393, 150184569, 163772399],[3112229, 3112229, 3112229, 3112230, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 2962106, 3767318, 2577749, 2577749, 2577749, 2577749, 3767318, 3767318, 3767318, 3767318, 5308286, 3367807, 3473699, 2567871, 2341598]⟩]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 112890261906712881 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 112890261906712881 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 112890261906712881 ≤ 115336956935970555 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5554371533,7415976888,26277922],
![0,35567355125,0,680876110],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2162526598740,314791387247,0,453455193],
![3490506966796,102370737444,58623408160,1734759991],
![0,0,0,0],
![41645122547958,907873212948,39936715356,0],
![16133335159506,0,21470986038,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890848801254,111476029485,19927630687,428607230]
  | some i => match i.val with
    | 1 => ![440467767739,119913043754,19158185395,407106783]
    | 3 => ![440467767739,119913043754,19158185395,407106783]
    | 4 => ![440467767739,119913044746,19158185395,407106783]
    | 5 => ![1843888933434,110402404760,19128178458,447972152]
    | 7 => ![1866722803754,110402404760,19128178458,447972152]
    | 9 => ![1699532697548,110401698892,21258922390,477243963]
    | 10 => ![2017716290214,110402404760,19128178458,447972152]
    | 12 => ![1899614697548,112659034441,22620958650,427015023]
    | 13 => ![2433961007754,110402404760,19128178458,447972152]
    | 15 => ![1948521439614,110402404760,19128178458,447972152]
    | 16 => ![2312832297548,113073205166,21673013958,389682467]
    | 17 => ![2102101166794,110402404760,19128178458,447972152]
    | 18 => ![2448792297548,117304724821,26717889122,342449303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3384468, 4151940, 2953171, 2953171, 2953171, 2953171, 4151940, 4151940, 4151940, 4151940, 5682280, 3818959, 3942615, 2570233, 2356776]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985281, 123985281, 123985280, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 103358207, 100432974, 150111694, 162860960],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 3353279, 4151940, 2925332, 2925332, 2925332, 2925332, 4151940, 4151940, 4151940, 4151940, 5653972, 3818959, 3942615, 2569085, 2356776]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 103949432, 102946055, 149606679, 164155306],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5877343, 3794061, 3836382, 2577495, 2335222]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481128, 95481129, 95481129, 73371664, 103358207, 100432974, 150567785, 162860960],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3147036, 4151940, 2741247, 2741247, 2741247, 2741247, 4151940, 4151940, 4151940, 4151940, 5466787, 3818959, 3942615, 2561490, 2356776]⟩,
⟨51784,112633116905,10754567962,0,61995776,0,61995776,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 107597417, 104552207, 150211047, 164655511],[3095929, 3095929, 3095929, 3095929, 3095929, 2885232, 2885232, 2380359, 2885232, 2885232, 3308352, 3794498, 2885232, 2885232, 2885232, 2885232, 3794498, 3794498, 3794498, 3794498, 5613197, 3667224, 3773103, 2567430, 2326892]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 103358207, 100432974, 151825094, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2672192, 4151940, 2327554, 2327554, 2327554, 2327554, 4151940, 4151940, 4151940, 4151940, 5003888, 3818959, 3942615, 2540552, 2356776]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 103358207, 100432974, 150358775, 162860960],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 3241550, 4151940, 2825607, 2825607, 2825607, 2825607, 4151940, 4151940, 4151940, 4151940, 5552567, 3818959, 3942615, 2564970, 2356776]⟩,
⟨48940,113057949435,10685677902,0,61995776,0,61995776,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 138741853, 104635214, 157890879, 157890879, 157890879, 157890879, 104635214, 104635214, 104635214, 104635214, 77967625, 106446600, 103433960, 151459212, 165688555],[2510741, 2510741, 2510741, 2510741, 2510741, 2632985, 2632985, 2434489, 2632985, 2632985, 2801957, 3770217, 2439541, 2439541, 2439541, 2439541, 3770217, 3770217, 3770217, 3770217, 5134375, 3707237, 3815757, 2546645, 2309689]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 103358207, 100432974, 150822678, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 3031774, 4151940, 2638368, 2638368, 2638368, 2638368, 4151940, 4151940, 4151940, 4151940, 5362175, 3818959, 3942615, 2557245, 2356776]⟩,
⟨50132,117281519311,9258532044,0,61995776,0,61995776,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 112569420, 109383493, 151869893, 166028455],[2360363, 2360363, 2360363, 2360363, 2360363, 2313842, 2313842, 1933612, 2313842, 2313842, 2656303, 3397772, 2313842, 2313842, 2313842, 2313842, 3397772, 3397772, 3397772, 3397772, 4987911, 3494351, 3605123, 2539806, 2304029]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 104296004, 101344230, 150184569, 163719565],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 4034438, 2895919, 2895919, 2895919, 2895919, 4034438, 4034438, 4034438, 4034438, 5624063, 3782011, 3904094, 2567871, 2342478]⟩]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 110717385774561705 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 110717385774561705 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 110717385774561705 ≤ 113164080803819379 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41121726657,689431457,707154031],
![0,0,6726545432,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2162526598740,314791387247,0,2062662283],
![3490506966796,102364171748,61594721566,0],
![43732597226555,0,0,0],
![0,907879778645,64612158312,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890849116337,111582059965,19927630687,428596699]
  | some i => match i.val with
    | 1 => ![440467756698,119913043755,19158185395,406637967]
    | 3 => ![440467756698,119913043755,19158185395,406637967]
    | 4 => ![440467756698,119913043755,19158185395,406637967]
    | 5 => ![1843888917457,110401757831,19128178433,447921838]
    | 7 => ![1866722787777,110401757831,19128178433,447921838]
    | 9 => ![1699532686506,110401757831,20297387661,477243963]
    | 10 => ![2017716274237,110401757831,19128178433,447921838]
    | 12 => ![1899614686506,112737756935,22620955149,427015023]
    | 13 => ![2433960991777,110401757831,19128178433,447921838]
    | 15 => ![1948521423637,110401757831,19128178433,447921838]
    | 16 => ![2305229966077,113642612041,21747967011,388029307]
    | 17 => ![2102101150817,110401757831,19128178433,447921838]
    | 18 => ![2448792286506,117304724822,26717889227,342449303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103936882, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3384468, 4151940, 2953171, 2953171, 2953171, 2953171, 4151940, 4151940, 4151940, 4151940, 5682280, 3794498, 3794498, 2465231, 2242506]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 103936882, 103936882, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 3353279, 4151940, 2925332, 2925332, 2925332, 2925332, 4151940, 4151940, 4151940, 4151940, 5653972, 3794498, 3794498, 2464083, 2242506]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 103936882, 105316058, 155912106, 171017273],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5877343, 3794498, 3746545, 2472493, 2223517]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481129, 95481129, 95481129, 73371664, 103936882, 103936882, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3147036, 4151940, 2741247, 2741247, 2741247, 2741247, 4151940, 4151940, 4151940, 4151940, 5466787, 3794498, 3794498, 2456488, 2242506]⟩,
⟨51784,112633116905,10754567962,0,61995776,0,61995776,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 108410833, 108056114, 156516474, 171517478],[3095929, 3095929, 3095929, 3095929, 3095929, 2885232, 2885232, 2380359, 2885232, 2885232, 3308352, 3794498, 2885232, 2885232, 2885232, 2885232, 3794498, 3794498, 3794498, 3794498, 5613197, 3638942, 3651275, 2462428, 2217476]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 103936882, 103936882, 158130521, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2672192, 4151940, 2327554, 2327554, 2327554, 2327554, 4151940, 4151940, 4151940, 4151940, 5003888, 3794498, 3794498, 2435550, 2242506]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 103936882, 103936882, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 3241550, 4151940, 2825607, 2825607, 2825607, 2825607, 4151940, 4151940, 4151940, 4151940, 5552567, 3794498, 3794498, 2459968, 2242506]⟩,
⟨48940,113539758064,10585456399,0,61995776,0,61995776,[153110343, 153110343, 153110343, 153110343, 153110343, 146945236, 146945236, 158743758, 146945236, 146945236, 138370971, 104906014, 157468808, 157468808, 157468808, 157468808, 104906014, 104906014, 104906014, 104906014, 77849230, 110143924, 107026643, 157741676, 172531516],[2519149, 2519149, 2519149, 2519149, 2519149, 2621815, 2621815, 2425338, 2621815, 2621815, 2810101, 3760802, 2446569, 2446569, 2446569, 2446569, 3760802, 3760802, 3760802, 3760802, 5142564, 3578683, 3687069, 2442025, 2205229]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920451, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 103936882, 103936882, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 3031774, 4151940, 2638368, 2638368, 2638368, 2638368, 4151940, 4151940, 4151940, 4151940, 5362175, 3794498, 3794498, 2452243, 2242506]⟩,
⟨50132,117281519311,9258532044,0,61995776,0,61995776,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 116175383, 112887400, 158175320, 172890422],[2360363, 2360363, 2360363, 2360363, 2360363, 2313842, 2313842, 1933612, 2313842, 2313842, 2656303, 3397772, 2313842, 2313842, 2313842, 2313842, 3397772, 3397772, 3397772, 3397772, 4987911, 3375759, 3483295, 2434804, 2200894]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587704, 125587703, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 106197509, 104848138, 156489997, 170581532],[3112229, 3112229, 3112230, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 4034438, 2895919, 2895919, 2895919, 2895919, 4034438, 4034438, 4034438, 4034438, 5624063, 3715897, 3762814, 2462869, 2228780]⟩]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 112807028353967897 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 112807028353967897 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 112807028353967897 ≤ 115253723383225571 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951417,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360358434433,64175549192,1440110768,0],
![0,0,7771136053,632178150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,266790821606,0,408905519],
![4092688924309,133577199896,66850788420,1308760215],
![42869872125291,0,0,175785017],
![0,696992492492,34740906414,0],
![16790647291951,204716919347,22867465208,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829373922814,110286880421,19080628337,458190335]
  | some i => match i.val with
    | 1 => ![440467756695,120989838319,19110635299,406637967]
    | 3 => ![440467756695,120989838319,19110635299,406637967]
    | 4 => ![440467756695,120989838319,19110635299,406637967]
    | 5 => ![1843888917454,110286880421,19080628337,458190335]
    | 7 => ![1866722787774,110286880421,19080628337,449598047]
    | 9 => ![1787398494354,110518987695,20178484337,468267727]
    | 10 => ![2017716274234,110307133145,19080628337,448592483]
    | 12 => ![1902885886503,112586546013,22544825403,442279003]
    | 13 => ![2266671076814,110297705029,19080628337,448592483]
    | 15 => ![1948521423634,110297705029,19080628337,448592483]
    | 16 => ![2257726497734,114082310601,22193160569,380615543]
    | 17 => ![2102101150814,110344906831,19128178037,446939731]
    | 18 => ![2419437486503,118520381923,27040850171,358488655]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 115463910, 112196064, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 3012415, 3886185, 2621165, 2621165, 2621165, 2621165, 3886185, 3886185, 3886185, 3886185, 5359286, 3395679, 3507332, 2465231, 2242506]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 115463910, 112196064, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 2987953, 3886185, 2600055, 2600055, 2600055, 2600055, 3886185, 3886185, 3886185, 3886185, 5334276, 3395679, 3507332, 2464083, 2242506]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767891, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 115463910, 113490706, 156177514, 170942767],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 3089429, 3886185, 2689830, 2689830, 2689830, 2689830, 3886185, 3886185, 3886185, 3886185, 5429317, 3395679, 3462318, 2468073, 2224417]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 115463910, 112196064, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2826193, 3886185, 2460457, 2460457, 2460457, 2460457, 3886185, 3886185, 3886185, 3886185, 5171618, 3395679, 3507332, 2456488, 2242506]⟩,
⟨51784,112490788085,10786324554,0,61995776,0,61995776,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 117752897, 116281594, 156526355, 171525656],[3089846, 3089846, 3089846, 3089846, 3089846, 2988367, 2988367, 2473924, 2988367, 2988367, 2949211, 3436606, 2566621, 2566621, 2566621, 2566621, 3436606, 3436606, 3436606, 3436606, 5295319, 3331591, 3372786, 2462264, 2217377]⟩,
⟨46746,110275708249,8757101194,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 149783485, 101767890, 170456466, 170456466, 170456466, 170456466, 101767890, 101767890, 101767890, 101767890, 81306284, 115463910, 112196064, 157625205, 169722927],[2790321, 2790321, 2790321, 2790321, 2790321, 3026529, 3026529, 2790321, 3026529, 3026529, 2574550, 3886185, 2230291, 2230291, 2230291, 2230291, 3886185, 3886185, 3886185, 3886185, 4912182, 3395679, 3507332, 2443965, 2242506]⟩,
⟨49416,110275708249,10639968499,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 115463910, 112196064, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3026529, 3026529, 2790321, 3026529, 3026529, 2900322, 3886185, 2524430, 2524430, 2524430, 2524430, 3886185, 3886185, 3886185, 3886185, 5246158, 3395679, 3507332, 2459968, 2242506]⟩,
⟨48940,113987692207,10492281162,0,61995776,0,61995776,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 149347120, 112965235, 169959875, 169959875, 169959875, 169959875, 112965235, 112965235, 112965235, 112965235, 81166986, 119241655, 115866891, 157598187, 172412757],[2571690, 2571690, 2571690, 2571690, 2571690, 2571722, 2571722, 2371224, 2571722, 2571722, 2581817, 3480589, 2238560, 2238560, 2238560, 2238560, 3480589, 3480589, 3480589, 3480589, 4920467, 3289909, 3384397, 2444415, 2206663]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 115521617, 112252137, 157128105, 169775760],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 2735792, 3878955, 2382440, 2382440, 2382440, 2382440, 3878955, 3878955, 3878955, 3878955, 5080714, 3394064, 3505383, 2452243, 2241626]⟩,
⟨50132,118429352127,9008180053,0,61995776,0,61995776,[160695859, 160695859, 160695859, 160695859, 160695859, 158931257, 158931257, 190134817, 158931257, 158931257, 157236230, 130402978, 178937833, 170456466, 170456466, 178937833, 130402978, 130402978, 130402978, 130402978, 83685377, 123659143, 121583510, 158086651, 172817035],[2392831, 2392831, 2392831, 2392831, 2392831, 2422216, 2422216, 1992621, 2422216, 2422216, 2450442, 2985075, 2127855, 2230291, 2230291, 2127855, 2985075, 2985075, 2985075, 2985075, 4770689, 3166226, 3224340, 2436281, 2201780]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171801, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767890, 101767890, 101767890, 101767890, 74496078, 115463910, 112196064, 156304305, 169722927],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 3032094, 3886185, 2638654, 2638654, 2638654, 2638654, 3886185, 3886185, 3886185, 3886185, 5377280, 3395679, 3507332, 2465961, 2242506]⟩]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 113984119413803553 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 113984119413803553 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 113984119413803553 ≤ 116358983712219863 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951416,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8683322609,150103010,706028082],
![0,32534322284,7313423975,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,417162124691,0,1991779464],
![3490506966797,0,58623408160,0],
![0,0,0,196435720],
![41645122547958,718987947959,39936856863,0],
![16133335159506,188885264990,21470844531,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829373938793,110299042011,19080628361,458190335]
  | some i => match i.val with
    | 1 => ![440467767738,119992225132,19110635299,406637967]
    | 3 => ![440467767738,119992225132,19110635299,406637967]
    | 4 => ![440467767738,119992225132,19110635299,406637967]
    | 5 => ![1843888933433,110299045011,19080628361,458190335]
    | 7 => ![1866722803753,110299045011,19080628361,449598047]
    | 9 => ![1787398179273,110533011458,20178484361,467847039]
    | 10 => ![2017716290213,110307133145,19080628361,449098102]
    | 12 => ![1901952697547,112555674692,22556113617,442447279]
    | 13 => ![2434017950073,110299045011,19080628361,449098102]
    | 15 => ![1948521439613,110299045011,19080628361,449098102]
    | 16 => ![2302684297547,113015730874,21747967377,388029307]
    | 17 => ![2102101166793,110314522548,19128178061,447088342]
    | 18 => ![2471208697547,116428625840,26471263921,351404783]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 100432974, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 3528829, 4151940, 3073313, 3073313, 3073313, 3073313, 4151940, 4151940, 4151940, 4151940, 5682280, 3818959, 3942615, 2570233, 2356776]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 103358207, 100432974, 150111694, 162860960],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 3490098, 4151940, 3037820, 3037820, 3037820, 3037820, 4151940, 4151940, 4151940, 4151940, 5653972, 3818959, 3942615, 2569085, 2356776]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 103949432, 101727616, 149872086, 164080800],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5753141, 3794061, 3887888, 2573075, 2336462]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920450, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 103358207, 100432974, 150567785, 162860960],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 3267052, 4151940, 2848370, 2848370, 2848370, 2848370, 4151940, 4151940, 4151940, 4151940, 5466787, 3818959, 3942615, 2561490, 2356776]⟩,
⟨51784,112529757156,10777629724,0,61995776,0,61995776,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 107576428, 104531812, 150218109, 164661356],[3091581, 3091581, 3091581, 3091581, 3091581, 2989504, 2989504, 2474956, 2989504, 2989504, 3430340, 3794498, 2989504, 2989504, 2989504, 2989504, 3794498, 3794498, 3794498, 3794498, 5610298, 3667953, 3773812, 2567313, 2326795]⟩,
⟨46746,110275708249,8757101194,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 140367370, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 103358207, 100432974, 151825266, 162860960],[2790321, 2790321, 2790321, 2790321, 2790321, 3026529, 3026529, 2790321, 3026529, 3026529, 2766261, 4151940, 2408736, 2408736, 2408736, 2408736, 4151940, 4151940, 4151940, 4151940, 5003827, 3818959, 3942615, 2540549, 2356776]⟩,
⟨49416,110275708249,10639968499,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 103358207, 100432974, 150358775, 162860960],[3006699, 3006699, 3006699, 3006699, 3006699, 3026529, 3026529, 2790321, 3026529, 3026529, 3361566, 4151940, 2932729, 2932729, 2932729, 2932729, 4151940, 4151940, 4151940, 4151940, 5552567, 3818959, 3942615, 2564970, 2356776]⟩,
⟨48940,112990084042,10699794651,0,61995776,0,61995776,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 133960217, 105077057, 152449285, 152449285, 152449285, 152449285, 105077057, 105077057, 105077057, 105077057, 77809584, 106595668, 103578809, 151428559, 165663185],[2521965, 2521965, 2521965, 2521965, 2521965, 2621815, 2621815, 2425338, 2621815, 2621815, 2906959, 3754855, 2530158, 2530158, 2530158, 2530158, 3754855, 3754855, 3754855, 3754855, 5145307, 3702054, 3809634, 2547155, 2310111]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 103415913, 100489047, 150822678, 162913793],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 3151790, 4144709, 2745491, 2745491, 2745491, 2745491, 4144709, 4144709, 4144709, 4144709, 5362175, 3816520, 3940245, 2557245, 2355896]⟩,
⟨50132,116404999806,9449708319,0,61995776,0,61995776,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 142181719, 113535403, 161805512, 161805512, 161805512, 161805512, 113535403, 113535403, 113535403, 113535403, 80434084, 112327824, 109148734, 151937604, 166084496],[2335569, 2335569, 2335569, 2335569, 2335569, 2374352, 2374352, 1955354, 2374352, 2374352, 2726419, 3460764, 2374352, 2374352, 2374352, 2374352, 3460764, 3460764, 3460764, 3460764, 4964055, 3502751, 3613285, 2538679, 2303096]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 103358206, 100432974, 149998878, 162860960],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 3553450, 4151940, 3095876, 3095876, 3095876, 3095876, 4151940, 4151940, 4151940, 4151940, 5700274, 3818959, 3942615, 2570963, 2356776]⟩]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 109554858255890474 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 109554858255890474 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 109554858255890474 ≤ 111929722554306784 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951416,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8683322609,7463526985,706028082],
![0,32534322284,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,417155558994,0,454581142],
![3490506966796,0,61547171470,1610090372],
![43732597226555,0,0,0],
![0,703162859299,64659708408,0],
![16790647291951,204716919347,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829373922817,110298398082,19080628337,458190335]
  | some i => match i.val with
    | 1 => ![440467756697,119992225132,19110635299,407106784]
    | 3 => ![440467756697,119992225132,19110635299,407106784]
    | 4 => ![440467756697,119992225132,19110635299,407106784]
    | 5 => ![1843888917457,110298398082,19080628337,458190335]
    | 7 => ![1866722787777,110370565622,19080628337,449598047]
    | 9 => ![1787398494357,110518987695,20178484337,467847039]
    | 10 => ![2017716274237,110394133332,19080628337,449048316]
    | 12 => ![1901952686506,112634397186,22556110285,442447279]
    | 13 => ![2434017934097,110384631912,19080628337,449048316]
    | 15 => ![1948521423637,110384631912,19080628337,449048316]
    | 16 => ![2257726497737,113821372482,22193161027,380615543]
    | 17 => ![2102101150817,110401531662,19128178037,447038556]
    | 18 => ![2462681886506,116835716726,26442039571,352571467]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103880808, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3796868, 2498535, 2242506]⟩,
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103880808, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3796868, 2498535, 2242506]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103880808, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3796868, 2498535, 2242506]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103880808, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 3528829, 4151940, 3073313, 3073313, 3073313, 3073313, 4151940, 4151940, 4151940, 4151940, 5682280, 3794498, 3796868, 2465231, 2242506]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985281, 123985280, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 104075201, 103880808, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 3490098, 4151940, 3037820, 3037820, 3037820, 3037820, 4151940, 4151940, 4151940, 4151940, 5653972, 3789688, 3796868, 2464083, 2242506]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 103936882, 105175450, 156177514, 170942767],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5753141, 3794498, 3751434, 2468073, 2224417]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 104120234, 103880808, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 3267052, 4151940, 2848370, 2848370, 2848370, 2848370, 4151940, 4151940, 4151940, 4151940, 5466787, 3788123, 3796868, 2456488, 2242506]⟩,
⟨51784,112529757156,10777629724,0,61995776,0,61995776,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 108410833, 107979646, 156523536, 171523323],[3091581, 3091581, 3091581, 3091581, 3091581, 2989504, 2989504, 2474956, 2989504, 2989504, 3430340, 3794498, 2989504, 2989504, 2989504, 2989504, 3794498, 3794498, 3794498, 3794498, 5610298, 3638942, 3653934, 2462311, 2217405]⟩,
⟨46746,110275708249,8757101194,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 140367370, 95481129, 159740748, 159740748, 159740748, 159740748, 95481129, 95481129, 95481129, 95481129, 79854900, 104102101, 103880808, 158130693, 169722927],[2790321, 2790321, 2790321, 2790321, 2790321, 3026529, 3026529, 2790321, 3026529, 3026529, 2766261, 4151940, 2408736, 2408736, 2408736, 2408736, 4151940, 4151940, 4151940, 4151940, 5003827, 3788753, 3796868, 2435547, 2242506]⟩,
⟨49416,110275708249,10639968499,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 104102101, 103880808, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3026529, 3026529, 2790321, 3026529, 3026529, 3361566, 4151940, 2932729, 2932729, 2932729, 2932729, 4151940, 4151940, 4151940, 4151940, 5552567, 3788753, 3796868, 2459968, 2242506]⟩,
⟨48940,113719039537,10548163877,0,61995776,0,61995776,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 131766945, 106678473, 149953300, 149953300, 149953300, 149953300, 106678473, 106678473, 106678473, 106678473, 77109440, 110684208, 107551636, 157598187, 172412757],[2571690, 2571690, 2571690, 2571690, 2571690, 2571722, 2571722, 2371224, 2571722, 2571722, 2955123, 3699175, 2571722, 2571722, 2571722, 2571722, 3699175, 3699175, 3699175, 3699175, 5193737, 3559898, 3668815, 2444415, 2206663]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 104134459, 103936882, 157128105, 169775760],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 3151790, 4144709, 2745491, 2745491, 2745491, 2745491, 4144709, 4144709, 4144709, 4144709, 5362175, 3787628, 3794498, 2452243, 2241626]⟩,
⟨50132,116738407375,9376989325,0,61995776,0,61995776,[163568100, 163568100, 163568100, 163568100, 163568100, 161332127, 161332127, 193007058, 161332127, 161332127, 141765747, 114361214, 161332127, 161332127, 161332127, 161332127, 114361214, 114361214, 114361214, 114361214, 80301295, 115840614, 112562106, 158217275, 172925146],[2345000, 2345000, 2345000, 2345000, 2345000, 2382235, 2382235, 1957931, 2382235, 2382235, 2735554, 3432052, 2382235, 2382235, 2382235, 2382235, 3432052, 3432052, 3432052, 3432052, 4972949, 3385132, 3494605, 2434105, 2200475]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 103936882, 103880808, 156304305, 169722927],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 3553450, 4151940, 3095876, 3095876, 3095876, 3095876, 4151940, 4151940, 4151940, 4151940, 5700274, 3794498, 3796868, 2465961, 2242506]⟩]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 111649428050247645 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 111649428050247645 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 111649428050247645 ≤ 114024292348663955 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![272492556397,64079630957,9163696724,0],
![0,0,0,633304099],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,267104876389,70134893156,1784094157],
![5632854796916,171792075745,0,0],
![0,0,0,0],
![43065895001329,863180481207,35778131736,0],
![17337171977006,0,23682240376,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890848919610,111476029485,19927630687,428596699]
  | some i => match i.val with
    | 1 => ![440467522996,120779143285,19158185395,406637967]
    | 3 => ![440467522996,120779143285,19158185395,406637967]
    | 4 => ![440467522996,120779143285,19158185395,406637967]
    | 5 => ![1843889051790,110400990304,19128177908,447779656]
    | 7 => ![1866722922110,110400990304,19128177908,447779656]
    | 9 => ![1699532452804,110400993304,21258952430,477243963]
    | 10 => ![2017716408570,110400990304,19128177908,447779656]
    | 12 => ![1900137801090,112716594434,22614642398,426920599]
    | 13 => ![2266670880090,110400990304,19128177908,447779656]
    | 15 => ![1948521557970,110400990304,19128177908,447779656]
    | 16 => ![2219272052804,114252179413,22599174030,373854607]
    | 17 => ![2102101285150,110400990304,19128177908,447779656]
    | 18 => ![2433042852804,117924553918,26891175086,344604183]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 119449474, 116068829, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3012415, 3886185, 2621165, 2621165, 2621165, 2621165, 3886185, 3886185, 3886185, 3886185, 5359286, 3284090, 3378743, 2377899, 2170225]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 119449474, 116068829, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 2987953, 3886185, 2600055, 2600055, 2600055, 2600055, 3886185, 3886185, 3886185, 3886185, 5334276, 3284090, 3378743, 2376751, 2170225]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 122115492, 101767890, 138969762, 138969762, 138969762, 138969762, 101767891, 101767891, 101767891, 101767891, 72474001, 119449475, 118581910, 161156438, 176724056],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 3209446, 3886185, 2796952, 2796952, 2796952, 2796952, 3886185, 3886185, 3886185, 3886185, 5538244, 3284090, 3308380, 2385161, 2154592]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 119449474, 116068829, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2826193, 3886185, 2460457, 2460457, 2460457, 2460457, 3886185, 3886185, 3886185, 3886185, 5171618, 3284090, 3378743, 2369156, 2170225]⟩,
⟨51784,112611270116,10759442446,0,61995776,0,61995776,[126204652, 126204652, 126204652, 126204652, 126204652, 134978685, 134978685, 161479548, 134978685, 134978685, 131902070, 114310275, 150107074, 150107074, 150107074, 150107074, 114310275, 114310275, 114310275, 114310275, 75598110, 122709832, 120180601, 161762387, 177225569],[3094956, 3094956, 3094956, 3094956, 3094956, 2884594, 2884594, 2379780, 2884594, 2884594, 2952155, 3433823, 2569162, 2569162, 2569162, 2569162, 3433823, 3433823, 3433823, 3433823, 5298280, 3192805, 3263620, 2375070, 2148535]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 149783485, 101767890, 170456466, 170456466, 170456466, 170456466, 101767891, 101767890, 101767890, 101767890, 81306284, 119449474, 116068829, 162869537, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2574550, 3886185, 2230291, 2230291, 2230291, 2230291, 3886185, 3886185, 3886185, 3886185, 4912182, 3284090, 3378743, 2356633, 2170225]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 119449474, 116068829, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 2900322, 3886185, 2524430, 2524430, 2524430, 2524430, 3886185, 3886185, 3886185, 3886185, 5246158, 3284090, 3378743, 2372636, 2170225]⟩,
⟨48940,114233819716,10441083929,0,61995776,0,61995776,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 147471120, 114254632, 167824950, 167824950, 167824950, 167824950, 114254632, 114254632, 114254632, 114254632, 80568121, 123662234, 120162360, 162726364, 178023405],[2614223, 2614223, 2614223, 2614223, 2614223, 2526040, 2526040, 2321873, 2526040, 2526040, 2613057, 3435757, 2274112, 2274112, 2274112, 2274112, 3435757, 3435757, 3435757, 3435757, 4956084, 3166140, 3264130, 2359017, 2138899]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 141754911, 101767890, 161319796, 161319796, 161319796, 161319796, 101767890, 101767890, 101767890, 101767890, 78743372, 119449474, 116068829, 162372438, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2735792, 3886185, 2382440, 2382440, 2382440, 2382440, 3886185, 3886185, 3886185, 3886185, 5080714, 3284090, 3378743, 2364911, 2170225]⟩,
⟨50132,117897349144,9124214378,0,61995776,0,61995776,[161599520, 161599520, 161599520, 161599520, 161599520, 164564801, 164564801, 170456466, 164564801, 164564801, 157899979, 129133696, 179693191, 179693191, 179693191, 179693191, 129133696, 129133696, 129133696, 129133696, 83897262, 128870973, 125223682, 163372080, 178557832],[2377782, 2377782, 2377782, 2377782, 2377782, 2328402, 2328402, 2230291, 2328402, 2328402, 2439389, 3012947, 2118732, 2118732, 2118732, 2118732, 3012947, 3012947, 3012947, 3012947, 4758087, 3020303, 3122422, 2348264, 2132445]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 131448915, 104547549, 149591375, 149591375, 149591375, 149591375, 104547549, 104547549, 104547549, 104547549, 75453452, 120387272, 116980085, 161734329, 176288316],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 2962106, 3773265, 2577749, 2577749, 2577749, 2577749, 3773265, 3773265, 3773265, 3773265, 5308286, 3257833, 3353229, 2375537, 2159855]⟩]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 117069993627655467 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 117069993627655467 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 117069993627655467 ≤ 119516688656913141 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5554371533,7415976888,707154031],
![0,35567355125,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2162526598741,314791387247,0,1648651962],
![4903369256140,146504899257,74083351198,0],
![44055923685857,0,0,0],
![0,863739051135,57259633907,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890848919610,111476029485,19927630687,429550199]
  | some i => match i.val with
    | 1 => ![440467522996,119913044746,19158185395,406637967]
    | 3 => ![440467522996,119913044746,19158185395,406637967]
    | 4 => ![440467522996,119913043754,19158185395,406637967]
    | 5 => ![1843889051790,110401723195,19128177907,447754543]
    | 7 => ![1866722922110,110401723195,19128177907,447754543]
    | 9 => ![1699532452804,110401723195,20297333215,491883327]
    | 10 => ![2017716408570,110401723195,19128177907,447754543]
    | 12 => ![1899614852804,112739151805,22117952930,427077375]
    | 13 => ![2433961126110,110401723195,19128177907,447754543]
    | 15 => ![1948521557970,110401723195,19128177907,447754543]
    | 16 => ![2305230052804,113050074889,21747977792,388029307]
    | 17 => ![2102101285150,110401723195,19128177907,447754543]
    | 18 => ![2448792452804,117304724821,26717899728,342449303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 118664039, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3306081, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 118664039, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3306081, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 118664039, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3306081, 2411203, 2170225]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 115439622, 118664039, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3384468, 4151940, 2953171, 2953171, 2953171, 2953171, 4151940, 4151940, 4151940, 4151940, 5682280, 3396359, 3306081, 2377899, 2170225]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 118664039, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 3353279, 4151940, 2925332, 2925332, 2925332, 2925332, 4151940, 4151940, 4151940, 4151940, 5653972, 3388542, 3306081, 2376751, 2170225]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 113674484, 118664039, 161156438, 176724056],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5877343, 3455929, 3306081, 2385161, 2154592]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 118664039, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3147036, 4151940, 2741247, 2741247, 2741247, 2741247, 4151940, 4151940, 4151940, 4151940, 5466787, 3336849, 3306081, 2369156, 2170225]⟩,
⟨51784,112633116905,10754567962,0,61995776,0,61995776,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 116121015, 121955116, 161760807, 177224262],[3095929, 3095929, 3095929, 3095929, 3095929, 2885232, 2885232, 2380359, 2885232, 2885232, 3308352, 3794498, 2885232, 2885232, 2885232, 2885232, 3794498, 3794498, 3794498, 3794498, 5613197, 3377281, 3213936, 2375096, 2148551]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 118664039, 118664039, 163374854, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2672192, 4151940, 2327554, 2327554, 2327554, 2327554, 4151940, 4151940, 4151940, 4151940, 5003888, 3306081, 3306081, 2348218, 2170225]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 118664039, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 3241550, 4151940, 2825607, 2825607, 2825607, 2825607, 4151940, 4151940, 4151940, 4151940, 5552567, 3360538, 3306081, 2372636, 2170225]⟩,
⟨48940,113024387829,10692659085,0,61995776,0,61995776,[153110343, 153110343, 153110343, 153110343, 153110343, 146945236, 146945236, 158743758, 146945236, 146945236, 138370971, 104906014, 157468808, 157468808, 157468808, 157468808, 104906014, 104906014, 104906014, 104906014, 77849230, 121080727, 121753801, 162986008, 178238300],[2519149, 2519149, 2519149, 2519149, 2519149, 2621815, 2621815, 2425338, 2621815, 2621815, 2810101, 3760802, 2446569, 2446569, 2446569, 2446569, 3760802, 3760802, 3760802, 3760802, 5142564, 3238418, 3219573, 2354694, 2136304]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 118596947, 118664039, 162372438, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 3031774, 4151940, 2638368, 2638368, 2638368, 2638368, 4151940, 4151940, 4151940, 4151940, 5362175, 3307959, 3306081, 2364911, 2170225]⟩,
⟨50132,117281519311,9258532044,0,61995776,0,61995776,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 122836155, 127614558, 163419653, 178597206],[2360363, 2360363, 2360363, 2360363, 2360363, 2313842, 2313842, 1933612, 2313842, 2313842, 2656303, 3397772, 2313842, 2313842, 2313842, 2313842, 3397772, 3397772, 3397772, 3397772, 4987911, 3189268, 3055481, 2347472, 2131969]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 116013832, 119575295, 161734329, 176288316],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 4034438, 2895919, 2895919, 2895919, 2895919, 4034438, 4034438, 4034438, 4034438, 5624063, 3380282, 3280567, 2375537, 2159855]⟩]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 114719225252297428 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 114719225252297428 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 114719225252297428 ≤ 117165920281555102 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951416,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360358434433,3527044297,2558587034,0],
![0,60648504895,6652659787,632178150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,266790821606,70134893156,1784772598],
![5632854796917,172106130528,0,0],
![0,0,0,0],
![43065895001329,863180481207,36194653976,0],
![17337171977006,0,23265718136,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829374057149,110297630555,19080627811,458190335]
  | some i => match i.val with
    | 1 => ![440467522995,120989838319,19110635299,406637967]
    | 3 => ![440467522995,120989838319,19110635299,406637967]
    | 4 => ![440467522995,120989838319,19110635299,406637967]
    | 5 => ![1843889051789,110297630555,19080627811,458190335]
    | 7 => ![1866722922109,110297630555,19080627811,449598047]
    | 9 => ![1787398297629,110297630555,20178483811,467847039]
    | 10 => ![2017716408569,110307133145,19080627811,448227164]
    | 12 => ![1902885652803,112596124753,22544839085,442279003]
    | 13 => ![2434017737369,110297705029,19080627811,448227164]
    | 15 => ![1948521557969,110297705029,19080627811,448227164]
    | 16 => ![2302684052803,112911921460,21747977893,388029307]
    | 17 => ![2102101285149,110338591843,19128178411,446895804]
    | 18 => ![2435686452803,117821194169,26688003741,356265251]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171801, 126171801, 139271728, 126171801, 126171801, 129157959, 101767891, 146984224, 146984224, 146984224, 146984224, 101767891, 101767891, 101767891, 101767891, 74722124, 119449474, 116068829, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 3012415, 3886185, 2621165, 2621165, 2621165, 2621165, 3886185, 3886185, 3886185, 3886185, 5359286, 3284090, 3378743, 2377899, 2170225]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985281, 123985281, 123985281, 123985280, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 119449474, 116068829, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 2987953, 3886185, 2600055, 2600055, 2600055, 2600055, 3886185, 3886185, 3886185, 3886185, 5334276, 3284090, 3378743, 2376751, 2170225]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767890, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 119449474, 117363471, 161421846, 176649550],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 3089429, 3886185, 2689830, 2689830, 2689830, 2689830, 3886185, 3886185, 3886185, 3886185, 5429317, 3284090, 3342495, 2380741, 2155492]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 119449474, 116068829, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2826193, 3886185, 2460457, 2460457, 2460457, 2460457, 3886185, 3886185, 3886185, 3886185, 5171618, 3284090, 3378743, 2369156, 2170225]⟩,
⟨51784,112490788085,10786324554,0,61995776,0,61995776,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 122685755, 120154359, 161770687, 177232439],[3089846, 3089846, 3089846, 3089846, 3089846, 2988367, 2988367, 2473924, 2988367, 2988367, 2949211, 3436606, 2566621, 2566621, 2566621, 2566621, 3436606, 3436606, 3436606, 3436606, 5295319, 3193479, 3264354, 2374932, 2148452]⟩,
⟨46746,110275708249,8757101194,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 157947545, 101767890, 179747323, 179747323, 170456466, 170456466, 101767890, 101767890, 101767890, 101767890, 83912446, 119449474, 116068829, 163375025, 175429710],[2790321, 2790321, 2790321, 2790321, 2790321, 3026529, 3026529, 2790321, 3026529, 3026529, 2438597, 3886185, 2118078, 2118078, 2230291, 2230291, 3886185, 3886185, 3886185, 3886185, 4757184, 3284090, 3378743, 2348215, 2170225]⟩,
⟨49416,110275708249,10639968499,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 119449474, 116068829, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3026529, 3026529, 2790321, 3026529, 3026529, 2900322, 3886185, 2524430, 2524430, 2524430, 2524430, 3886185, 3886185, 3886185, 3886185, 5246158, 3284090, 3378743, 2372636, 2170225]⟩,
⟨48940,112896602201,10719239904,0,61995776,0,61995776,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 151540392, 111363819, 172455861, 172455861, 172455861, 170456466, 111363819, 111363819, 111363819, 111363819, 81867130, 122686936, 119214664, 162978318, 178231935],[2521965, 2521965, 2521965, 2521965, 2521965, 2621815, 2621815, 2425338, 2621815, 2621815, 2545293, 3536269, 2206143, 2206143, 2206143, 2230291, 3536269, 3536269, 3536269, 3536269, 4878827, 3193446, 3290664, 2354822, 2136381]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 119507181, 116124902, 162372438, 175482544],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 2735792, 3878955, 2382440, 2382440, 2382440, 2382440, 3878955, 3878955, 3878955, 3878955, 5080714, 3282474, 3377173, 2364911, 2169587]⟩,
⟨50132,117793989395,9146758008,0,61995776,0,61995776,[161775087, 161775087, 161775087, 161775087, 161775087, 159833370, 159833370, 191214045, 159833370, 159833370, 158028934, 129133696, 179839945, 179839945, 179839945, 179839945, 129133696, 129133696, 129133696, 129133696, 83938428, 128682113, 125040166, 163380065, 178564441],[2374859, 2374859, 2374859, 2374859, 2374859, 2407193, 2407193, 1979586, 2407193, 2407193, 2437242, 3012947, 2116960, 2116960, 2116960, 2116960, 3012947, 3012947, 3012947, 3012947, 4755639, 3025591, 3127560, 2348131, 2132365]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171801, 126171802, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767891, 101767890, 101767890, 101767890, 74496078, 119449474, 116068829, 161548638, 175429710],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 3032094, 3886185, 2638654, 2638654, 2638654, 2638654, 3886185, 3886185, 3886185, 3886185, 5377280, 3284090, 3378743, 2378630, 2170225]⟩]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 115980471096842844 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 115980471096842844 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 115980471096842844 ≤ 118355335395259154 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951417,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41217644893,0,706028082],
![0,0,7463526984,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,314477332465,71671664845,454581142],
![4903369256141,147109031240,0,1182950143],
![966452927166,0,2833277792,0],
![43089470758691,645564594189,56838042468,0],
![17337171977006,217884379747,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829374057149,110298014805,19080627811,459139553]
  | some i => match i.val with
    | 1 => ![440467522995,120123738787,19110635299,407106784]
    | 3 => ![440467522995,120123738787,19110635299,407106784]
    | 4 => ![440467522995,120123738787,19110635299,407106784]
    | 5 => ![1843889051789,110298014805,19080627811,458190335]
    | 7 => ![1866722922109,110361360805,19080627811,449598047]
    | 9 => ![1787398297629,110507312174,20178483811,473348609]
    | 10 => ![2017716408569,110361360805,19080627811,448212508]
    | 12 => ![1901952852803,112555674692,21431009009,442447279]
    | 13 => ![2434017737369,110384321659,19080627811,448212508]
    | 15 => ![1948521557969,110361360805,19080627811,448212508]
    | 16 => ![2302684052803,113015730874,21747977841,388029307]
    | 17 => ![2102101285149,110401182065,19128178411,446865649]
    | 18 => ![2469666940289,116565829771,26488235089,351615683]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 119161199, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3292161, 2411203, 2170225]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 119161199, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3292161, 2411203, 2170225]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 119161199, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3292161, 2411203, 2170225]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 115439622, 119071932, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 3528829, 4151940, 3073313, 3073313, 3073313, 3073313, 4151940, 4151940, 4151940, 4151940, 5682280, 3396359, 3294661, 2377899, 2170225]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 119161199, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 3490098, 4151940, 3037820, 3037820, 3037820, 3037820, 4151940, 4151940, 4151940, 4151940, 5653972, 3388542, 3292161, 2376751, 2170225]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 114748876, 119071932, 161421846, 176649550],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5753141, 3418573, 3294661, 2380741, 2155492]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 119161199, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 3267052, 4151940, 2848370, 2848370, 2848370, 2848370, 4151940, 4151940, 4151940, 4151940, 5466787, 3336849, 3292161, 2369156, 2170225]⟩,
⟨51784,112529757156,10777629724,0,61995776,0,61995776,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 116149603, 121933250, 161767869, 177230107],[3091581, 3091581, 3091581, 3091581, 3091581, 2989504, 2989504, 2474956, 2989504, 2989504, 3430340, 3794498, 2989504, 2989504, 2989504, 2989504, 3794498, 3794498, 3794498, 3794498, 5610298, 3376481, 3214548, 2374979, 2148480]⟩,
⟨46746,110275708249,8757101194,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 139271728, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 119193469, 119161199, 163375025, 175429710],[2790321, 2790321, 2790321, 2790321, 2790321, 3026529, 3026529, 2790321, 3026529, 3026529, 2790321, 4151940, 2408736, 2408736, 2408736, 2408736, 4151940, 4151940, 4151940, 4151940, 5003827, 3291258, 3292161, 2348215, 2170225]⟩,
⟨49416,110275708249,10639968499,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 119161199, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3026529, 3026529, 2790321, 3026529, 3026529, 3361566, 4151940, 2932729, 2932729, 2932729, 2932729, 4151940, 4151940, 4151940, 4151940, 5552567, 3360538, 3292161, 2372636, 2170225]⟩,
⟨48940,112990084042,10699794651,0,61995776,0,61995776,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 133960217, 105077057, 152449285, 152449285, 152449285, 152449285, 105077057, 105077057, 105077057, 105077057, 77809584, 121049599, 122307034, 162978318, 178231935],[2521965, 2521965, 2521965, 2521965, 2521965, 2621815, 2621815, 2425338, 2621815, 2621815, 2906959, 3754855, 2530158, 2530158, 2530158, 2530158, 3754855, 3754855, 3754855, 3754855, 5145307, 3239289, 3204083, 2354822, 2136381]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 118596947, 119217272, 162372438, 175482544],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 3151790, 4144709, 2745491, 2745491, 2745491, 2745491, 4144709, 4144709, 4144709, 4144709, 5362175, 3307959, 3290591, 2364911, 2169587]⟩,
⟨50132,116465279648,9436560779,0,61995776,0,61995776,[164032035, 164032035, 164032035, 164032035, 164032035, 161719924, 161719924, 193344177, 161719924, 161719924, 142106512, 113684709, 161719924, 161719924, 161719924, 161719924, 113684709, 113684709, 113684709, 113684709, 80410076, 123091402, 127896960, 163482707, 178649392],[2337274, 2337274, 2337274, 2337274, 2337274, 2375777, 2375777, 1953859, 2375777, 2375777, 2728071, 3455573, 2375777, 2375777, 2375777, 2375777, 3455573, 3455573, 3455573, 3455573, 4965483, 3182122, 3047574, 2346422, 2131339]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171802, 126171801, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 115262139, 119071932, 161548638, 175429710],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 3553450, 4151940, 3095876, 3095876, 3095876, 3095876, 4151940, 4151940, 4151940, 4151940, 5700274, 3401329, 3294661, 2378630, 2170225]⟩]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 113581770331779453 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 113581770331779453 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 113581770331779453 ≤ 115956634630195763 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![817902676281,0,0,247829265],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366656804944,13378382665,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41293643977,0,686748062],
![0,0,7415976889,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,460150056333,72716565023,1686904332],
![4903369256140,0,0,0],
![44055923685857,0,0,0],
![0,864885281307,35169964339,0],
![17337171977006,0,23456455742,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1740232492603,110403201681,19128177907,496314543]
  | some i => match i.val with
    | 1 => ![440467522996,119740601946,19158185395,407581597]
    | 3 => ![440467522996,119740601946,19158185395,407581597]
    | 4 => ![440467522996,119740601946,19158185395,407581597]
    | 5 => ![1843889033903,110403201681,19128177907,472467895]
    | 7 => ![1866722904223,110403201681,19128177907,468175838]
    | 9 => ![1863974444103,110403201681,19291521607,468175838]
    | 10 => ![2017716390683,110486491979,19128177907,468175838]
    | 12 => ![1902780635183,112740630291,21918693038,458919383]
    | 13 => ![2433961108223,110403201681,19128177907,468175838]
    | 15 => ![1948521540083,110403201681,19128177907,468175838]
    | 16 => ![2327010199277,113298517234,21532617907,400855662]
    | 17 => ![2102101267263,110403201681,19128177907,468175838]
    | 18 => ![2486280599277,115919059819,25713602430,359820359]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 117052263, 159592557, 175429710],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3351208, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117052263, 159592557, 175429710],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3351208, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 117052263, 159592557, 175429710],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3351208, 2411203, 2170225]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139618808, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 114503277, 117052263, 161361176, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3192346, 3192346, 2782699, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5781533, 3427112, 3351208, 2381751, 2170225]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 123993959, 123993959, 139618808, 123993959, 123993959, 108955956, 95481128, 123993959, 123993959, 123993959, 123993959, 95481128, 95481129, 95481129, 95481129, 69827629, 114782482, 117052263, 161430148, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3156852, 3156852, 2782699, 3156852, 3156852, 3619988, 4151940, 3156852, 3156852, 3156852, 3156852, 4151940, 4151940, 4151940, 4151940, 5749256, 3417404, 3351208, 2380603, 2170225]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140811101, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 114748876, 117052263, 161421846, 175611203],[3162206, 3162206, 3162206, 3162206, 3162206, 3161124, 3161124, 2756517, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5753141, 3418573, 3351208, 2380741, 2168033]⟩,
⟨58946,110464553040,16443468392,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 116322208, 95481128, 132376894, 132376894, 132376894, 132376894, 95481128, 95481128, 95481128, 95481128, 72179112, 116628774, 117052263, 161886239, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3371648, 4151940, 2941728, 2941728, 2941728, 2941728, 4151940, 4151940, 4151940, 4151940, 5561718, 3363065, 3351208, 2373008, 2170225]⟩,
⟨51784,112633116905,10754567962,0,61995776,0,61995776,[126380193, 126380193, 126380193, 126380193, 126380193, 125995835, 125995835, 150733062, 125995835, 125995835, 110715045, 103936882, 125995835, 125995835, 125995835, 125995835, 103936882, 103936882, 103936882, 103936882, 70389172, 115223384, 120343340, 161539064, 177040736],[3090041, 3090041, 3090041, 3090041, 3090041, 3100802, 3100802, 2558737, 3100802, 3100802, 3558826, 3794498, 3100802, 3100802, 3100802, 3100802, 3794498, 3794498, 3794498, 3794498, 5704203, 3402414, 3259063, 2378789, 2150768]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 123993959, 123993959, 139618808, 123993959, 123993959, 136628810, 95481128, 155486195, 155486195, 155486195, 155486195, 95481128, 95481128, 95481128, 95481128, 78661463, 117052263, 117052263, 163143548, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3156852, 3156852, 2782699, 3156852, 3156852, 2848358, 4151940, 2479585, 2479585, 2479585, 2479585, 4151940, 4151940, 4151940, 4151940, 5086380, 3351208, 3351208, 2352070, 2170225]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 123993959, 123993959, 139618808, 123993959, 123993959, 112946518, 95481128, 128535294, 128535294, 128535294, 128535294, 95481128, 95481128, 95481129, 95481128, 71101511, 115782684, 117052263, 161677229, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3156852, 3156852, 2782699, 3156852, 3156852, 3481239, 4151940, 3029702, 3029702, 3029702, 3029702, 4151940, 4151940, 4151940, 4151940, 5647498, 3386754, 3351208, 2376488, 2170225]⟩,
⟨48940,113283366587,10638788651,0,61995776,0,61995776,[154556956, 154556956, 154556956, 154556956, 154556956, 145487949, 145487949, 157169463, 145487949, 145487949, 131411179, 104130192, 149548431, 149548431, 149548431, 149548431, 104130192, 104130192, 104130192, 104130192, 76995871, 120410703, 119887687, 162820491, 178101310],[2495059, 2495059, 2495059, 2495059, 2495059, 2653816, 2653816, 2451554, 2653816, 2653816, 2962935, 3787776, 2578465, 2578465, 2578465, 2578465, 3787776, 3787776, 3787776, 3787776, 5201593, 3257177, 3271821, 2357450, 2137958]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 123993959, 123993959, 139618808, 123993959, 123993959, 120438950, 95481129, 137061825, 137061825, 137061825, 137061825, 95481129, 95481129, 95481129, 95481129, 73493274, 117052263, 117052263, 162141132, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3156852, 3156852, 2782699, 3156852, 3156852, 3256386, 4151940, 2838850, 2838850, 2838850, 2838850, 4151940, 4151940, 4151940, 4151940, 5457106, 3351208, 3351208, 2368763, 2170225]⟩,
⟨50132,115815648285,9578250843,0,61995776,0,61995776,[165135500, 165135500, 165135500, 165135500, 165135500, 158390900, 158390900, 187689925, 158390900, 158390900, 139181232, 111819638, 158390900, 158390900, 158390900, 158390900, 111819638, 111819638, 111819638, 111819638, 79476257, 122358204, 124818469, 163301584, 178499486],[2318899, 2318899, 2318899, 2318899, 2318899, 2431214, 2431214, 2022150, 2431214, 2431214, 2792308, 3520420, 2431214, 2431214, 2431214, 2431214, 3520420, 3520420, 3520420, 3520420, 5030019, 3202650, 3133767, 2349438, 2133149]⟩,
⟨45067,110292635720,10750848825,0,61995776,0,61995776,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139618808, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 113235806, 117052263, 161048071, 175429710],[3392318, 3392318, 3392318, 3392318, 3392318, 3353472, 3353472, 2782699, 3353472, 3353472, 3843186, 4151940, 3353472, 3353472, 3353472, 3353472, 4151940, 4151940, 4151940, 4151940, 5928055, 3471181, 3351208, 2386965, 2170225]⟩]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 113394735777976466 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 113394735777976466 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 113394735777976466 ≤ 115740999067376306 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985544565560,11835888216,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![674688280261,3170148777,2238710101,521347268],
![0,79151257303,9242188560,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022616,426347743531,0,485680077],
![6100235842149,0,75019464092,1051905763],
![0,0,0,124486837],
![42432093660913,857669073525,53074464400,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023651495,133098358930,20971264856,429354159]
  | some i => match i.val with
    | 1 => ![440467563418,123355710055,18342320235,406659964]
    | 3 => ![415724972652,123355710055,18342320235,431059782]
    | 4 => ![415724972652,123355710055,18342320235,431059782]
    | 5 => ![1397627503661,111927114065,18312312747,502962255]
    | 7 => ![1410164745861,111927114065,18312312747,502962255]
    | 9 => ![1293568062341,111930961855,18328924047,522461361]
    | 10 => ![1529516179641,112107977059,19080628347,481451039]
    | 12 => ![1325930170521,112087414043,20131579941,509665150]
    | 13 => ![1820454356121,111927114065,18312312747,502962255]
    | 15 => ![1461173477481,111927114065,18312312747,502962255]
    | 16 => ![1514074851495,114223719231,20537361509,443535947]
    | 17 => ![1577561924261,111927114065,18312312747,502962255]
    | 18 => ![1654081251495,114614263045,23352618901,404003420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 125498240, 94994938, 142819394, 142819394, 142819394, 142819394, 94994938, 94994938, 94994938, 94994938, 67388104, 127199363, 123599381, 159667295, 175429710],[5498091, 5498091, 5498091, 5498091, 5498091, 3744958, 3744958, 2913473, 3744958, 3744958, 3114734, 4172492, 2712416, 2712416, 2712416, 2712416, 4172492, 4172492, 4172492, 4172492, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002778, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,111825888651,12563675157,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 127199362, 123599381, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 3067106, 3167899, 2385543, 2170225]⟩,
⟨49888,111825888651,10470593963,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168382, 170463967, 170463967, 170456466, 170463967, 107168382, 107168382, 107168382, 107168383, 75142637, 127199362, 123599381, 161171355, 175429710],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 2574441, 3682141, 2230200, 2230200, 2230291, 2230200, 3682141, 3682141, 3682141, 3682141, 5329786, 3067106, 3167899, 2384912, 2170225]⟩,
⟨53272,111829805434,13597127793,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 127204870, 123618970, 160819163, 175448167],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 2684253, 3680063, 2337963, 2337963, 2337963, 2337963, 3680063, 3680063, 3680063, 3680063, 5470356, 3066951, 3167351, 2390777, 2170002]⟩,
⟨58946,112007047489,16102101037,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2150170, 2230291, 2150170, 2150170, 3586048, 3586048, 3586048, 3586048, 5201214, 3059973, 3142532, 2378909, 2159915]⟩,
⟨51784,111986431501,10898857252,0,61995776,0,61995776,[106074363, 106074363, 106074363, 106074363, 106074363, 128329675, 128329675, 146945236, 128329675, 128329675, 145680671, 110271876, 165787386, 165787386, 165787386, 165787386, 110271876, 110271876, 110271876, 110271876, 73830817, 127425110, 125745118, 160916916, 176525815],[3720179, 3720179, 3720179, 3720179, 3720179, 3035459, 3035459, 2621815, 3035459, 3035459, 2649584, 3574235, 2308043, 2308043, 2308043, 2308043, 3574235, 3574235, 3574235, 3574235, 5430237, 3060785, 3107822, 2389149, 2156987]⟩,
⟨46746,111825888651,8422897433,0,61995776,0,61995776,[133663588, 133663588, 133663588, 133663588, 133663588, 123729133, 123729133, 133663588, 123729133, 123729133, 150004538, 107168382, 170456466, 193242650, 193242650, 193242650, 107168382, 107168382, 107168382, 107168383, 81532247, 127199362, 123599381, 162410676, 175429710],[2913473, 2913473, 2913473, 2913473, 2913473, 3164266, 3164266, 2913473, 3164266, 3164266, 2570869, 3682141, 2230291, 1955085, 1955085, 1955085, 3682141, 3682141, 3682141, 3682141, 4898743, 3067106, 3167899, 2364274, 2170225]⟩,
⟨49416,111825888651,10306061035,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 150004538, 107168382, 173295900, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2570869, 3682141, 2195997, 2195997, 2195997, 2195997, 3682141, 3682141, 3682141, 3682141, 5274837, 3067106, 3167899, 2382346, 2170225]⟩,
⟨48940,114124836182,10463753704,0,61995776,0,61995776,[121125925, 121125925, 121125925, 121125925, 121125925, 138765395, 138765395, 149907141, 138765395, 138765395, 154859348, 115173299, 176232895, 176232895, 176232895, 176232895, 115173299, 115173299, 115173299, 115173299, 76760870, 129900050, 126223634, 161485225, 176996177],[3237152, 3237152, 3237152, 3237152, 3237152, 2801440, 2801440, 2572491, 2801440, 2801440, 2490024, 3403816, 2160525, 2160525, 2160525, 2160525, 3403816, 3403816, 3403816, 3403816, 5217849, 2996119, 3094424, 2379686, 2151306]⟩,
⟨54848,111825888651,13103679841,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 150004538, 107168382, 170456466, 179757626, 170456466, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2570869, 3682141, 2230291, 2117954, 2230291, 2117954, 3682141, 3682141, 3682141, 3682141, 5149457, 3067106, 3167899, 2376492, 2170225]⟩,
⟨50132,114515634055,9861794880,0,61995776,0,61995776,[132326452, 132326452, 132326452, 132326452, 132326452, 146548147, 146548147, 170456466, 146548147, 146548147, 161689604, 122389716, 184005857, 184005857, 184005857, 184005857, 122389716, 122389716, 122389716, 122389716, 78941250, 130224409, 129543513, 161908129, 177346193],[2942836, 2942836, 2942836, 2942836, 2942836, 2630535, 2630535, 2230291, 2630535, 2630535, 2376282, 3201768, 2066645, 2066645, 2066645, 2066645, 3201768, 3201768, 3201768, 3201768, 5067026, 2988996, 3003948, 2372643, 2147078]⟩,
⟨65075,133097578927,20970138647,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 157247331, 116625275, 170456466, 178950466, 178950466, 178950466, 116625275, 116625275, 116625275, 116625275, 77523171, 130389916, 126699636, 161633080, 177118549],[3127513, 3127513, 3127513, 3127513, 3127513, 2741548, 2741548, 2523427, 2741548, 2741548, 2450258, 3363163, 2230291, 2127702, 2127702, 2127702, 3363163, 3363163, 3363163, 3363163, 5165118, 2985361, 3081097, 2377223, 2149828]⟩]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 119128615606929204 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 119128615606929204 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 119128615606929204 ≤ 121658300449234668 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985544565560,13045147241,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41337882500,8231842049,616475420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2002386863940,311465276040,0,2005833136],
![3490506966796,105696848651,58623408160,0],
![0,0,0,182382048],
![41645122547958,720462249747,39142232681,0],
![16133335159506,187410963202,22265468713,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023496240,133098358930,20971264856,429531708]
  | some i => match i.val with
    | 1 => ![440467445063,123355710055,18342320235,406659964]
    | 3 => ![415725217397,123528151863,18342320235,431059782]
    | 4 => ![415725217397,123528151863,18342320235,431059782]
    | 5 => ![1397627385306,110691401662,18312313297,538650764]
    | 7 => ![1410164627506,110691401662,18312313297,538650764]
    | 9 => ![1293567943986,110965535481,18328924597,537948620]
    | 10 => ![1529516392346,110868855236,19080627997,528587834]
    | 12 => ![1322358696240,111313408306,20131550365,511275384]
    | 13 => ![1820454237766,110691401662,18312313297,538650764]
    | 15 => ![1461173359126,110691401662,18312313297,538650764]
    | 16 => ![1661233579246,111373967531,19080438097,506180844]
    | 17 => ![1577562136966,110691401662,18312313297,538650764]
    | 18 => ![1660196696240,113576042618,23352608337,425219372]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 92583405, 95481128, 105361683, 105361683, 105361683, 105361683, 95481128, 95481128, 95481128, 95481128, 60738826, 103358206, 100432974, 148117535, 162860960],[5498091, 5498091, 5498091, 5498091, 5498091, 3744958, 3744958, 2913473, 3744958, 3744958, 4291846, 4151940, 3744958, 3744958, 3744958, 3744958, 4151940, 4151940, 4151940, 4151940, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 91376334, 95481128, 103988013, 103988013, 103988013, 103988013, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 4352812, 4151940, 3792720, 3792720, 3792720, 3792720, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 91376334, 95481128, 103988013, 103988013, 103988013, 103988013, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 4352812, 4151940, 3792720, 3792720, 3792720, 3792720, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,110581632622,12839693883,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726253, 133663588, 122726253, 122726253, 116263615, 95481128, 132310214, 132310214, 132310214, 132310214, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192345, 2913473, 3192345, 3192345, 3373289, 4151940, 2943193, 2943193, 2943193, 2943193, 4151940, 4151940, 4151940, 4151940, 5888084, 3818959, 3942615, 2577877, 2356776]⟩,
⟨49888,110581632622,10740159715,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 122726253, 122726253, 133663588, 122726253, 122726253, 116875241, 95481128, 133006257, 133006257, 133006257, 133006257, 95481128, 95481128, 95481128, 95481128, 68493359, 103358207, 100432974, 149621595, 162860960],[3485877, 3485877, 3485877, 3485877, 3485877, 3192345, 3192345, 2913473, 3192345, 3192345, 3356164, 4151940, 2927908, 2927908, 2927908, 2927908, 4151940, 4151940, 4151940, 4151940, 5870362, 3818959, 3942615, 2577246, 2356776]⟩,
⟨53272,110620546409,13852055203,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 111187050, 95540882, 126532986, 126532986, 126532986, 126532986, 95540882, 95540882, 95540882, 95540882, 66677553, 103378366, 100452563, 149269403, 162879417],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3542415, 4149414, 3085763, 3085763, 3085763, 3085763, 4149414, 4149414, 4149414, 4149414, 6035176, 3818107, 3941787, 2583111, 2356469]⟩,
⟨58946,110797788464,16369720512,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 122697843, 96262062, 139632488, 139632488, 139632488, 139632488, 96262062, 96262062, 96262062, 96262062, 70352072, 104290628, 101339006, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3193141, 4118928, 2782399, 2782399, 2782399, 2782399, 4118928, 4118928, 4118928, 4118928, 5707156, 3782198, 3904315, 2571243, 2342560]⟩,
⟨51784,111205553574,11073087752,0,61995776,0,61995776,[105788652, 105788652, 105788652, 105788652, 105788652, 128131397, 128131397, 146945236, 128131397, 128131397, 112591605, 97735247, 128131397, 128131397, 128131397, 128131397, 97735247, 97735247, 97735247, 97735247, 67125920, 105142089, 102578712, 149356368, 163948136],[3730113, 3730113, 3730113, 3730113, 3730113, 3041010, 3041010, 2621815, 3041010, 3041010, 3493579, 4056653, 3041010, 3041010, 3041010, 3041010, 4056653, 4056653, 4056653, 4056653, 5994479, 3752593, 3851910, 2581663, 2338672]⟩,
⟨46746,110581632622,8691146886,0,61995776,0,61995776,[133663588, 133663588, 133663588, 133663588, 133663588, 122726253, 122726253, 133663588, 122726253, 122726253, 136891323, 95481128, 155784940, 155784940, 155784940, 155784940, 95481128, 95481128, 95481128, 95481128, 74882969, 103358207, 100432974, 150860916, 162860960],[2913473, 2913473, 2913473, 2913473, 2913473, 3192345, 3192345, 2913473, 3192345, 3192345, 2842594, 4151940, 2474610, 2474610, 2474610, 2474610, 4151940, 4151940, 4151940, 4151940, 5347748, 3818959, 3942615, 2556608, 2356776]⟩,
⟨49416,110581632622,10574072664,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 122726253, 122726253, 133663588, 122726253, 122726253, 119363717, 95481128, 135838190, 135838190, 135838190, 135838190, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3192345, 3192345, 2913473, 3192345, 3192345, 3286491, 4151940, 2865720, 2865720, 2865720, 2865720, 4151940, 4151940, 4151940, 4151940, 5798260, 3818959, 3942615, 2574680, 2356776]⟩,
⟨48940,111346419174,11041695052,0,61995776,0,61995776,[132898641, 132898641, 132898641, 132898641, 132898641, 128919170, 128919170, 139270344, 128919170, 128919170, 129123699, 98244170, 146945236, 146945236, 146945236, 146945236, 98244170, 98244170, 98244170, 98244170, 72403359, 104290398, 101338783, 150379974, 163714432],[2930271, 2930271, 2930271, 2930271, 2930271, 3018954, 3018954, 2790352, 3018954, 3018954, 3013227, 4035140, 2621815, 2621815, 2621815, 2621815, 4035140, 4035140, 4035140, 4035140, 5543867, 3782206, 3904325, 2564617, 2342563]⟩,
⟨54848,110616629626,13373076425,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 125041764, 95481128, 142299915, 142299915, 142299915, 142299915, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3127515, 4151940, 2723824, 2723824, 2723824, 2723824, 4151940, 4151940, 4151940, 4151940, 5647594, 3818959, 3942615, 2568826, 2356776]⟩,
⟨50132,113472496773,10089311894,0,61995776,0,61995776,[132815680, 132815680, 132815680, 132815680, 132815680, 146887662, 146887662, 170456466, 146887662, 146887662, 129073108, 105300116, 146887662, 146887662, 146887662, 146887662, 105300116, 105300116, 105300116, 105300116, 72387209, 109475469, 106377107, 150376841, 164792731],[2932093, 2932093, 2932093, 2932093, 2932093, 2623079, 2623079, 2230291, 2623079, 2623079, 3014644, 3747099, 2623079, 2623079, 2623079, 2623079, 3747099, 3747099, 3747099, 3747099, 5545153, 3601925, 3709653, 2564669, 2324607]⟩,
⟨65075,133097578927,20970138647,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 124332497, 104938021, 141492755, 141492755, 141492755, 141492755, 104938021, 104938021, 104938021, 104938021, 70873893, 106548760, 103533229, 150083320, 164549798],[3127513, 3127513, 3127513, 3127513, 3127513, 2741548, 2741548, 2523427, 2741548, 2741548, 3147373, 3759689, 2741548, 2741548, 2741548, 2741548, 3759689, 3759689, 3759689, 3759689, 5665617, 3703685, 3811561, 2569557, 2328652]⟩]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 111112264779561666 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 111112264779561666 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 111112264779561666 ≤ 113641949621867130 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1269131572173,10759613394,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![631454629988,82332108523,2380553141,487485992],
![0,0,9083734000,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1727441448377,426347743531,0,528807876],
![6100235842148,0,75019464092,1133264802],
![0,0,0,0],
![42432093660913,641896305446,28438335507,0],
![17337171977006,215772768079,24636128894,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1220544869395,132172163096,21145358800,458806682]
  | some i => match i.val with
    | 1 => ![440467563418,123282104215,18358931755,406520032]
    | 3 => ![415724972652,123282104215,18358931755,432399505]
    | 4 => ![415724972652,123282104215,18358931755,432399505]
    | 5 => ![1071753231741,112992686444,18328924266,536823530]
    | 7 => ![1190496177241,112992689444,18328924266,536823530]
    | 9 => ![1001534081501,113211344866,18328924266,564066480]
    | 10 => ![1172989062321,113096596808,18708331866,526200634]
    | 12 => ![1001534081501,113211344866,20229713093,564066480]
    | 13 => ![1375986777821,112992689444,18328924266,536823530]
    | 15 => ![1108680326261,112992689444,18328924266,536823530]
    | 16 => ![1108949809101,112992689444,18328924266,536823530]
    | 17 => ![1197915231841,112992686444,18328924266,536823530]
    | 18 => ![1063384869395,113191696090,19204240866,529624680]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123281324212,18357856043,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 109273199, 109273199, 133784840, 109273199, 109273199, 126826202, 96000129, 144330640, 144330640, 144330640, 144330640, 96000129, 96000129, 96000129, 96000129, 67388104, 127199363, 123599381, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 3608958, 3608958, 2910811, 3608958, 3608958, 3077554, 4130000, 2679230, 2679230, 2679230, 2679230, 4130000, 4130000, 4130000, 4130000, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,123281324212,18357856043,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 107899529, 107899529, 133784840, 107899529, 107899529, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3656719, 3656719, 2910811, 3656719, 3656719, 3111350, 4168624, 2709395, 2709395, 2709395, 2709395, 4168624, 4168624, 4168624, 4168624, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,123281324212,18357856043,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 107899529, 107899529, 133784840, 107899529, 107899529, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199363, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3656719, 3656719, 2910811, 3656719, 3656719, 3111350, 4168624, 2709395, 2709395, 2709395, 2709395, 4168624, 4168624, 4168624, 4168624, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,112891461030,12327294602,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422441, 123422441, 133784840, 123422441, 123422441, 145006297, 107168382, 165019935, 165019935, 165019935, 165019935, 107168382, 107168382, 107168382, 107168382, 73191624, 127199362, 123599381, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2910811, 3172853, 3172853, 2664393, 3682141, 2320823, 2320823, 2320823, 2320823, 3682141, 3682141, 3682141, 3682141, 5481119, 3067106, 3167899, 2391214, 2170225]⟩,
⟨49888,112891461030,10239739691,0,61995776,0,61995776,[114470738, 114470738, 114470738, 114470738, 114470738, 123422441, 123422441, 133784840, 123422441, 123422441, 150799194, 107168382, 171612363, 171612363, 170456466, 171612363, 107168382, 107168382, 107168382, 107168382, 75040854, 127199363, 123599381, 161151613, 175429710],[3428243, 3428243, 3428243, 3428243, 3428243, 3172853, 3172853, 2910811, 3172853, 3172853, 2557636, 3682141, 2216330, 2216330, 2230291, 2216330, 3682141, 3682141, 3682141, 3682141, 5336826, 3067106, 3167899, 2385241, 2170225]⟩,
⟨53272,112906080256,13370235169,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841373, 123841373, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199363, 123599381, 160580834, 175429710],[4117269, 4117269, 4117269, 4117269, 4117269, 3161124, 3161124, 2910811, 3161124, 3161124, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5568169, 3067106, 3167899, 2394746, 2170225]⟩,
⟨58946,112995539707,15883339164,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149945107, 108533158, 170456466, 170640395, 170456466, 170456466, 108533158, 108533158, 108533158, 108533158, 74768209, 127345713, 124046795, 161098731, 175851274],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 2571859, 3634689, 2230291, 2228069, 2230291, 2230291, 3634689, 3634689, 3634689, 3634689, 5355686, 3063008, 3155372, 2386122, 2165134]⟩,
⟨51784,112891461030,10696925884,0,61995776,0,61995776,[96301307, 96301307, 96301307, 96301307, 96301307, 123422442, 123422442, 147661536, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199362, 125841252, 160580834, 176247657],[4117269, 4117269, 4117269, 4117269, 4117269, 3172853, 3172853, 2609886, 3172853, 3172853, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5568169, 3067106, 3105131, 2394746, 2160346]⟩,
⟨46746,112891461030,8193170431,0,61995776,0,61995776,[132306361, 132306361, 132306361, 132306361, 132306361, 123422442, 123422442, 133784840, 123422442, 123422442, 151161141, 107168382, 181910524, 170456466, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 77929574, 127199363, 123599381, 161711906, 175429710],[2943277, 2943277, 2943277, 2943277, 2943277, 3172853, 3172853, 2910811, 3172853, 3172853, 2551609, 3682141, 2091952, 2230291, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5137007, 3067106, 3167899, 2375911, 2170225]⟩,
⟨49416,112891461030,10076537703,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133784840, 123422442, 123422442, 146807789, 107168382, 167070068, 167070068, 167070068, 167070068, 107168382, 107168382, 107168382, 107168382, 73766703, 127199363, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2910811, 3172853, 3172853, 2624833, 3682141, 2286683, 2286683, 2286683, 2286683, 3682141, 3682141, 3682141, 3682141, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,112906080256,10717268364,0,61995776,0,61995776,[106629731, 106629731, 106629731, 106629731, 106629731, 123841373, 123841373, 133784840, 123841373, 123841373, 146820929, 107168383, 167085022, 167085022, 167085022, 167085022, 107168383, 107168383, 107168383, 107168383, 73770898, 127199363, 123599381, 160905294, 175429710],[3700869, 3700869, 3700869, 3700869, 3700869, 3161124, 3161124, 2910811, 3161124, 3161124, 2624544, 3682141, 2286434, 2286434, 2286434, 2286434, 3682141, 3682141, 3682141, 3682141, 5435006, 3067106, 3167899, 2389343, 2170225]⟩,
⟨54848,112891461030,12866293513,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 151161141, 107168382, 170456466, 172024265, 172024265, 170456466, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2910811, 3172853, 3172853, 2551609, 3682141, 2230291, 2211355, 2211355, 2230291, 3682141, 3682141, 3682141, 3682141, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,113090763825,10172571061,0,61995776,0,61995776,[102248492, 102248492, 102248492, 102248492, 102248492, 129133696, 129133696, 140174012, 129133696, 129133696, 144598035, 109452383, 164555325, 164555325, 164555325, 164555325, 109452383, 109452383, 109452383, 109452383, 73061297, 127479613, 124631593, 160767660, 176402284],[3865869, 3865869, 3865869, 3865869, 3865869, 3012947, 3012947, 2770507, 3012947, 3012947, 2673358, 3602728, 2328560, 2328560, 2328560, 2328560, 3602728, 3602728, 3602728, 3602728, 5491493, 3059259, 3138999, 2391635, 2158479]⟩,
⟨65075,132171383093,21144232591,0,61995776,0,61995776,[117360035, 117360035, 117360035, 117360035, 117360035, 138223181, 138223181, 154124246, 138223181, 138223181, 152265127, 115255930, 173280623, 173280623, 173280623, 173280623, 115255930, 115255930, 115255930, 115255930, 75508815, 130581036, 126885346, 161242378, 176795184],[3342591, 3342591, 3342591, 3342591, 3342591, 2813347, 2813347, 2502265, 2813347, 2813347, 2533224, 3401502, 2196181, 2196181, 2196181, 2196181, 3401502, 3401502, 3401502, 3401502, 5304456, 2981165, 3075898, 2383730, 2153733]⟩]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 117036514607428542 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 117036514607428542 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 117036514607428542 ≤ 119566199449734006 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691258747500,5463183131,4951531986,0],
![0,76858222949,6529366675,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022616,223119963137,0,451972888],
![6100235842149,203227780395,75019464092,1066708702],
![0,0,0,143391088],
![42432093660913,857669073525,29014122082,0],
![17337171977006,0,24060342318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973783402,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467315847,123355710055,18342320235,406667418]
    | 3 => ![436927793841,123510453416,18342320235,410030684]
    | 4 => ![436927793841,123510452424,18342320235,410030684]
    | 5 => ![1397627503662,100612884081,18312312747,482343377]
    | 7 => ![1410164745862,100612884081,18312312747,477565776]
    | 9 => ![1293568062342,100616731871,18328924047,522461361]
    | 10 => ![1529516179642,100793747075,19080628347,447698617]
    | 12 => ![1385864451496,100882735601,21325106021,486826017]
    | 13 => ![1820454356122,100612887081,18312312747,469209833]
    | 15 => ![1461173477482,100612884081,18312312747,469209833]
    | 16 => ![1569149689662,102112501835,19991981333,426996975]
    | 17 => ![1577561924262,100612884081,18312312747,469209833]
    | 18 => ![1745920051496,103500418851,23486329845,386550639]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 127199363, 123599381, 159603249, 175429710],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 3143695, 4209593, 2738266, 2738266, 2738266, 2738266, 4209593, 4209593, 4209593, 4209593, 6000653, 3067106, 3167899, 2411025, 2170225]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 127199363, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 127199362, 123599381, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 3067106, 3167899, 2385543, 2170225]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168383, 170463967, 170463967, 170463967, 170456466, 107168383, 107168383, 107168383, 107168383, 75142637, 127199362, 123599381, 161171355, 175429710],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 2574441, 3682141, 2230200, 2230200, 2230200, 2230291, 3682141, 3682141, 3682141, 3682141, 5329786, 3067106, 3167899, 2384912, 2170225]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 127204870, 123618970, 160819163, 175448167],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 2684253, 3680063, 2337963, 2337963, 2337963, 2337963, 3680063, 3680063, 3680063, 3680063, 5470356, 3066951, 3167351, 2390777, 2170002]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 170456466, 177090198, 177090198, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2230291, 2150170, 2150170, 2230291, 3586048, 3586048, 3586048, 3586048, 5201214, 3059973, 3142532, 2378909, 2159915]⟩,
⟨51784,100781901706,13398826535,0,61995776,0,61995776,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 127579366, 127152578, 161097953, 176675651],[3553470, 3553470, 3553470, 3553470, 3553470, 3000465, 3000465, 2476739, 3000465, 3000465, 2594182, 3497282, 2252632, 2252632, 2252632, 2252632, 3497282, 3497282, 3497282, 3497282, 5355964, 3056466, 3068416, 2386135, 2155177]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 169806158, 107168383, 193242650, 193242650, 193242650, 170456466, 107168383, 107168383, 107168383, 107168383, 81532247, 127199363, 123599381, 162410676, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2241120, 3682141, 1955085, 1955085, 1955085, 2230291, 3682141, 3682141, 3682141, 3682141, 4898743, 3067106, 3167899, 2364274, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2230291, 2195997, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5274837, 3067106, 3167899, 2382346, 2170225]⟩,
⟨48940,102013165910,12983114553,0,61995776,0,61995776,[125531925, 125531925, 125531925, 125531925, 125531925, 135080394, 135080394, 145926265, 135080394, 135080394, 157546195, 113211500, 179290579, 179290579, 179290579, 179290579, 113211500, 113211500, 113211500, 113211500, 77618575, 129238181, 125580497, 161651585, 177133864],[3113791, 3113791, 3113791, 3113791, 3113791, 2882361, 2882361, 2644191, 2882361, 2882361, 2445281, 3472026, 2123595, 2123595, 2123595, 2123595, 3472026, 3472026, 3472026, 3472026, 5158519, 3010653, 3112431, 2376915, 2149643]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729132, 123729132, 157956599, 107168383, 179757626, 170456466, 170456466, 170456466, 107168382, 107168382, 107168383, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2230291, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 3067106, 3167899, 2376492, 2170225]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 129701191, 162185537, 177575790],[2781498, 2781498, 2781498, 2781498, 2781498, 2611824, 2611824, 2218503, 2611824, 2611824, 2301672, 3106815, 2230291, 2005063, 2005063, 2230291, 3106815, 3106815, 3106815, 3106815, 4968093, 2985341, 3000486, 2368023, 2144305]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 129127288, 125472742, 161300664, 176843424],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 2539662, 3483455, 2201495, 2201495, 2201495, 2201495, 3483455, 3483455, 3483455, 3483455, 5283670, 3013127, 3115448, 2382759, 2153151]⟩]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 115832879079524995 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 115832879079524995 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 115832879079524995 ≤ 118279574108782669 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444100,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1502231691144,31825877722,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5035219037,8730477877,0],
![0,36435738656,0,530230352],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1],
![0,0,0,0],
![0,0,0,0],
![1902591822756,458250819267,68513312070,631007336],
![4903369256141,0,0,1205741744],
![388613857612,0,0,0],
![43667309828245,866784518372,37825392073,0],
![17337171977006,0,25004280961,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![811155967096,112260226834,19779616675,542778687]
  | some i => match i.val with
    | 1 => ![440467522996,125565171267,17843684407,407247638]
    | 3 => ![440467522996,125565171267,17843684407,407247638]
    | 4 => ![440467522996,125565171267,17843684407,407247638]
    | 5 => ![757044136342,91784223024,17813676919,624753999]
    | 7 => ![910790767096,93069270565,19193894459,565651922]
    | 9 => ![716307865462,91834334108,17837919685,624010238]
    | 10 => ![828644137842,95395825754,19779526975,542778687]
    | 12 => ![663453567096,91784223024,18247606519,668068934]
    | 13 => ![1024314171302,91784223024,17813676919,624753999]
    | 15 => ![829279110922,91784223024,17813676919,624753999]
    | 16 => ![634772422302,91861429468,17813676919,699626062]
    | 17 => ![835221637922,91801050472,17813676919,624010238]
    | 18 => ![651983238522,91784223024,18221798119,679606800]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 3600082, 3600082, 2993399, 3600082, 3600082, 4119655, 4151940, 3600082, 3600082, 3600082, 3600082, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3510825, 2411203, 2170225]⟩,
⟨66736,125564391264,17842608695,135946601,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 3600082, 3600082, 2993399, 3600082, 3600082, 4119655, 4151940, 3600082, 3600082, 3600082, 3600082, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3510825, 2411203, 2170225]⟩,
⟨66736,125564391264,17842608695,135946601,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 3600082, 3600082, 2993399, 3600082, 3600082, 4119655, 4151940, 3600082, 3600082, 3600082, 3600082, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3510825, 2411203, 2170225]⟩,
⟨53888,91667826948,17035425647,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 130023911, 118912828, 118912828, 110219299, 95481128, 125431668, 125431668, 125431668, 125431668, 95481128, 95481128, 95481128, 95481128, 64814475, 110846351, 111602123, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2993399, 3299115, 3299115, 3576063, 4151940, 3116598, 3116598, 3116598, 3116598, 4151940, 4151940, 4151940, 4151940, 6213150, 3554261, 3527983, 2396795, 2170225]⟩,
⟨49888,93042361916,14540010052,0,61995776,0,61995776,[112443253, 112443253, 112443253, 112443253, 112443253, 129687917, 129687917, 140100816, 129687917, 129687917, 117719877, 100447085, 133967469, 133967469, 133967469, 133967469, 100447085, 100447085, 100447085, 100447085, 67208838, 112726311, 113723587, 160922210, 176530197],[3498738, 3498738, 3498738, 3498738, 3498738, 3000777, 3000777, 2772115, 3000777, 3000777, 3332516, 3942018, 2906800, 2906800, 2906800, 2906800, 3942018, 3942018, 3942018, 3942018, 5986953, 3488896, 3454221, 2389061, 2156934]⟩,
⟨53272,91718327211,17836886983,0,61995776,0,61995776,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 108231976, 95481128, 123170056, 123170056, 123170056, 123170056, 95481128, 95481128, 95481128, 95481128, 64180074, 110348245, 111922456, 160334755, 175429710],[4501470, 4501470, 4501470, 4501470, 4501470, 3258598, 3258598, 2993399, 3258598, 3258598, 3645160, 4151940, 3179920, 3179920, 3179920, 3179920, 4151940, 4151940, 4151940, 4151940, 6278278, 3571579, 3516845, 2398844, 2170225]⟩,
⟨58946,95395045751,19778480619,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 129406794, 129406794, 144178889, 129406794, 129406794, 113712322, 102456783, 129406794, 129406794, 129406794, 129406794, 102456783, 102456783, 102456783, 102456783, 65929531, 111721849, 114382427, 160674078, 176324830],[3863622, 3863622, 3863622, 3863622, 3863622, 3006950, 3006950, 2682562, 3006950, 3006950, 3454613, 3857064, 3006950, 3006950, 3006950, 3006950, 3857064, 3857064, 3857064, 3857064, 6103071, 3523820, 3431314, 2393193, 2159414]⟩,
⟨51784,91667826948,15432370767,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 118912827, 118912828, 133191276, 118912828, 118912828, 105653454, 95481128, 120235648, 120235648, 120235648, 120235648, 95481128, 95481128, 95481128, 95481128, 63356948, 109701959, 111602123, 160175102, 175911854],[4876411, 4876411, 4876411, 4876411, 4876411, 3299115, 3299115, 2923845, 3299115, 3299115, 3734814, 4151940, 3262078, 3262078, 3262078, 3262078, 4151940, 4151940, 4151940, 4151940, 6362781, 3594050, 3527983, 2401503, 2164402]⟩,
⟨46746,91667826948,12768778742,0,61995776,0,61995776,[126458483, 126458483, 126458483, 126458483, 126458483, 118912827, 118912827, 130023911, 118912827, 118912827, 123258143, 95481128, 140270120, 140270120, 140270120, 140270120, 95481128, 95481128, 95481128, 95481128, 68976784, 111602123, 111602123, 161265119, 175429710],[3087849, 3087849, 3087849, 3087849, 3087849, 3299115, 3299115, 2993399, 3299115, 3299115, 3177453, 4151940, 2768397, 2768397, 2768397, 2768397, 4151940, 4151940, 4151940, 4151940, 5826484, 3527983, 3527983, 2383351, 2170225]⟩,
⟨49416,91667826948,14648089390,0,61995776,0,61995776,[102380079, 102380079, 102380079, 102380079, 102380079, 118912827, 118912827, 130023911, 118912827, 118912827, 113743308, 95481128, 129442057, 129442057, 129442057, 129442057, 95481128, 95481128, 95481128, 95481128, 65939422, 111602123, 111602123, 160675996, 175429710],[3860307, 3860307, 3860307, 3860307, 3860307, 3299115, 3299115, 2993399, 3299115, 3299115, 3453536, 4151940, 3006176, 3006176, 3006176, 3006176, 4151940, 4151940, 4151940, 4151940, 6102173, 3527983, 3527983, 2393161, 2170225]⟩,
⟨48940,91745622782,15118876640,0,61995776,0,61995776,[78366912, 78366912, 78366912, 78366912, 78366912, 118643332, 118643332, 130023911, 118643332, 118643332, 104254254, 95481128, 118643332, 118643332, 118643332, 118643332, 95481128, 95481128, 95481128, 95481128, 62910290, 109351261, 112095597, 160088469, 175429710],[5106755, 5106755, 5106755, 5106755, 5106755, 3306661, 3306661, 2993399, 3306661, 3306661, 3783463, 4151940, 3306661, 3306661, 3306661, 3306661, 4151940, 4151940, 4151940, 4151940, 6408635, 3606244, 3510825, 2402945, 2170225]⟩,
⟨54848,91684767106,17590683230,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 130023911, 119398268, 119398268, 114033215, 95481128, 129771976, 129771976, 129771976, 129771976, 95481128, 95481128, 95481128, 95481128, 66031967, 111709578, 111709578, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2993399, 3285524, 3285524, 3443456, 4151940, 2998931, 2998931, 2998931, 2998931, 4151940, 4151940, 4151940, 4151940, 6093773, 3524247, 3524247, 2392862, 2170225]⟩,
⟨50132,91667826948,14845093767,0,61995776,0,61995776,[80491693, 80491693, 80491693, 80491693, 80491693, 118912828, 118912828, 133002899, 118912828, 118912828, 105093883, 95481128, 119598846, 119598846, 119598846, 119598846, 95481128, 95481128, 95481128, 95481128, 63178320, 109561707, 111602123, 160140456, 175883178],[4960629, 4960629, 4960629, 4960629, 4960629, 3299115, 3299115, 2927982, 3299115, 3299115, 3754270, 4151940, 3279908, 3279908, 3279908, 3279908, 4151940, 4151940, 4151940, 4151940, 6381119, 3598927, 3527983, 2402079, 2164748]⟩,
⟨57995,112259446831,19778529406,0,61995776,0,61995776,[100142655, 100142655, 100142655, 100142655, 100142655, 128435888, 128435888, 144178889, 128435888, 128435888, 112859167, 102456783, 128435888, 128435888, 128435888, 128435888, 102456783, 102456783, 102456783, 102456783, 65657183, 111508013, 114382427, 160621253, 176281110],[3954887, 3954887, 3954887, 3954887, 3954887, 3032485, 3032485, 2682562, 3032485, 3032485, 3484277, 3857064, 3032485, 3032485, 3032485, 3032485, 3857064, 3857064, 3857064, 3857064, 6127791, 3531255, 3431314, 2394073, 2159942]⟩]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 107464379635961654 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 107464379635961654 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 107464379635961654 ≤ 109911074665219328 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1256887646732,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3637508708,0,0],
![0,37676079231,8277232316,644233307],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1944176564868,294834281726,0,1731497887],
![4903369256141,164184683696,71123203523,0],
![640314497666,0,0,0],
![43415609188191,650228984914,60219781582,0],
![17337171977006,215787387305,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1128983669396,113046568489,19631197935,497843831]
  | some i => match i.val with
    | 1 => ![440467522995,123556834866,18296929967,407869623]
    | 3 => ![440467522995,123556834866,18296929967,407869623]
    | 4 => ![440467522995,123556834866,18296929967,407869623]
    | 5 => ![1071753231742,91850828544,18266922479,524964625]
    | 7 => ![1138194869396,93256461730,19679859095,493624916]
    | 9 => ![1001534081502,92156977560,18328924379,564066480]
    | 10 => ![1172989269396,92688636098,20403062633,478650830]
    | 12 => ![996235669396,92197355580,18991153379,567017049]
    | 13 => ![1376060935262,91934501612,18266922479,510708622]
    | 15 => ![1108680326262,91850828544,18266922479,510708622]
    | 16 => ![1111891277202,91850828544,18266922479,510708622]
    | 17 => ![1197915231842,91850828544,18266922479,510708622]
    | 18 => ![1197802869396,93935751286,20900691623,469957454]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 4209382, 4151940, 3680354, 3680354, 3680354, 3680354, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 4209382, 4151940, 3680354, 3680354, 3680354, 3680354, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 4209382, 4151940, 3680354, 3680354, 3680354, 3680354, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422441, 133332273, 123422442, 123422442, 113603304, 95481128, 129282729, 129282729, 129282729, 129282729, 95481128, 95481128, 95481128, 95481128, 66542346, 112203008, 115173299, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2920749, 3172853, 3172853, 3458403, 4151940, 3009675, 3009675, 3009675, 3009675, 4151940, 4151940, 4151940, 4151940, 6047448, 3507091, 3403816, 2391214, 2170225]⟩,
⟨49888,93229585679,14499448373,0,61995776,0,61995776,[109441754, 109441754, 109441754, 109441754, 109441754, 132971458, 132971458, 143647998, 132971458, 132971458, 116844663, 100564777, 132971458, 132971458, 132971458, 132971458, 100564777, 100564777, 100564777, 100564777, 67577065, 113015428, 116839873, 160993631, 176589309],[3603097, 3603097, 3603097, 3603097, 3603097, 2928672, 2928672, 2694220, 2928672, 2928672, 3357020, 3937043, 2928672, 2928672, 2928672, 2928672, 3937043, 3937043, 3937043, 3937043, 5953531, 3478843, 3357155, 2387872, 2156220]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841372, 123841372, 110177639, 95533945, 125384257, 125384257, 125384257, 125384257, 95533945, 95533945, 95533945, 95533945, 65448792, 111344392, 115246414, 160580834, 175498601],[4117269, 4117269, 4117269, 4117269, 4117269, 3161124, 3161124, 2910811, 3161124, 3161124, 3577511, 4149707, 3117926, 3117926, 3117926, 3117926, 4149707, 4149707, 4149707, 4149707, 6148031, 3536944, 3401769, 2394746, 2169393]⟩,
⟨58946,92577552290,20402016277,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 133003330, 133003330, 148730244, 133003330, 133003330, 118542114, 98209094, 134903189, 134903189, 134903189, 134903189, 98209094, 98209094, 98209094, 98209094, 68118931, 113440881, 116523531, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 2927972, 2927972, 2592090, 2927972, 2927972, 3309495, 4036623, 2886252, 2886252, 2886252, 2886252, 4036623, 4036623, 4036623, 4036623, 5904348, 3464051, 3366012, 2386122, 2155169]⟩,
⟨51784,91880669446,15384881071,0,61995776,0,61995776,[95791824, 95791824, 95791824, 95791824, 95791824, 125090086, 125090086, 138618627, 125090086, 125090086, 109919144, 95691377, 125090086, 125090086, 125090086, 125090086, 95691377, 95691377, 95691377, 95691377, 65366274, 111279603, 115543606, 160564829, 176234411],[4138806, 4138806, 4138806, 4138806, 4138806, 3126162, 3126162, 2804663, 3126162, 3126162, 3586499, 4143052, 3126162, 3126162, 3126162, 3126162, 4143052, 4143052, 4143052, 4143052, 6156502, 3539197, 3393448, 2395013, 2160506]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422441, 123422441, 128449016, 95481128, 146177434, 146177434, 146177434, 146177434, 95481128, 95481128, 95481128, 95481128, 71281451, 115461775, 115173299, 161712130, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3032117, 4151940, 2638675, 2638675, 2638675, 2638675, 4151940, 4151940, 4151940, 4151940, 5633174, 3395739, 3403816, 2375907, 2170225]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 115404796, 95481128, 131332862, 131332862, 131332862, 131332862, 95481128, 95481128, 95481128, 95481128, 67117425, 112654537, 115173299, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2920749, 3172853, 3172853, 3397334, 4151940, 2964655, 2964655, 2964655, 2964655, 4151940, 4151940, 4151940, 4151940, 5995250, 3491391, 3403816, 2389356, 2170225]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[106912591, 106912591, 106912591, 106912591, 106912591, 123422442, 123422442, 133332273, 123422442, 123422442, 115561450, 95481128, 131511137, 131511137, 131511137, 131511137, 95481128, 95481128, 95481128, 95481128, 67167433, 112693801, 115173299, 160914179, 175429710],[3691034, 3691034, 3691034, 3691034, 3691034, 3172853, 3172853, 2920749, 3172853, 3172853, 3392948, 4151940, 2960740, 2960740, 2960740, 2960740, 4151940, 4151940, 4151940, 4151940, 5990711, 3490026, 3403816, 2389195, 2170225]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 119758147, 95481128, 136287059, 136287059, 136287059, 136287059, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3275448, 4151940, 2855863, 2855863, 2855863, 2855863, 4151940, 4151940, 4151940, 4151940, 5869114, 3453454, 3403816, 2384868, 2170225]⟩,
⟨50132,93826351031,14374301511,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 136280811, 136280811, 152559187, 136280811, 136280811, 119752657, 102720787, 136280811, 136280811, 136280811, 136280811, 102720787, 102720787, 102720787, 102720787, 68505366, 113744294, 118279534, 161173683, 176738329],[3403816, 3403816, 3403816, 3403816, 3403816, 2856000, 2856000, 2528328, 2856000, 2856000, 3275601, 3845904, 2856000, 2856000, 2856000, 2856000, 3845904, 3845904, 3845904, 3845904, 5869273, 3453501, 3316846, 2384873, 2154420]⟩,
⟨57995,113045788486,19630110666,0,61995776,0,61995776,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 116395289, 100292523, 132460061, 132460061, 132460061, 132460061, 100292523, 100292523, 100292523, 100292523, 67433614, 112902796, 116750619, 160965808, 176566281],[3633892, 3633892, 3633892, 3633892, 3633892, 2939902, 2939902, 2706352, 2939902, 2939902, 3369602, 3948552, 2939902, 2939902, 2939902, 2939902, 3948552, 3948552, 3948552, 3948552, 5966551, 3482760, 3359654, 2388335, 2156498]⟩]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 109652691412671223 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 109652691412671223 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 109652691412671223 ≤ 112099386441928897 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1222873254812,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4049654460,0,644233307],
![0,37263933480,8277232316,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978190956788,294787571806,71123203523,1731497887],
![4903369256140,164231393616,0,0],
![640314497666,0,0,0],
![43415609188191,650273220855,35583837203,0],
![17337171977006,215743151364,24635944379,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733769023,94538693319,18697741226,537226399]
  | some i => match i.val with
    | 1 => ![440467522996,123556834866,18296929967,407869623]
    | 3 => ![440467522996,123556834866,18296929967,407869623]
    | 4 => ![440467522996,123556834866,18296929967,407869623]
    | 5 => ![1071753231743,91850829535,18266922479,524964625]
    | 7 => ![1149944069397,93074504811,19496910727,488243693]
    | 9 => ![1007758009503,92065519838,18328924379,560600654]
    | 10 => ![1172989269397,92688636097,20403062633,478650830]
    | 12 => ![997629269397,92142241378,18994288979,566241081]
    | 13 => ![1376060935263,91934501611,18266922479,510708622]
    | 15 => ![1108680326263,91850829535,18266922479,510708622]
    | 16 => ![1111891277203,91850828543,18266922479,510708622]
    | 17 => ![1197915231843,91850828543,18266922479,510708622]
    | 18 => ![1217732869397,93157456827,22078892905,462975702]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 4293193, 4151940, 3746014, 3746014, 3746014, 3746014, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 4293193, 4151940, 3746014, 3746014, 3746014, 3746014, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 4293193, 4151940, 3746014, 3746014, 3746014, 3746014, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 111943903, 95481128, 127394300, 127394300, 127394300, 127394300, 95481129, 95481128, 95481128, 95481128, 66542346, 112203008, 115173299, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2920749, 3172853, 3172853, 3516100, 4151940, 3061648, 3061648, 3061648, 3061648, 4151940, 4151940, 4151940, 4151940, 6047448, 3507091, 3403816, 2391214, 2170225]⟩,
⟨49888,93047432956,14538911421,0,61995776,0,61995776,[110571478, 110571478, 110571478, 110571478, 110571478, 131735323, 131735323, 142312611, 131735323, 131735323, 115758446, 99906691, 131735323, 131735323, 131735323, 131735323, 99906691, 99906691, 99906691, 99906691, 67760039, 113159092, 116624132, 161029121, 176618682],[3563818, 3563818, 3563818, 3563818, 3563818, 2955817, 2955817, 2723545, 2955817, 2955817, 3387433, 3964862, 2955817, 2955817, 2955817, 2955817, 3964862, 3964862, 3964862, 3964862, 5936923, 3473848, 3363195, 2387281, 2155865]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95533945, 123841372, 123841372, 123841372, 123841372, 95533945, 95533945, 95533945, 95533945, 65545720, 111420497, 115246414, 160599634, 175498601],[4091971, 4091971, 4091971, 4091971, 4091971, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4149707, 3161124, 3161124, 3161124, 3161124, 4149707, 4149707, 4149707, 4149707, 6138080, 3534298, 3401769, 2394433, 2169393]⟩,
⟨58946,92577552290,20402016277,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 133003330, 133003330, 148730244, 133003330, 133003330, 116882713, 98209094, 133014760, 133014760, 133014760, 133014760, 98209094, 98209094, 98209094, 98209094, 68118931, 113440881, 116523531, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 2927972, 2927972, 2592090, 2927972, 2927972, 3355955, 4036623, 2927721, 2927721, 2927721, 2927721, 4036623, 4036623, 4036623, 4036623, 5904348, 3464051, 3366012, 2386122, 2155169]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[95925816, 95925816, 95925816, 95925816, 95925816, 123279022, 123279022, 138641513, 123279022, 123279022, 108327727, 95481129, 123279022, 123279022, 123279022, 123279022, 95481129, 95481129, 95481129, 95481129, 65387976, 111296642, 115461775, 160569038, 176237895],[4133142, 4133142, 4133142, 4133142, 4133142, 3176869, 3176869, 2804160, 3176869, 3176869, 3641831, 4151940, 3176869, 3176869, 3176869, 3176869, 4151940, 4151940, 4151940, 4151940, 6154274, 3538604, 3395739, 2394942, 2160464]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 126789616, 95481128, 144289004, 144289004, 144289004, 144289004, 95481129, 95481129, 95481128, 95481128, 71281451, 115461775, 115173299, 161712130, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3078578, 4151940, 2680144, 2680144, 2680144, 2680144, 4151940, 4151940, 4151940, 4151940, 5633174, 3395739, 3403816, 2375907, 2170225]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 113745396, 95481128, 129444432, 129444432, 129444432, 129444432, 95481128, 95481129, 95481129, 95481129, 67117425, 112654537, 115173299, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2920749, 3172853, 3172853, 3453463, 4151940, 3006124, 3006124, 3006124, 3006124, 4151940, 4151940, 4151940, 4151940, 5995250, 3491391, 3403816, 2389356, 2170225]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[106912591, 106912591, 106912591, 106912591, 106912591, 123422441, 123422441, 133332273, 123422441, 123422441, 113902049, 95481128, 129622707, 129622707, 129622707, 129622707, 95481128, 95481128, 95481128, 95481128, 67167433, 112693801, 115173299, 160914179, 175429710],[3691034, 3691034, 3691034, 3691034, 3691034, 3172853, 3172853, 2920749, 3172853, 3172853, 3448016, 4151940, 3002209, 3002209, 3002209, 3002209, 4151940, 4151940, 4151940, 4151940, 5990711, 3490026, 3403816, 2389195, 2170225]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 118098747, 95481128, 134398629, 134398629, 134398629, 134398629, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3321908, 4151940, 2897332, 2897332, 2897332, 2897332, 4151940, 4151940, 4151940, 4151940, 5869114, 3453454, 3403816, 2384868, 2170225]⟩,
⟨50132,93047050916,14544273420,0,61995776,0,61995776,[117089639, 117089639, 117089639, 117089639, 117089639, 135498862, 135498862, 161159704, 135498862, 135498862, 119065543, 99905311, 135498862, 135498862, 135498862, 135498862, 99905311, 99905311, 99905311, 99905311, 68815743, 113987989, 117183718, 161233884, 176788154],[3350162, 3350162, 3350162, 3350162, 3350162, 2873171, 2873171, 2385106, 2873171, 2873171, 3294839, 3964920, 2873171, 2873171, 2873171, 2873171, 3964920, 3964920, 3964920, 3964920, 5841101, 3445028, 3347527, 2383871, 2153818]⟩,
⟨51867,94537913316,18696687661,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 110869670, 96944817, 126171801, 126171801, 126171801, 126171801, 96944817, 96944817, 96944817, 96944817, 66199425, 111933760, 115653140, 160726426, 175881827],[3921356, 3921356, 3921356, 3921356, 3921356, 3095876, 3095876, 2855527, 3095876, 3095876, 3553450, 4090067, 3095876, 3095876, 3095876, 3095876, 4090067, 4090067, 4090067, 4090067, 6078574, 3516452, 3390381, 2392322, 2164765]⟩]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 107215675603124525 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 107215675603124525 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 107215675603124525 ≤ 109590539901540835 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1025170159293,31828599925,163131363,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5352979453,8277232316,637148953],
![0,35960608487,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175894052308,459195279245,71123203523,1731497887],
![4903369256141,0,0,0],
![44055923685857,0,0,0],
![0,865840058395,35584322673,0],
![17337171977006,0,24635458909,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1087522281661,91854148126,18103791116,517792976]
  | some i => match i.val with
    | 1 => ![440467522994,124279671851,18133798604,407869623]
    | 3 => ![440467522994,124279671851,18133798604,407869623]
    | 4 => ![440467522994,124279671851,18133798604,407869623]
    | 5 => ![1185375672221,91850829535,18103791116,517792976]
    | 7 => ![1300786498821,93803338950,19166794616,488030720]
    | 9 => ![1205461082421,91865427249,18165793016,516470863]
    | 10 => ![1251636069395,93336506094,20259447694,458183664]
    | 12 => ![1109579269395,91934310926,19083045116,517091637]
    | 13 => ![1376255929601,91934310926,18103791116,517792976]
    | 15 => ![1108680326261,91850829535,18103791116,517792976]
    | 16 => ![1119631460001,91850828543,18103791116,517792976]
    | 17 => ![1197915231841,91850828543,18103791116,517792976]
    | 18 => ![1232252869395,92590262188,19359060716,489205457]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124278891848,18132722892,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353501, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4202361, 4202361, 3056114, 4202361, 4202361, 4816700, 4151940, 4202361, 4202361, 4202361, 4202361, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨66736,124278891848,18132722892,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4202361, 4202361, 3056114, 4202361, 4202361, 4816700, 4151940, 4202361, 4202361, 4202361, 4202361, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨66736,124278891848,18132722892,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353501, 107343770, 115173299, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4202361, 4202361, 3056114, 4202361, 4202361, 4816700, 4151940, 4202361, 4202361, 4202361, 4202361, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3403816, 2411203, 2170225]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[113978375, 113978375, 113978375, 113978375, 113978375, 122726252, 122726252, 133332273, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481129, 95481128, 95481128, 95481128, 68311832, 113592338, 115173299, 161136146, 175429710],[3445363, 3445363, 3445363, 3445363, 3445363, 3192346, 3192346, 2920749, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5886839, 3458785, 3403816, 2385499, 2170225]⟩,
⟨49888,93790223244,14377987288,0,61995776,0,61995776,[125075574, 125075574, 125075574, 125075574, 125075574, 129133696, 129133696, 141091419, 129133696, 129133696, 113472345, 99304881, 129133696, 129133696, 129133696, 129133696, 99304881, 99304881, 99304881, 99304881, 70109173, 115003540, 116426840, 161484756, 176610825],[3126568, 3126568, 3126568, 3126568, 3126568, 3012947, 3012947, 2750362, 3012947, 3012947, 3462957, 3990302, 3012947, 3012947, 3012947, 3012947, 3990302, 3990302, 3990302, 3990302, 5726492, 3409718, 3368719, 2379693, 2155960]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[115257608, 115257608, 115257608, 115257608, 115257608, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95533945, 123841372, 123841372, 123841372, 123841372, 95533945, 95533945, 95533945, 95533945, 68624632, 113837937, 115246414, 161196816, 175498601],[3401455, 3401455, 3401455, 3401455, 3401455, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4149707, 3161124, 3161124, 3161124, 3161124, 4149707, 4149707, 4149707, 4149707, 5858447, 3450245, 3401769, 2384488, 2169393]⟩,
⟨58946,93226487353,20258401338,0,61995776,0,61995776,[120349574, 120349574, 120349574, 120349574, 120349574, 126404937, 126404937, 148872700, 126404937, 126404937, 111074531, 100553584, 126404937, 126404937, 126404937, 126404937, 100553584, 100553584, 100553584, 100553584, 69343733, 114402547, 117683958, 161336292, 176872912],[3258889, 3258889, 3258889, 3258889, 3258889, 3089348, 3089348, 2589717, 3089348, 3089348, 3546327, 3937517, 3089348, 3089348, 3089348, 3089348, 3937517, 3937517, 3937517, 3937517, 5793177, 3430614, 3333522, 2382166, 2152795]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[106690247, 106690247, 106690247, 106690247, 106690247, 118518140, 118518140, 140480109, 118518140, 118518140, 104144245, 95481128, 118518140, 118518140, 118518140, 118518140, 95481128, 95481128, 95481128, 95481128, 67131421, 112665526, 115709699, 160907195, 176517770],[3698765, 3698765, 3698765, 3698765, 3698765, 3310166, 3310166, 2763786, 3310166, 3310166, 3787288, 4151940, 3310166, 3310166, 3310166, 3310166, 4151940, 4151940, 4151940, 4151940, 5993980, 3491009, 3388798, 2389311, 2157084]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422442, 123422442, 117154137, 95481128, 133323645, 133323645, 133323645, 133323645, 95481128, 95481128, 95481128, 95481128, 71284488, 115709699, 115173299, 161712719, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3348356, 4151940, 2920938, 2920938, 2920938, 2920938, 4151940, 4151940, 4151940, 4151940, 5632933, 3388798, 3403816, 2375897, 2170225]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 118468245, 118468245, 133332273, 118468245, 118468245, 104100401, 95481128, 118468245, 118468245, 118468245, 118468245, 95481129, 95481128, 95481128, 95481128, 67117425, 112654537, 115173299, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3311563, 3311563, 2920749, 3311563, 3311563, 3788812, 4151940, 3311563, 3311563, 3311563, 3311563, 4151940, 4151940, 4151940, 4151940, 5995250, 3491391, 3403816, 2389356, 2170225]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[107656818, 107656818, 107656818, 107656818, 107656818, 119076231, 119076231, 133332273, 119076231, 119076231, 104634651, 95481128, 119076231, 119076231, 119076231, 119076231, 95481128, 95481128, 95481128, 95481128, 67287970, 112788443, 115173299, 160937559, 175429710],[3665158, 3665158, 3665158, 3665158, 3665158, 3294540, 3294540, 2920749, 3294540, 3294540, 3770237, 4151940, 3294540, 3294540, 3294540, 3294540, 4151940, 4151940, 4151940, 4151940, 5979771, 3486736, 3403816, 2388806, 2170225]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 108453752, 95481128, 123422442, 123422442, 123422442, 123422442, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3637449, 4151940, 3172853, 3172853, 3172853, 3172853, 4151940, 4151940, 4151940, 4151940, 5869114, 3453454, 3403816, 2384868, 2170225]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 125328803, 125328803, 142494823, 125328803, 125328803, 110128910, 97854089, 125328803, 125328803, 125328803, 125328803, 97854089, 97854089, 97854089, 97854089, 69041869, 114165535, 116633283, 161277743, 176824454],[3311072, 3311072, 3311072, 3311072, 3311072, 3119478, 3119478, 2719544, 3119478, 3119478, 3579206, 4051630, 3119478, 3119478, 3119478, 3119478, 4051630, 4051630, 4051630, 4051630, 5820576, 3438855, 3362939, 2383141, 2153380]⟩,
⟨45067,91822474499,14275540691,0,61995776,0,61995776,[104569414, 104569414, 104569414, 104569414, 104569414, 117293586, 117293586, 133332273, 117293586, 117293586, 103068205, 95481128, 117293586, 117293586, 117293586, 117293586, 95481128, 95481128, 95481128, 95481128, 66787923, 112395826, 115173299, 160840570, 175429710],[3772505, 3772505, 3772505, 3772505, 3772505, 3344451, 3344451, 2920749, 3344451, 3344451, 3831218, 4151940, 3344451, 3344451, 3344451, 3344451, 4151940, 4151940, 4151940, 4151940, 6025158, 3500387, 3403816, 2390421, 2170225]⟩]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 106377401876454565 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 106377401876454565 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 106377401876454565 ≤ 108723665165854405 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691258747500,82321406080,11480898661,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,390099699934,0,451115113],
![4478572147332,0,71735359356,1302870106],
![42317568607083,0,0,0],
![0,893917117122,27976896761,0],
![16790647291951,0,23245567150,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973885197,111476029485,19927630687,462646728]
  | some i => match i.val with
    | 1 => ![440467512573,123355710055,18342320235,406667418]
    | 3 => ![436928027542,123355710055,18342320235,410030684]
    | 4 => ![436928027542,123355710055,18342320235,410030684]
    | 5 => ![1397627369328,100603050657,18312313272,482343377]
    | 7 => ![1410164611528,100603050657,18312313272,477565776]
    | 9 => ![1293567928008,100606970663,18328924572,522461361]
    | 10 => ![1529516376368,100784032687,19080627972,447735564]
    | 12 => ![1382875485197,100997798391,21361240035,487965035]
    | 13 => ![1820454221788,100603053657,18312313272,469246780]
    | 15 => ![1461173343148,100603053657,18312313272,469246780]
    | 16 => ![1614171728968,102107793947,19546467972,436380315]
    | 17 => ![1577562120988,100603050657,18312313272,469246780]
    | 18 => ![1745919885197,103491037445,23692219043,386550639]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 123213799, 119726616, 154358917, 169722927],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 3143695, 4209593, 2738266, 2738266, 2738266, 2738266, 4209593, 4209593, 4209593, 4209593, 6000653, 3178695, 3276330, 2498357, 2242506]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 123213798, 119726616, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 3178695, 3276330, 2472875, 2242506]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170456466, 107168382, 107168382, 107168382, 107168382, 75142637, 123213798, 119726616, 155927022, 169722927],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 2574441, 3682141, 2230200, 2230200, 2230200, 2230291, 3682141, 3682141, 3682141, 3682141, 5329786, 3178695, 3276330, 2472244, 2242506]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 123217694, 119746205, 155574830, 169741384],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 2684253, 3680063, 2337963, 2337963, 2337963, 2337963, 3680063, 3680063, 3680063, 3680063, 5470356, 3178586, 3275782, 2478109, 2242199]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2150170, 2230291, 2150170, 2150170, 3586048, 3586048, 3586048, 3586048, 5201214, 3173650, 3250963, 2466241, 2228840]⟩,
⟨51784,100906723552,13370976122,0,61995776,0,61995776,[110629983, 110629983, 110629983, 110629983, 110629983, 130571224, 130571224, 155920956, 130571224, 130571224, 148458759, 112374728, 168948903, 168948903, 168948903, 168948903, 112374728, 112374728, 112374728, 112374728, 74717649, 123606713, 123322440, 155844592, 170961395],[3561784, 3561784, 3561784, 3561784, 3561784, 2981380, 2981380, 2472345, 2981380, 2981380, 2596610, 3501120, 2255396, 2255396, 2255396, 2255396, 3501120, 3501120, 3501120, 3501120, 5359642, 3167694, 3175653, 2473617, 2224192]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729132, 169806158, 107168382, 193242650, 193242650, 170456466, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 123213799, 119726616, 157166343, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2241120, 3682141, 1955085, 1955085, 2230291, 1955085, 3682141, 3682141, 3682141, 3682141, 4898743, 3178695, 3276330, 2451606, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 123213799, 119726616, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2195997, 2195997, 2195997, 2230291, 3682141, 3682141, 3682141, 3682141, 5274837, 3178695, 3276330, 2469678, 2242506]⟩,
⟨48940,102017615283,12982189035,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 159742611, 111607789, 170456466, 181790142, 170456466, 181790142, 111607789, 111607789, 111607789, 111607789, 78319724, 124711559, 121181987, 156543246, 171094210],[3012947, 3012947, 3012947, 3012947, 3012947, 2948511, 2948511, 2715652, 2948511, 2948511, 2408705, 3527786, 2230291, 2093406, 2230291, 2093406, 3527786, 3527786, 3527786, 3527786, 5110019, 3136760, 3235582, 2461982, 2222588]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2230291, 2117954, 2117954, 2117954, 3682141, 3682141, 3682141, 3682141, 5149457, 3178695, 3276330, 2463824, 2242506]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 172935400, 147545180, 147545180, 166169974, 125781098, 189104604, 170456466, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 126071236, 156941204, 171869006],[2781498, 2781498, 2781498, 2781498, 2781498, 2611824, 2611824, 2200351, 2611824, 2611824, 2301672, 3106815, 2005063, 2230291, 2005063, 2005063, 3106815, 3106815, 3106815, 3106815, 4968093, 3098213, 3098691, 2455355, 2213230]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 170456466, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 125141724, 121599977, 156056331, 171136641],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 2539662, 3483455, 2201495, 2201495, 2230291, 2201495, 3483455, 3483455, 3483455, 3483455, 5283670, 3124716, 3223879, 2470091, 2222076]⟩]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 113792540673720122 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 113792540673720122 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 113792540673720122 ≤ 116239235702977796 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691258747500,5463183131,11480898661,0],
![0,76858222949,0,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,223119963137,71735359356,451115113],
![4478572147332,166979736798,0,1161198572],
![40230093928486,0,0,141671534],
![0,893917117122,22781224873,0],
![16133335159506,0,22265468713,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973896239,111476029485,19927630687,462646728]
  | some i => match i.val with
    | 1 => ![440467528550,123355710055,18342320235,406667418]
    | 3 => ![436928038584,123510453416,18342320235,410030684]
    | 4 => ![436928038584,123510452424,18342320235,410030684]
    | 5 => ![1397627385305,100603053656,18312313297,482343377]
    | 7 => ![1410164627505,100603050656,18312313297,477565776]
    | 9 => ![1293567943985,100606970662,18328924597,522461361]
    | 10 => ![1529516392345,100784032686,19080627997,447735564]
    | 12 => ![1385864296239,100873093006,21325076205,486826017]
    | 13 => ![1820454237765,100603050656,18312313297,469246780]
    | 15 => ![1461173359125,100603053656,18312313297,469246780]
    | 16 => ![1581183933365,102506114612,19873128397,429207051]
    | 17 => ![1577562136965,100603053656,18312313297,469246780]
    | 18 => ![1745919896239,103491037444,23486300029,386550639]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 123213798, 119726616, 148053490, 162860960],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 3143695, 4209593, 2738266, 2738266, 2738266, 2738266, 4209593, 4209593, 4209593, 4209593, 6000653, 3178695, 3276330, 2603359, 2356776]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168383, 107168383, 74947391, 123213799, 119726616, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 3178695, 3276330, 2577877, 2356776]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168382, 170463967, 170463967, 170456466, 170463967, 107168382, 107168382, 107168382, 107168382, 75142637, 123213798, 119726616, 149621595, 162860960],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 2574441, 3682141, 2230200, 2230200, 2230291, 2230200, 3682141, 3682141, 3682141, 3682141, 5329786, 3178695, 3276330, 2577246, 2356776]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 123217694, 119746205, 149269403, 162879417],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 2684253, 3680063, 2337963, 2337963, 2337963, 2337963, 3680063, 3680063, 3680063, 3680063, 5470356, 3178586, 3275782, 2583111, 2356469]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2150170, 2150170, 2150170, 2150170, 3586048, 3586048, 3586048, 3586048, 5201214, 3173650, 3250963, 2571243, 2342560]⟩,
⟨51784,100781901706,13398826535,0,61995776,0,61995776,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 123279813, 149548193, 164106900],[3553470, 3553470, 3553470, 3553470, 3553470, 3000465, 3000465, 2476739, 3000465, 3000465, 2594182, 3497282, 2252632, 2252632, 2252632, 2252632, 3497282, 3497282, 3497282, 3497282, 5355964, 3171170, 3176847, 2578469, 2336028]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 193242650, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 123213798, 119726616, 150860916, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2241120, 3682141, 1955085, 1955085, 1955085, 1955085, 3682141, 3682141, 3682141, 3682141, 4898743, 3178695, 3276330, 2556608, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 123213799, 119726616, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2230291, 2195997, 2195997, 2195997, 3682141, 3682141, 3682141, 3682141, 5274837, 3178695, 3276330, 2574680, 2356776]⟩,
⟨48940,102416217595,12899275363,0,61995776,0,61995776,[126494678, 126494678, 126494678, 126494678, 126494678, 134275186, 134275186, 145056405, 134275186, 134275186, 158133297, 112782828, 179958712, 179958712, 179958712, 179958712, 112782828, 112782828, 112782828, 112782828, 77805992, 125107993, 121567200, 150138176, 164595199],[3086836, 3086836, 3086836, 3086836, 3086836, 2900043, 2900043, 2663292, 2900043, 2900043, 2435504, 3486931, 2115525, 2115525, 2115525, 2115525, 3486931, 3486931, 3486931, 3486931, 5145555, 3125661, 3224797, 2568644, 2327896]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 123213799, 119726616, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2117954, 2117954, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 3178695, 3276330, 2568826, 2356776]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2781498, 2781498, 2781498, 2781498, 2781498, 2611824, 2611824, 2218503, 2611824, 2611824, 2301672, 3106815, 2230291, 2005063, 2005063, 2230291, 3106815, 3106815, 3106815, 3106815, 4968093, 3098213, 3105490, 2560357, 2321038]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 170456466, 170456466, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 125141724, 121599977, 149750904, 164274674],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 2539662, 3483455, 2230291, 2230291, 2201495, 2201495, 3483455, 3483455, 3483455, 3483455, 5283670, 3124716, 3223879, 2575093, 2333234]⟩]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 111796242978143243 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 111796242978143243 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 111796242978143243 ≤ 114242938007400917 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23192592437,490761601,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847314594796,82278931842,4955453778,0],
![0,0,6525444883,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,220945392722,71735359356,451227254],
![4478572147332,169154307213,0,1162060614],
![0,0,0,140697351],
![42317568607083,893917117122,27978357242,0],
![16790647291951,0,23244106669,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688870108,100645774850,18183066371,460523535]
  | some i => match i.val with
    | 1 => ![440467756696,125685023831,17851558635,406668675]
    | 3 => ![440467756696,125685023831,17851558635,406668675]
    | 4 => ![440467756696,125685022839,17851558635,406668675]
    | 5 => ![1397627369328,100603050656,17821551671,482343377]
    | 7 => ![1468162019748,100713259770,18424755971,457985951]
    | 9 => ![1417713110588,100603050656,17838162971,474689324]
    | 10 => ![1529516376368,100741611364,18616484206,447735564]
    | 12 => ![1385115885197,100871678380,19640804658,487111251]
    | 13 => ![1821041191168,100603050656,17821551671,469246780]
    | 15 => ![1461173343148,100603050656,17821551671,469246780]
    | 16 => ![1605003022268,102499608226,19377076571,429323231]
    | 17 => ![1577562120988,100603050656,17821551671,469246780]
    | 18 => ![1745919885197,103491037444,22995554562,403896831]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168383, 107168383, 107168383, 74947391, 123213798, 119726616, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 3178695, 3276330, 2472875, 2242506]⟩,
⟨49888,100621947227,12897907009,0,61995776,0,61995776,[117452916, 117452916, 117452916, 117452916, 117452916, 126642222, 126642222, 138066541, 126642222, 126642222, 152619490, 109338183, 173683894, 173683894, 173683894, 173683894, 109338183, 109338183, 109338183, 109338183, 76045853, 123323487, 120437942, 156102209, 170393154],[3339990, 3339990, 3339990, 3339990, 3339990, 3082705, 3082705, 2816786, 3082705, 3082705, 2527323, 3606698, 2191311, 2191311, 2191311, 2191311, 3606698, 3606698, 3606698, 3606698, 5267308, 3175624, 3256414, 2469327, 2231345]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 150158328, 107168383, 170456466, 170883044, 170883044, 170456466, 107168382, 107168383, 107168383, 107168383, 75260192, 123213798, 119746205, 155949823, 169741384],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2568308, 3682141, 2230291, 2225139, 2225139, 2230291, 3682141, 3682141, 3682141, 3682141, 5321654, 3178695, 3275782, 2471865, 2242199]⟩,
⟨58946,100650343269,18615437850,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109896842, 177090198, 177090198, 177090198, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 123351728, 120632647, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3587274, 2150170, 2150170, 2150170, 2150170, 3587274, 3587274, 3587274, 3587274, 5201214, 3174833, 3250963, 2466241, 2228840]⟩,
⟨51784,100780496642,13399140034,0,61995776,0,61995776,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 146945236, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 123481173, 121872353, 155851359, 170966996],[3555552, 3555552, 3555552, 3555552, 3555552, 3211794, 3211794, 2621815, 3211794, 3211794, 2594790, 3498244, 2253324, 2253324, 2253324, 2253324, 3498244, 3498244, 3498244, 3498244, 5356865, 3171209, 3216253, 2473504, 2224125]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 193275227, 193275227, 193275227, 193275227, 107168383, 107168383, 107168383, 107168383, 81541385, 123213798, 119726616, 157168116, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2240643, 3682141, 1954692, 1954692, 1954692, 1954692, 3682141, 3682141, 3682141, 3682141, 4898200, 3178695, 3276330, 2451577, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168382, 107168383, 107168383, 107168383, 75937018, 123213798, 119726616, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2195997, 2195997, 2195997, 2230291, 3682141, 3682141, 3682141, 3682141, 5274837, 3178695, 3276330, 2469678, 2242506]⟩,
⟨48940,102409761732,12900618253,0,61995776,0,61995776,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 181281110, 181281110, 181281110, 112763797, 112763797, 112763797, 112763797, 78176936, 125101572, 121560961, 156515551, 171451288],[3033484, 3033484, 3033484, 3033484, 3033484, 2900828, 2900828, 2664140, 2900828, 2900828, 2416153, 3487593, 2099554, 2099554, 2099554, 2099554, 3487593, 3487593, 3487593, 3487593, 5119896, 3125840, 3224972, 2462444, 2218276]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 170456466, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2230291, 2117954, 2117954, 3682141, 3682141, 3682141, 3682141, 5149457, 3178695, 3276330, 2463824, 2242506]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 156941204, 171869006],[2781498, 2781498, 2781498, 2781498, 2781498, 2729028, 2729028, 2218503, 2729028, 2729028, 2301672, 3106815, 2230291, 2005063, 2005063, 2005063, 3106815, 3106815, 3106815, 3106815, 4968093, 3098213, 3105490, 2455355, 2213230]⟩,
⟨51867,100554425034,17555960682,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171801, 126171802, 152206122, 108009761, 173213473, 173213473, 173213473, 170456466, 108009761, 108009761, 108009761, 108009761, 75913897, 123256332, 120152930, 156076615, 170124610],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 2534207, 3652887, 2196992, 2196992, 2196992, 2230291, 3652887, 3652887, 3652887, 3652887, 5276436, 3177504, 3264394, 2469753, 2235817]⟩]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 111813484102899556 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 111813484102899556 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 111813484102899556 ≤ 114188348401315866 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23192592437,490761601,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847314594796,82278931842,11480898661,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,220945392722,71735359356,451227254],
![4478572147332,169154307213,0,1162060614],
![40230093928486,0,0,140697351],
![0,705755868745,22782685354,0],
![16133335159506,188161248377,22264008231,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688886085,100645774850,18183066397,460523535]
  | some i => match i.val with
    | 1 => ![440467767738,125685023831,17851558635,406668675]
    | 3 => ![440467767738,125685023831,17851558635,406668675]
    | 4 => ![440467767738,125685023831,17851558635,406668675]
    | 5 => ![1397627385305,100856044661,17821551697,482343377]
    | 7 => ![1468162035725,100713259770,18424755997,457985951]
    | 9 => ![1417713126565,100703687061,17838162997,474689324]
    | 10 => ![1529516392345,100741611364,18616484206,447735564]
    | 12 => ![1385115896239,100950902401,20956692028,487111251]
    | 13 => ![1821040876085,100603050656,17821551697,469246780]
    | 15 => ![1461173359125,100603050656,17821551697,469246780]
    | 16 => ![1605003038245,102499608226,19377076597,429323231]
    | 17 => ![1577562136965,100603053656,17821551697,469246780]
    | 18 => ![1745919896239,103491037444,22995538428,403896831]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168383, 169767924, 169767924, 169767924, 169767924, 107168382, 107168383, 107168383, 107168383, 74947391, 123213798, 119726616, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 3178695, 3276330, 2577877, 2356776]⟩,
⟨49888,100621947227,12897907009,0,61995776,0,61995776,[117452916, 117452916, 117452916, 117452916, 117452916, 126642222, 126642222, 138066541, 126642222, 126642222, 152619490, 109338183, 173683894, 173683894, 170456466, 173683894, 109338183, 109338183, 109338183, 109338183, 76045853, 123323487, 120437942, 149796782, 163531187],[3339990, 3339990, 3339990, 3339990, 3339990, 3082705, 3082705, 2816786, 3082705, 3082705, 2527323, 3606698, 2191311, 2191311, 2230291, 2191311, 3606698, 3606698, 3606698, 3606698, 5267308, 3175624, 3256414, 2574329, 2345615]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 150158328, 107168383, 170456466, 170456466, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 75260192, 123213799, 119746205, 149644396, 162879417],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2568308, 3682141, 2230291, 2230291, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5321654, 3178695, 3275782, 2576867, 2356469]⟩,
⟨58946,100650343269,18615437850,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109896842, 177090198, 177090198, 170456466, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 123351728, 120632647, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3587274, 2150170, 2150170, 2230291, 2150170, 3587274, 3587274, 3587274, 3587274, 5201214, 3174833, 3250963, 2571243, 2342560]⟩,
⟨51784,100780496642,13399140034,0,61995776,0,61995776,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 156550368, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 123481173, 123424126, 149545932, 164105029],[3555552, 3555552, 3555552, 3555552, 3555552, 3211794, 3211794, 2461864, 3211794, 3211794, 2594790, 3498244, 2253324, 2253324, 2253324, 2253324, 3498244, 3498244, 3498244, 3498244, 5356865, 3171209, 3172806, 2578506, 2336059]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 193275227, 193275227, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 81541385, 123213798, 119726616, 150862688, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2240643, 3682141, 1954692, 1954692, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 4898200, 3178695, 3276330, 2556579, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 170456466, 173295900, 173295900, 107168382, 107168383, 107168382, 107168382, 75937018, 123213798, 119726616, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2230291, 2230291, 2195997, 2195997, 3682141, 3682141, 3682141, 3682141, 5274837, 3178695, 3276330, 2574680, 2356776]⟩,
⟨48940,102409761732,12900618253,0,61995776,0,61995776,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 170456466, 170456466, 170456466, 112763797, 112763797, 112763797, 112763797, 78176936, 125101572, 121560961, 150210124, 164589321],[3033484, 3033484, 3033484, 3033484, 3033484, 2900828, 2900828, 2664140, 2900828, 2900828, 2416153, 3487593, 2099554, 2230291, 2230291, 2230291, 3487593, 3487593, 3487593, 3487593, 5119896, 3125840, 3224972, 2567446, 2327994]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 123213799, 119726616, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2117954, 2117954, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 3178695, 3276330, 2568826, 2356776]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2781498, 2781498, 2781498, 2781498, 2781498, 2729028, 2729028, 2218503, 2729028, 2729028, 2301672, 3106815, 2230291, 2005063, 2005063, 2230291, 3106815, 3106815, 3106815, 3106815, 4968093, 3098213, 3105490, 2560357, 2321038]⟩,
⟨51867,100554425034,17555960682,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 152206122, 108009761, 173213473, 173213473, 170456466, 173213473, 108009761, 108009761, 108009761, 108009761, 75913897, 123256332, 120152930, 149771188, 163262643],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 2534207, 3652887, 2196992, 2196992, 2230291, 2196992, 3652887, 3652887, 3652887, 3652887, 5276436, 3177504, 3264394, 2574755, 2350087]⟩]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 109809714641454564 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 109809714641454564 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 109809714641454564 ≤ 112184578939870874 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867633500420,82321406080,3328142391,555099689],
![0,0,8152756270,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,220903741584,71735359356,1612313684],
![4478572147332,169195958351,0,0],
![0,0,0,141671534],
![40230093928486,893917117122,22782713328,0],
![16133335159506,0,22263980258,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314289982565,100603050656,17812151781,514100799]
  | some i => match i.val with
    | 1 => ![440467767738,125726674969,17842158719,406668675]
    | 3 => ![440467767738,125726673977,17842158719,406668675]
    | 4 => ![440467767738,125726674969,17842158719,406668675]
    | 5 => ![1417946523865,100603053656,17812151781,474600411]
    | 7 => ![1486924530165,101220449126,18318507081,456599039]
    | 9 => ![1438031934065,100606970662,17828763081,468782077]
    | 10 => ![1529516392345,100784032686,18607084291,447735565]
    | 12 => ![1385864296239,100873093006,20940409745,486826017]
    | 13 => ![1821052132125,100603053656,17812151781,469246781]
    | 15 => ![1461173359125,100603050656,17812151781,469246781]
    | 16 => ![1614461091385,102390849004,19278435381,431282899]
    | 17 => ![1577562136965,100603050656,17812151781,469246781]
    | 18 => ![1745919896239,103491037444,22986138513,407563087]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 75263826, 123213799, 119726616, 149645101, 162860960],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 2568119, 3682141, 2224982, 2224982, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5321403, 3178695, 3276330, 2576855, 2356776]⟩,
⟨49888,101129530927,12787939946,0,61995776,0,61995776,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 153534821, 108989807, 170456466, 174725559, 170456466, 174725559, 108989807, 108989807, 108989807, 108989807, 76338049, 123828308, 120323733, 149853456, 163423577],[3297965, 3297965, 3297965, 3297965, 3297965, 3085124, 3085124, 2832310, 3085124, 3085124, 2512081, 3618811, 2230291, 2178730, 2230291, 2178730, 3618811, 3618811, 3618811, 3618811, 5247096, 3161490, 3259612, 2573385, 2347407]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 170456466, 172011120, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 123217694, 119746205, 149705771, 162879417],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 2551801, 3680063, 2230291, 2211514, 2211514, 2230291, 3680063, 3680063, 3680063, 3680063, 5299766, 3178586, 3275782, 2575844, 2356469]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920450, 155612677, 109932106, 177090198, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2150170, 2150170, 2150170, 2150170, 3586048, 3586048, 3586048, 3586048, 5201214, 3173650, 3250963, 2571243, 2342560]⟩,
⟨51784,100781901706,13398826535,0,61995776,0,61995776,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 123416010, 149548193, 164106900],[3553470, 3553470, 3553470, 3553470, 3553470, 3242215, 3242215, 2462700, 3242215, 3242215, 2594182, 3497282, 2252632, 2252632, 2252632, 2252632, 3497282, 3497282, 3497282, 3497282, 5355964, 3171170, 3173033, 2578469, 2336028]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168383, 193275851, 193275851, 193275851, 193275851, 107168383, 107168382, 107168382, 107168382, 81541560, 123213799, 119726616, 150862722, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 1954684, 1954684, 1954684, 1954684, 3682141, 3682141, 3682141, 3682141, 4898190, 3178695, 3276330, 2556578, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 123213798, 119726616, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2230291, 2195997, 2195997, 2230291, 3682141, 3682141, 3682141, 3682141, 5274837, 3178695, 3276330, 2574680, 2356776]⟩,
⟨48940,102300866507,12923269660,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 181806204, 181806204, 181806204, 170456466, 112442785, 112442785, 112442785, 112442785, 78324229, 124993269, 121455724, 150238693, 164490164],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2408470, 3498754, 2093212, 2093212, 2093212, 2230291, 3498754, 3498754, 3498754, 3498754, 5109707, 3128873, 3227918, 2566970, 2329645]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 170456466, 170456466, 107168383, 107168383, 107168382, 107168382, 77749586, 123213798, 119726616, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2117954, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 3178695, 3276330, 2568826, 2356776]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 171432456, 140934856, 140934856, 166169974, 125781098, 189104604, 170456466, 170456466, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2781498, 2781498, 2781498, 2781498, 2781498, 2753800, 2753800, 2218503, 2753800, 2753800, 2301672, 3106815, 2005063, 2230291, 2230291, 2230291, 3106815, 3106815, 3106815, 3106815, 4968093, 3098213, 3105490, 2560357, 2321038]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 123213798, 119726616, 149331996, 162860960],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 2662054, 3682141, 2318805, 2318805, 2318805, 2318805, 3682141, 3682141, 3682141, 3682141, 5444667, 3178695, 3276330, 2582069, 2356776]⟩]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 109356595198219129 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 109356595198219129 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 109356595198219129 ≤ 111702858487618969 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867633500421,3170148777,2550250001,0],
![0,79151257303,8930648660,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022616,220903741584,0,449983309],
![4478572147332,169195958351,71735359356,1304001910],
![0,0,0,0],
![42317568607083,893917117122,51222463910,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314289966588,100603050656,17812151757,514100799]
  | some i => match i.val with
    | 1 => ![440467756696,125726674969,17842158719,406668675]
    | 3 => ![440467756696,125726673977,17842158719,406668675]
    | 4 => ![440467756696,125726674969,17842158719,406668675]
    | 5 => ![1417946507888,100603050656,17812151757,474600411]
    | 7 => ![1486924514188,101220449126,18318507057,456599039]
    | 9 => ![1438031918088,100606970662,17828763057,468782076]
    | 10 => ![1529516376368,100784032686,18607084291,447735564]
    | 12 => ![1385864285197,100873093006,19289867655,486826017]
    | 13 => ![1821052116148,100603050656,17812151757,469246780]
    | 15 => ![1461173343148,100603050656,17812151757,469246780]
    | 16 => ![1614461075408,102390849004,19278435357,431282899]
    | 17 => ![1577562120988,100603050656,17812151757,469246780]
    | 18 => ![1745919885197,103491037444,22986154647,407563087]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213799, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 123213799, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170896000, 170896000, 107168382, 107168383, 107168383, 107168383, 75263826, 123213798, 119726616, 155950528, 169722927],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 2568119, 3682141, 2224982, 2224982, 2224982, 2224982, 3682141, 3682141, 3682141, 3682141, 5321403, 3178695, 3276330, 2471853, 2242506]⟩,
⟨49888,101129530927,12787939946,0,61995776,0,61995776,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 153534821, 108989807, 170456466, 174725559, 174725559, 174725559, 108989807, 108989807, 108989807, 108989807, 76338049, 123828308, 120323733, 156158883, 170285544],[3297965, 3297965, 3297965, 3297965, 3297965, 3085124, 3085124, 2832310, 3085124, 3085124, 2512081, 3618811, 2230291, 2178730, 2178730, 2178730, 3618811, 3618811, 3618811, 3618811, 5247096, 3161490, 3259612, 2468383, 2233137]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 170456466, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 123217694, 119746205, 156011198, 169741384],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 2551801, 3680063, 2211514, 2230291, 2211514, 2230291, 3680063, 3680063, 3680063, 3680063, 5299766, 3178586, 3275782, 2470842, 2242199]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 170456466, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2230291, 2150170, 2150170, 2150170, 3586048, 3586048, 3586048, 3586048, 5201214, 3173650, 3250963, 2466241, 2228840]⟩,
⟨51784,100781901706,13398826535,0,61995776,0,61995776,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 144452262, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 121469597, 155853620, 170968867],[3553470, 3553470, 3553470, 3553470, 3553470, 3242215, 3242215, 2676559, 3242215, 3242215, 2594182, 3497282, 2252632, 2252632, 2252632, 2252632, 3497282, 3497282, 3497282, 3497282, 5355964, 3171170, 3227530, 2473467, 2224102]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 193275851, 193275851, 193275851, 193275851, 107168382, 107168382, 107168382, 107168382, 81541560, 123213798, 119726616, 157168149, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 1954684, 1954684, 1954684, 1954684, 3682141, 3682141, 3682141, 3682141, 4898190, 3178695, 3276330, 2451576, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 173295900, 170456466, 170456466, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 123213798, 119726616, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2195997, 2230291, 2230291, 2195997, 3682141, 3682141, 3682141, 3682141, 5274837, 3178695, 3276330, 2469678, 2242506]⟩,
⟨48940,102300866507,12923269660,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 181806204, 181806204, 181806204, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 124993269, 121455724, 156544120, 171352131],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2408470, 3498754, 2093212, 2093212, 2093212, 2093212, 3498754, 3498754, 3498754, 3498754, 5109707, 3128873, 3227918, 2461968, 2219473]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 179757626, 179757626, 170456466, 170456466, 107168382, 107168383, 107168383, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2117954, 2117954, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 3178695, 3276330, 2463824, 2242506]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 170456466, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 156941204, 171869006],[2781498, 2781498, 2781498, 2781498, 2781498, 2753800, 2753800, 2230291, 2753800, 2753800, 2301672, 3106815, 2005063, 2005063, 2005063, 2005063, 3106815, 3106815, 3106815, 3106815, 4968093, 3098213, 3105490, 2455355, 2213230]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 123213798, 119726616, 155637423, 169722927],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 2662054, 3682141, 2318805, 2318805, 2318805, 2318805, 3682141, 3682141, 3682141, 3682141, 5444667, 3178695, 3276330, 2477067, 2242506]⟩]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 111362824007504556 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 111362824007504556 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 111362824007504556 ≤ 113709087296904396 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23192592437,490761601,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847314594796,82278931842,11480898661,0],
![0,0,0,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,426347743531,75019464092,451247650],
![6100235842148,0,0,1210825027],
![0,0,0,0],
![42432093660913,640508710391,29015582564,0],
![17337171977006,217160363134,24058881837,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688673382,100655574194,18183065845,460503139]
  | some i => match i.val with
    | 1 => ![440467522995,125530280470,17851558635,406668675]
    | 3 => ![440467522995,125530280470,17851558635,406668675]
    | 4 => ![440467522995,125530280470,17851558635,406668675]
    | 5 => ![1397627503662,100830345379,17821551145,482343377]
    | 7 => ![1470924518722,101071294560,18353385445,457138227]
    | 9 => ![1417712913862,100677984779,17838162445,474689324]
    | 10 => ![1529516179642,100751390362,18616484206,447698618]
    | 12 => ![1385115753082,100925203119,20956721844,487111251]
    | 13 => ![1821040994442,100612887082,17821551145,469209834]
    | 15 => ![1461173477482,100612887082,17821551145,469209834]
    | 16 => ![1605003156602,101953618472,19377076945,429323231]
    | 17 => ![1577561924262,100612887082,17821551145,469209834]
    | 18 => ![1745920051496,103500418852,22995568244,403896831]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,125529500467,17850482923,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168383, 169767924, 169767924, 169767924, 169767924, 107168383, 107168382, 107168383, 107168383, 74947391, 127199362, 123599381, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 3067106, 3167899, 2385543, 2170225]⟩,
⟨49888,100970662457,12822358504,0,61995776,0,61995776,[117673911, 117673911, 117673911, 117673911, 117673911, 126795589, 126795589, 137545591, 126795589, 126795589, 152754256, 109081456, 170456466, 170456466, 173837261, 173837261, 109081456, 109081456, 109081456, 109081456, 76088874, 127844793, 124226544, 161354886, 176020637],[3333803, 3333803, 3333803, 3333803, 3333803, 3078411, 3078411, 2828226, 3078411, 3078411, 2525079, 3615625, 2230291, 2230291, 2189458, 2189458, 3615625, 3615625, 3615625, 3615625, 5264332, 3049035, 3150340, 2381856, 2163088]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841373, 123841372, 150158328, 107168382, 170883044, 170883044, 170883044, 170883044, 107168383, 107168383, 107168383, 107168383, 75260192, 127199363, 123618970, 161194155, 175448167],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2568308, 3682141, 2225139, 2225139, 2225139, 2225139, 3682141, 3682141, 3682141, 3682141, 5321654, 3067106, 3167351, 2384533, 2170002]⟩,
⟨58946,100650343269,18615437850,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 155612677, 109896842, 170456466, 177090198, 177090198, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 127394374, 124505412, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3587274, 2230291, 2150170, 2150170, 2150170, 3587274, 3587274, 3587274, 3587274, 5201214, 3061646, 3142532, 2378909, 2159915]⟩,
⟨51784,100780496642,13399140034,0,61995776,0,61995776,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 156550368, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 127577390, 127296891, 161095692, 176673779],[3555552, 3555552, 3555552, 3555552, 3555552, 3211794, 3211794, 2461864, 3211794, 3211794, 2594790, 3498244, 2253324, 2253324, 2253324, 2253324, 3498244, 3498244, 3498244, 3498244, 5356865, 3056521, 3064375, 2386172, 2155200]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 170456466, 193275227, 193275227, 170456466, 107168382, 107168382, 107168382, 107168382, 81541385, 127199363, 123599381, 162412448, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2240643, 3682141, 2230291, 1954692, 1954692, 2230291, 3682141, 3682141, 3682141, 3682141, 4898200, 3067106, 3167899, 2364245, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 173295900, 173295900, 173295900, 173295900, 107168383, 107168382, 107168383, 107168383, 75937018, 127199363, 123599381, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2195997, 2195997, 2195997, 2195997, 3682141, 3682141, 3682141, 3682141, 5274837, 3067106, 3167899, 2382346, 2170225]⟩,
⟨48940,101854166901,13016188099,0,61995776,0,61995776,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 181281110, 170456466, 170456466, 112763797, 112763797, 112763797, 112763797, 78176936, 129087136, 125433726, 161759884, 177158072],[3033484, 3033484, 3033484, 3033484, 3033484, 2900828, 2900828, 2664140, 2900828, 2900828, 2416153, 3487593, 2099554, 2099554, 2230291, 2230291, 3487593, 3487593, 3487593, 3487593, 5119896, 3014251, 3116541, 2375112, 2149350]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 127199363, 123599381, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2117954, 2117954, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 3067106, 3167899, 2376492, 2170225]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 129701191, 162185537, 177575790],[2781498, 2781498, 2781498, 2781498, 2781498, 2729028, 2729028, 2218503, 2729028, 2729028, 2301672, 3106815, 2230291, 2005063, 2005063, 2230291, 3106815, 3106815, 3106815, 3106815, 4968093, 2985341, 3000486, 2368023, 2144305]⟩,
⟨51867,100554425034,17555960682,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 152206122, 108009761, 170456466, 170456466, 173213473, 170456466, 108009761, 108009761, 108009761, 108009761, 75913897, 127259499, 124025695, 161320947, 175831393],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 2534207, 3652887, 2230291, 2230291, 2196992, 2230291, 3652887, 3652887, 3652887, 3652887, 5276436, 3065422, 3155963, 2382421, 2165374]⟩]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 113824994349929364 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 113824994349929364 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 113824994349929364 ≤ 116199858648345674 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867633500421,82321406080,11480898661,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,220903741584,75019464092,1518681589],
![6100235842148,205444001948,0,0],
![42432093660913,0,0,143391088],
![0,857669073525,53074464400,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314290100921,100612884081,17812151231,514100799]
  | some i => match i.val with
    | 1 => ![440467522994,125726674969,17842158719,406668675]
    | 3 => ![440467522994,125726674969,17842158719,406668675]
    | 4 => ![440467522994,125726673977,17842158719,406668675]
    | 5 => ![1417946311161,100612884081,17812151231,474600411]
    | 7 => ![1485681849281,101077004609,18350608631,456884827]
    | 9 => ![1438032052421,100616731871,17828762531,468745130]
    | 10 => ![1529516179641,100793747075,18607084291,447698618]
    | 12 => ![1385864451495,100882735601,20940439561,486826017]
    | 13 => ![1821052250481,100612887081,17812151231,469209834]
    | 15 => ![1461173477481,100612884081,17812151231,469209834]
    | 16 => ![1614460878681,101876672495,19278434831,431282899]
    | 17 => ![1577561924261,100612884081,17812151231,469209834]
    | 18 => ![1745920051495,103500418851,23359684345,407563087]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170456466, 170896000, 107168383, 107168383, 107168383, 107168383, 75263826, 127199362, 123599381, 161194860, 175429710],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 2568119, 3682141, 2224982, 2224982, 2230291, 2224982, 3682141, 3682141, 3682141, 3682141, 5321403, 3067106, 3167899, 2384521, 2170225]⟩,
⟨49888,100976378087,12821120223,0,61995776,0,61995776,[118854514, 118854514, 118854514, 118854514, 118854514, 126486829, 126486829, 137593930, 126486829, 126486829, 153474206, 109105278, 174656577, 174656577, 170456466, 174656577, 109105278, 109105278, 109105278, 109105278, 76318699, 127852830, 124234353, 161399462, 176027996],[3300748, 3300748, 3300748, 3300748, 3300748, 3087055, 3087055, 2827165, 3087055, 3087055, 2513090, 3614796, 2179563, 2179563, 2230291, 2179563, 3614796, 3614796, 3614796, 3614796, 5248435, 3048810, 3150121, 2381114, 2162999]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 172011120, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 127204870, 123618970, 161255531, 175448167],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 2551801, 3680063, 2211514, 2211514, 2211514, 2230291, 3680063, 3680063, 3680063, 3680063, 5299766, 3066951, 3167351, 2383511, 2170002]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 155612677, 109932106, 170456466, 177090198, 170456466, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2230291, 2150170, 2230291, 2230291, 3586048, 3586048, 3586048, 3586048, 5201214, 3059973, 3142532, 2378909, 2159915]⟩,
⟨51784,100781901706,13398826535,0,61995776,0,61995776,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 127579366, 127288775, 161097953, 176675651],[3553470, 3553470, 3553470, 3553470, 3553470, 3242215, 3242215, 2462700, 3242215, 3242215, 2594182, 3497282, 2252632, 2252632, 2252632, 2252632, 3497282, 3497282, 3497282, 3497282, 5355964, 3056466, 3064602, 2386135, 2155177]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729133, 133663588, 123729133, 123729133, 169835332, 107168382, 193275851, 193275851, 193275851, 170456466, 107168382, 107168382, 107168382, 107168383, 81541560, 127199363, 123599381, 162412482, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2240634, 3682141, 1954684, 1954684, 1954684, 2230291, 3682141, 3682141, 3682141, 3682141, 4898190, 3067106, 3167899, 2364244, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729132, 133663588, 123729133, 123729133, 152278552, 107168382, 170456466, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2230291, 2195997, 2195997, 2195997, 3682141, 3682141, 3682141, 3682141, 5274837, 3067106, 3167899, 2382346, 2170225]⟩,
⟨48940,101777146459,13032209199,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 170456466, 170456466, 170456466, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 128978833, 125328489, 161788452, 177058914],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2408470, 3498754, 2230291, 2230291, 2230291, 2093212, 3498754, 3498754, 3498754, 3498754, 5109707, 3017283, 3119487, 2374636, 2150548]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2117954, 2117954, 2117954, 3682141, 3682141, 3682141, 3682141, 5149457, 3067106, 3167899, 2376492, 2170225]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 174158851, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 130141658, 162185537, 177575790],[2781498, 2781498, 2781498, 2781498, 2781498, 2753800, 2753800, 2185574, 2753800, 2753800, 2301672, 3106815, 2005063, 2005063, 2005063, 2230291, 3106815, 3106815, 3106815, 3106815, 4968093, 2985341, 2990813, 2368023, 2144305]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 127199362, 123599381, 160881756, 175429710],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 2662054, 3682141, 2318805, 2318805, 2318805, 2318805, 3682141, 3682141, 3682141, 3682141, 5444667, 3067106, 3167899, 2389735, 2170225]⟩]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 113393507989254805 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 113393507989254805 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 113393507989254805 ≤ 115739771278654645 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![128923288836,2387402531,0,606601147],
![0,61873387266,9979561885,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,400368021502,66850788420,1893094135],
![4092688924308,0,0,0],
![42869872125291,0,0,0],
![0,698501791283,34362804473,0],
![16790647291951,203207620556,23245567150,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973885198,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467512574,123355710055,18342320235,406667418]
    | 3 => ![436928027543,123355710055,18342320235,410030684]
    | 4 => ![436928027543,123355710055,18342320235,410030684]
    | 5 => ![1397627369329,100609263116,18312313272,482343377]
    | 7 => ![1410164611529,100609263116,18312313272,477565776]
    | 9 => ![1293567928009,100846537759,18328924572,522461361]
    | 10 => ![1529516376369,100790316412,19080627972,447812406]
    | 12 => ![1359988285198,101959030260,21638029395,496686592]
    | 13 => ![1820454221789,100609263116,18312313272,474526102]
    | 15 => ![1461173343149,100609263116,18312313272,474526102]
    | 16 => ![1614171728969,102114006406,19546467972,436380315]
    | 17 => ![1577562120989,100609263116,18312313272,474526102]
    | 18 => ![1731391885198,104064851050,23852058179,384562367]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 115463910, 112196064, 154358917, 169722927],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 4086458, 4480971, 3569008, 3569008, 3569008, 3569008, 4480971, 4480971, 4480971, 4480971, 6248907, 3395679, 3507332, 2498357, 2242506]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 3219825, 3886185, 2806217, 2806217, 2806217, 2806217, 3886185, 3886185, 3886185, 3886185, 5547664, 3395679, 3507332, 2472875, 2242506]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 115463910, 112196064, 155927022, 169722927],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 3202701, 3886185, 2790932, 2790932, 2790932, 2790932, 3886185, 3886185, 3886185, 3886185, 5532122, 3395679, 3507332, 2472244, 2242506]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 115467806, 112215653, 155574830, 169741384],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3361961, 3883659, 2933082, 2933082, 2933082, 2933082, 3883659, 3883659, 3883659, 3883659, 5676666, 3395570, 3506651, 2478109, 2242199]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3781267, 2645423, 2645423, 2645423, 2645423, 3781267, 3781267, 3781267, 3781267, 5384162, 3390635, 3475830, 2466241, 2228840]⟩,
⟨51784,101862512558,13157719234,0,61995776,0,61995776,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116118291, 155775459, 170904177],[3625445, 3625445, 3625445, 3625445, 3625445, 3009283, 3009283, 2438701, 3009283, 3009283, 3271237, 3591134, 2852105, 2852105, 2852105, 2852105, 3591134, 3591134, 3591134, 3591134, 5594325, 3358063, 3377358, 2474768, 2224883]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 133663588, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 115463910, 112196064, 157166343, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2913473, 3886185, 2370737, 2370737, 2370737, 2370737, 3886185, 3886185, 3886185, 3886185, 5067077, 3395679, 3507332, 2451606, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3395679, 3507332, 2469678, 2242506]⟩,
⟨48940,102017615283,12982189035,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 132308937, 106207297, 150570097, 150570097, 150570097, 150570097, 106207297, 106207297, 106207297, 106207297, 75727992, 116961671, 113651436, 156543246, 171094210],[3012947, 3012947, 3012947, 3012947, 3012947, 2948511, 2948511, 2715652, 2948511, 2948511, 2943221, 3715557, 2561451, 2561451, 2561451, 2561451, 3715557, 3715557, 3715557, 3715557, 5289295, 3353744, 3456730, 2461982, 2222588]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463910, 112196064, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3395679, 3507332, 2463824, 2242506]⟩,
⟨50132,103970004169,12161885450,0,61995776,0,61995776,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 174102110, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 118903435, 118729174, 156897321, 171832686],[2807020, 2807020, 2807020, 2807020, 2807020, 2572271, 2572271, 2186260, 2572271, 2572271, 2817643, 3330637, 2453078, 2453078, 2453078, 2453078, 3330637, 3330637, 3330637, 3330637, 5163020, 3299378, 3304257, 2456086, 2213669]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 117391836, 114069425, 156056331, 171136641],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 3144227, 3671226, 2738741, 2738741, 2738741, 2738741, 3671226, 3671226, 3671226, 3671226, 5479052, 3341701, 3442197, 2470091, 2222076]⟩]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 111938924770814640 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 111938924770814640 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 111938924770814640 ≤ 114385619800072314 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![128923288836,2387402531,1193118588,1454759],
![0,61873387266,8786443297,605146389],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,253708791227,0,453907926],
![4092688924309,146659230275,66850788420,1285627286],
![0,0,0,153558924],
![40782397446694,714333445640,29167132585,0],
![16133335159506,187375966198,22265468713,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973896239,111476029485,19927630687,462668652]
  | some i => match i.val with
    | 1 => ![440467528550,124085560677,18342320235,406667418]
    | 3 => ![436928038584,124394251393,18342320235,410030684]
    | 4 => ![436928038584,124394251393,18342320235,410030684]
    | 5 => ![1397627385305,100609263116,18312313297,482343377]
    | 7 => ![1410164627505,100609263116,18312313297,477565776]
    | 9 => ![1293567943985,100860564522,18328924597,522461361]
    | 10 => ![1529516392345,100790316412,19080627997,447812404]
    | 12 => ![1359988296239,101959030260,21638013261,496686592]
    | 13 => ![1820454237765,100609263116,18312313297,474526100]
    | 15 => ![1461173359125,100609263116,18312313297,474526100]
    | 16 => ![1581183933365,102512327072,19873128397,429207051]
    | 17 => ![1577562136965,100609263116,18312313297,474526100]
    | 18 => ![1731391896239,104064851050,22765275773,384562959]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 115463910, 112196064, 148053490, 162860960],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 4086458, 4480971, 3569008, 3569008, 3569008, 3569008, 4480971, 4480971, 4480971, 4480971, 6248907, 3395679, 3507332, 2603359, 2356776]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 3219825, 3886185, 2806217, 2806217, 2806217, 2806217, 3886185, 3886185, 3886185, 3886185, 5547664, 3395679, 3507332, 2577877, 2356776]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 115463910, 112196064, 149621595, 162860960],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 3202701, 3886185, 2790932, 2790932, 2790932, 2790932, 3886185, 3886185, 3886185, 3886185, 5532122, 3395679, 3507332, 2577246, 2356776]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 115467806, 112215653, 149269403, 162879417],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3361961, 3883659, 2933082, 2933082, 2933082, 2933082, 3883659, 3883659, 3883659, 3883659, 5676666, 3395570, 3506651, 2583111, 2356469]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3781267, 2645423, 2645423, 2645423, 2645423, 3781267, 3781267, 3781267, 3781267, 5384162, 3390635, 3475830, 2571243, 2342560]⟩,
⟨51784,101862512558,13157719234,0,61995776,0,61995776,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116118291, 149470032, 164042210],[3625445, 3625445, 3625445, 3625445, 3625445, 3009283, 3009283, 2438701, 3009283, 3009283, 3271237, 3591134, 2852105, 2852105, 2852105, 2852105, 3591134, 3591134, 3591134, 3591134, 5594325, 3358063, 3377358, 2579770, 2337105]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729133, 123729133, 133663588, 123729133, 123729133, 142372483, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 115463910, 112196064, 150860916, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2722230, 3886185, 2370737, 2370737, 2370737, 2370737, 3886185, 3886185, 3886185, 3886185, 5067077, 3395679, 3507332, 2556608, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3395679, 3507332, 2574680, 2356776]⟩,
⟨48940,102416217595,12899275363,0,61995776,0,61995776,[126494678, 126494678, 126494678, 126494678, 126494678, 134275186, 134275186, 145056405, 134275186, 134275186, 130699623, 107382336, 148738667, 148738667, 148738667, 148738667, 107382336, 107382336, 107382336, 107382336, 75214260, 117358105, 114036649, 150138176, 164595199],[3086836, 3086836, 3086836, 3086836, 3086836, 2900043, 2900043, 2663292, 2900043, 2900043, 2978560, 3674702, 2591949, 2591949, 2591949, 2591949, 3674702, 3674702, 3674702, 3674702, 5324832, 3342645, 3443336, 2568644, 2327896]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463910, 112196064, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3395679, 3507332, 2568826, 2356776]⟩,
⟨50132,103970004169,12161885450,0,61995776,0,61995776,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 166169509, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 118903435, 117447610, 150591894, 164970719],[2807020, 2807020, 2807020, 2807020, 2807020, 2572271, 2572271, 2301680, 2572271, 2572271, 2817643, 3330637, 2453078, 2453078, 2453078, 2453078, 3330637, 3330637, 3330637, 3330637, 5163020, 3299378, 3340139, 2561088, 2321643]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 117391836, 114069425, 149750904, 164274674],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 3144227, 3671226, 2738741, 2738741, 2738741, 2738741, 3671226, 3671226, 3671226, 3671226, 5479052, 3341701, 3442197, 2575093, 2333234]⟩]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 110015465984141124 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 110015465984141124 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 110015465984141124 ≤ 112462161013398798 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41302885496,0,685651127],
![0,0,8231842049,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2018957331180,301395302086,0,1991779464],
![3490506966797,115766822606,58623408160,0],
![41645122547958,0,0,196435720],
![0,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973896239,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467528550,123355710055,18342320235,406667418]
    | 3 => ![436928038584,123528151863,18342320235,410030684]
    | 4 => ![436928038584,123528151863,18342320235,410030684]
    | 5 => ![1397627385305,100621427707,18312313298,482343377]
    | 7 => ![1410164627505,100621427707,18312313298,477565776]
    | 9 => ![1293567943985,100621186075,18328924598,522461361]
    | 10 => ![1529516392345,100798881281,19080627998,460898037]
    | 12 => ![1356982696239,102094326855,21674364253,497831912]
    | 13 => ![1820454237765,100621427707,18312313298,469475057]
    | 15 => ![1461173359125,100621427707,18312313298,469475057]
    | 16 => ![1658027263145,101693449580,19112188298,445916843]
    | 17 => ![1577562136965,100621427707,18312313298,469475057]
    | 18 => ![1731391896239,103995258825,23852061105,384562367]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 103358206, 100432974, 148053490, 162860960],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 4384919, 4151940, 3822918, 3822918, 3822918, 3822918, 4151940, 4151940, 4151940, 4151940, 6682516, 3818959, 3942615, 2603359, 2356776]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729133, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 3395923, 4151940, 2963395, 2963395, 2963395, 2963395, 4151940, 4151940, 4151940, 4151940, 5888084, 3818959, 3942615, 2577877, 2356776]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481128, 95481128, 95481128, 95481128, 68493359, 103358207, 100432974, 149621595, 162860960],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 3378798, 4151940, 2948110, 2948110, 2948110, 2948110, 4151940, 4151940, 4151940, 4151940, 5870362, 3818959, 3942615, 2577246, 2356776]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 103378366, 100452563, 149269403, 162879417],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3570522, 4151342, 3111521, 3111521, 3111521, 3111521, 4151342, 4151342, 4151342, 4151342, 6035176, 3818107, 3941787, 2583111, 2356469]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 104290628, 101339006, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3215775, 4124273, 2802601, 2802601, 2802601, 2802601, 4124273, 4124273, 4124273, 4124273, 5707156, 3782198, 3904315, 2571243, 2342560]⟩,
⟨51784,101988034859,13129712534,0,61995776,0,61995776,[108558562, 108558562, 108558562, 108558562, 108558562, 129133696, 129133696, 158206649, 129133696, 129133696, 113472345, 100815020, 129133696, 129133696, 129133696, 129133696, 100815020, 100815020, 100815020, 100815020, 67665132, 106771602, 104398068, 149460953, 164034696],[3633805, 3633805, 3633805, 3633805, 3633805, 3012947, 3012947, 2434282, 3012947, 3012947, 3462957, 3926465, 3012947, 3012947, 3012947, 3012947, 3926465, 3926465, 3926465, 3926465, 5945537, 3695937, 3778462, 2579921, 2337230]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 133663588, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 103358207, 100432974, 150860916, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2913473, 4151940, 2489930, 2489930, 2489930, 2489930, 4151940, 4151940, 4151940, 4151940, 5347748, 3818959, 3942615, 2556608, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729133, 133663588, 123729133, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3309125, 4151940, 2885922, 2885922, 2885922, 2885922, 4151940, 4151940, 4151940, 4151940, 5798260, 3818959, 3942615, 2574680, 2356776]⟩,
⟨48940,101678639312,13052699771,0,61995776,0,61995776,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 104328929, 101376224, 150370289, 163749710],[2935904, 2935904, 2935904, 2935904, 2935904, 3012947, 3012947, 2785262, 3012947, 3012947, 3040241, 4030312, 2645926, 2645926, 2645926, 2645926, 4030312, 4030312, 4030312, 4030312, 5547842, 3780866, 3902742, 2564778, 2341976]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3150149, 4151940, 2744026, 2744026, 2744026, 2744026, 4151940, 4151940, 4151940, 4151940, 5647594, 3818959, 3942615, 2568826, 2356776]⟩,
⟨50132,103970004169,12161885450,0,61995776,0,61995776,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 174102110, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 110081601, 106966084, 150591894, 164970719],[2807020, 2807020, 2807020, 2807020, 2807020, 2572271, 2572271, 2186260, 2572271, 2572271, 2955758, 3698228, 2572271, 2572271, 2572271, 2572271, 3698228, 3698228, 3698228, 3698228, 5456892, 3580850, 3689175, 2561088, 2321643]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 105286132, 102306335, 149750904, 164274674],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 3910379, 2895919, 2895919, 2895919, 2895919, 3910379, 3910379, 3910379, 3910379, 5809850, 3747585, 3863424, 2575093, 2333234]⟩]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 107799837202266167 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 107799837202266167 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 107799837202266167 ≤ 110246532231523841 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3578883492,331449617,685651127],
![0,37724002004,7900392432,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2018957331180,301395302086,61594721566,2062662283],
![3490506966797,115760256909,0,0],
![0,0,0,0],
![43732597226555,704672158090,41366591163,0],
![16790647291951,203207620556,23245567150,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973885197,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467512573,123355710055,18342320235,406667418]
    | 3 => ![436928027542,123528151863,18342320235,410030684]
    | 4 => ![436928027542,123528151863,18342320235,410030684]
    | 5 => ![1397627369328,100620780778,18312313272,482343377]
    | 7 => ![1410164611528,100620780778,18312313272,477565776]
    | 9 => ![1293567928008,100846537760,18328924572,522461361]
    | 10 => ![1529516376368,100801548872,19080627972,460898037]
    | 12 => ![1336291085197,102956779882,21924618981,505716947]
    | 13 => ![1820454221788,100620780778,18312313272,469424742]
    | 15 => ![1461173343148,100620780778,18312313272,469424742]
    | 16 => ![1658027247168,102708266650,19112188272,445916843]
    | 17 => ![1577562120988,100620780778,18312313272,469424742]
    | 18 => ![1680248325428,106068483756,24414746091,396871406]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 103407876, 103936882, 154358917, 169722927],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 4384919, 4151940, 3822918, 3822918, 3822918, 3822918, 4151940, 4151940, 4151940, 4151940, 6682516, 3816860, 3794498, 2498357, 2242506]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481128, 95481128, 95481128, 68298113, 103936882, 103936882, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 3395923, 4151940, 2963395, 2963395, 2963395, 2963395, 4151940, 4151940, 4151940, 4151940, 5888084, 3794498, 3794498, 2472875, 2242506]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481128, 95481128, 95481128, 95481128, 68493359, 103936882, 103936882, 155927022, 169722927],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 3378798, 4151940, 2948110, 2948110, 2948110, 2948110, 4151940, 4151940, 4151940, 4151940, 5870362, 3794498, 3794498, 2472244, 2242506]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 103944369, 103956471, 155574830, 169741384],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3570522, 4151342, 3111521, 3111521, 3111521, 3111521, 4151342, 4151342, 4151342, 4151342, 6035176, 3794237, 3793816, 2478109, 2242199]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 104283176, 104842913, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3215775, 4124273, 2802601, 2802601, 2802601, 2802601, 4124273, 4124273, 4124273, 4124273, 5707156, 3782457, 3762996, 2466241, 2228840]⟩,
⟨51784,102852139852,12936912303,0,61995776,0,61995776,[106903234, 106903234, 106903234, 106903234, 106903234, 127984928, 127984928, 160033207, 127984928, 127984928, 112462900, 103936882, 127984928, 127984928, 127984928, 127984928, 103936882, 103936882, 103936882, 103936882, 67342894, 108410833, 108197068, 155703879, 170844934],[3691360, 3691360, 3691360, 3691360, 3691360, 3045111, 3045111, 2403865, 3045111, 3045111, 3498054, 3794498, 3045111, 3045111, 3045111, 3045111, 3794498, 3794498, 3794498, 3794498, 5974785, 3638942, 3646374, 2475960, 2225599]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 103936882, 103936882, 157166343, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2860346, 4151940, 2489930, 2489930, 2489930, 2489930, 4151940, 4151940, 4151940, 4151940, 5347748, 3794498, 3794498, 2451606, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729132, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3309125, 4151940, 2885922, 2885922, 2885922, 2885922, 4151940, 4151940, 4151940, 4151940, 5798260, 3794498, 3794498, 2469678, 2242506]⟩,
⟨48940,102603158462,12860389603,0,61995776,0,61995776,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 107934892, 104880131, 156675716, 170611677],[2935904, 2935904, 2935904, 2935904, 2935904, 3012947, 3012947, 2785262, 3012947, 3012947, 3040241, 4030312, 2645926, 2645926, 2645926, 2645926, 4030312, 4030312, 4030312, 4030312, 5547842, 3655490, 3761702, 2459777, 2228416]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3150149, 4151940, 2744026, 2744026, 2744026, 2744026, 4151940, 4151940, 4151940, 4151940, 5647594, 3794498, 3794498, 2463824, 2242506]⟩,
⟨50132,105969817072,11725709437,0,61995776,0,61995776,[134419814, 134419814, 134419814, 134419814, 134419814, 147080934, 147080934, 178209299, 147080934, 147080934, 129242940, 111659002, 147080934, 147080934, 147080934, 147080934, 111659002, 111659002, 111659002, 111659002, 72699482, 114370434, 111133535, 156742837, 171704827],[2896867, 2896867, 2896867, 2896867, 2896867, 2619555, 2619555, 2136654, 2619555, 2619555, 3010549, 3526005, 2619555, 2619555, 2619555, 2619555, 3526005, 3526005, 3526005, 3526005, 5520295, 3431731, 3544275, 2458659, 2215213]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 108892094, 105810243, 156056331, 171136641],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 3910379, 2895919, 2895919, 2895919, 2895919, 3910379, 3910379, 3910379, 3910379, 5809850, 3622209, 3729362, 2470091, 2222076]⟩]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 109888462457019475 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 109888462457019475 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 109888462457019475 ≤ 112335157486277149 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23186162706,492184555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![284979136132,1930470869,9979561885,606601147],
![0,62294274420,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,251527915682,0,453610783],
![4092688924308,148840105820,66850788420,1439483352],
![0,0,0,0],
![42869872125291,901709411838,57608371622,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688870109,100658415697,18181643418,461957046]
  | some i => match i.val with
    | 1 => ![440467756697,126575126939,17850135680,406668675]
    | 3 => ![440467756697,126575126939,17850135680,406668675]
    | 4 => ![440467756697,126575126939,17850135680,406668675]
    | 5 => ![1397627369329,100609263117,17820128718,482343377]
    | 7 => ![1472057602769,101220949881,18321803118,457083590]
    | 9 => ![1417713110589,100609263117,17836740018,475117732]
    | 10 => ![1529516376369,100754252211,18615061252,447812406]
    | 12 => ![1359448285198,101953893565,20042075320,496892366]
    | 13 => ![1821042846469,100609263117,17820128718,474526102]
    | 15 => ![1461173343149,100609263117,17820128718,474526102]
    | 16 => ![1605039769929,102506212027,19375956918,429316571]
    | 17 => ![1577562120989,100609266117,17820128718,474526102]
    | 18 => ![1749596787869,103353551703,23324520504,403233347]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125535805597,17849059968,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,125535805597,17849059968,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,125535805597,17849059968,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 3219825, 3886185, 2806217, 2806217, 2806217, 2806217, 3886185, 3886185, 3886185, 3886185, 5547664, 3395679, 3507332, 2472875, 2242506]⟩,
⟨49888,101123818495,12789177533,0,61995776,0,61995776,[117764572, 117764572, 117764572, 117764572, 117764572, 126858505, 126858505, 137325447, 126858505, 126858505, 125375868, 103572475, 142680132, 142680132, 142680132, 142680132, 103572475, 103572475, 103572475, 103572475, 73514791, 116072739, 112787661, 156113976, 170280343],[3331265, 3331265, 3331265, 3331265, 3331265, 3076649, 3076649, 2833061, 3076649, 3076649, 3118161, 3809902, 2715474, 2715474, 2715474, 2715474, 3809902, 3809902, 3809902, 3809902, 5455393, 3378633, 3486763, 2469131, 2233224]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 122724653, 101767890, 139662999, 139662999, 139662999, 139662999, 101767891, 101767891, 101767891, 101767891, 72668460, 115463910, 112215653, 155949823, 169741384],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 3192390, 3886185, 2781729, 2781729, 2781729, 2781729, 3886185, 3886185, 3886185, 3886185, 5522764, 3395679, 3506651, 2471865, 2242199]⟩,
⟨58946,100656772999,18614014896,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 128179003, 104148907, 145870153, 145870153, 145870153, 145870153, 104148907, 104148907, 104148907, 104148907, 74409618, 115608235, 113102096, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3787126, 2645423, 2645423, 2645423, 2645423, 3787126, 3787126, 3787126, 3787126, 5384162, 3391638, 3475830, 2466241, 2228840]⟩,
⟨51784,101857351221,13158870838,0,61995776,0,61995776,[108755803, 108755803, 108755803, 108755803, 108755803, 120606584, 120606584, 149884602, 120606584, 120606584, 119882180, 109761699, 136428210, 136428210, 136428210, 136428210, 109761699, 109761699, 109761699, 109761699, 71761075, 116802280, 114816676, 155773827, 170902827],[3626947, 3626947, 3626947, 3626947, 3626947, 3251693, 3251693, 2572866, 3251693, 3251693, 3271975, 3591973, 2852763, 2852763, 2852763, 2852763, 3591973, 3591973, 3591973, 3591973, 5594995, 3358207, 3416215, 2474795, 2224900]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142401192, 101767890, 162055276, 162055276, 162055276, 162055276, 101767890, 101767890, 101767890, 101767890, 78949680, 115463910, 112196064, 157168121, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2721600, 3886185, 2370193, 2370193, 2370193, 2370193, 3886185, 3886185, 3886185, 3886185, 5066443, 3395679, 3507332, 2451577, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3395679, 3507332, 2469678, 2242506]⟩,
⟨48940,102410131679,12900541300,0,61995776,0,61995776,[128403152, 128403152, 128403152, 128403152, 128403152, 134241487, 134241487, 145020000, 134241487, 134241487, 131863440, 107364396, 150063113, 150063113, 150063113, 150063113, 107364396, 107364396, 107364396, 107364396, 75585778, 117352052, 114030767, 156515662, 171451625],[3033401, 3033401, 3033401, 3033401, 3033401, 2900783, 2900783, 2664092, 2900783, 2900783, 2953004, 3675326, 2569894, 2569894, 2569894, 2569894, 3675326, 3675326, 3675326, 3675326, 5299133, 3342814, 3443541, 2462442, 2218271]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463911, 112196064, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3395679, 3507332, 2463824, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 173844055, 142267070, 142267070, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 118687484, 156952311, 171878198],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2189376, 2724545, 2724545, 2798140, 3385178, 2436247, 2436247, 2436247, 2436247, 3385178, 3385178, 3385178, 3385178, 5143409, 3319200, 3305424, 2455170, 2213119]⟩,
⟨51867,100560854764,17554741609,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 124772447, 102837495, 141993428, 141993428, 141993428, 141993428, 102837495, 102837495, 102837495, 102837495, 73322165, 115512839, 112622379, 156076615, 170124610],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 3135055, 3840971, 2730554, 2730554, 2730554, 2730554, 3840971, 3840971, 3840971, 3840971, 5470727, 3394309, 3492510, 2469753, 2235817]⟩]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 110079704465369666 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 110079704465369666 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 110079704465369666 ≤ 112454568763785976 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305298041757,64260789796,1197115497,0],
![0,0,8782446388,606601147],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,400368021502,0,453619283],
![4092688924308,0,66850788420,1439474853],
![40782397446694,0,0,0],
![0,714180204676,51432601297,0],
![16133335159506,187529207163,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314289982565,100856619967,17812151782,514100799]
  | some i => match i.val with
    | 1 => ![440467767738,125571931608,17842158719,406668675]
    | 3 => ![440467767738,125571931608,17842158719,406668675]
    | 4 => ![440467767738,125571931608,17842158719,406668675]
    | 5 => ![1417946523865,100609263117,17812151782,475028890]
    | 7 => ![1486924530165,101226661587,18318507082,456920773]
    | 9 => ![1438031934065,100613183123,17828763082,473948613]
    | 10 => ![1529516392345,100790316413,18607084291,447812405]
    | 12 => ![1359988296239,101959030261,21253346801,496686592]
    | 13 => ![1821052132125,100609263117,17812151782,474526101]
    | 15 => ![1461173359125,100609263117,17812151782,474526101]
    | 16 => ![1614461091385,102397061465,19278435382,431282899]
    | 17 => ![1577562136965,100609263117,17812151782,474526101]
    | 18 => ![1749596803845,103353551703,21723567041,406899603]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,125571151605,17841083007,135946601,2863339,100334165,3946792,[70999002, 70999001, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 115463911, 112196064, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767890, 139675955, 139675955, 139675955, 139675955, 101767890, 101767891, 101767891, 101767891, 72672094, 115463910, 112196064, 149645101, 162860960],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 3192072, 3886185, 2781445, 2781445, 2781445, 2781445, 3886185, 3886185, 3886185, 3886185, 5522475, 3395679, 3507332, 2576855, 2356776]⟩,
⟨49888,101129530927,12787939946,0,61995776,0,61995776,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 126101147, 103589315, 143505513, 143505513, 143505513, 143505513, 103589315, 103589315, 103589315, 103589315, 73746317, 116078420, 112793182, 149853456, 163423577],[3297965, 3297965, 3297965, 3297965, 3297965, 3085124, 3085124, 2832310, 3085124, 3085124, 3097854, 3809190, 2697349, 2697349, 2697349, 2697349, 3809190, 3809190, 3809190, 3809190, 5436963, 3378474, 3486571, 2573385, 2347407]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 115467806, 112215653, 149705771, 162879417],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 3164637, 3883659, 2756957, 2756957, 2756957, 2756957, 3883659, 3883659, 3883659, 3883659, 5497575, 3395570, 3506651, 2575844, 2356469]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3781267, 2645423, 2645423, 2645423, 2645423, 3781267, 3781267, 3781267, 3781267, 5384162, 3390635, 3475830, 2571243, 2342560]⟩,
⟨51784,101862512558,13157719234,0,61995776,0,61995776,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 158784344, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116254488, 149470032, 164042210],[3625445, 3625445, 3625445, 3625445, 3625445, 3282437, 3282437, 2424662, 3282437, 3282437, 3271237, 3591134, 2852105, 2852105, 2852105, 2852105, 3591134, 3591134, 3591134, 3591134, 5594325, 3358063, 3373544, 2579770, 2337105]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767891, 162055806, 162055806, 162055806, 162055806, 101767891, 101767891, 101767891, 101767891, 78949828, 115463910, 112196064, 150862722, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2721589, 3886185, 2370184, 2370184, 2370184, 2370184, 3886185, 3886185, 3886185, 3886185, 5066433, 3395679, 3507332, 2556578, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767891, 101767891, 101767891, 73345286, 115463910, 112196064, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3395679, 3507332, 2574680, 2356776]⟩,
⟨48940,102300866507,12923269660,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 117243381, 113925172, 150238693, 164490164],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2942911, 3686525, 2561184, 2561184, 2561184, 2561184, 3686525, 3686525, 3686525, 3686525, 5288984, 3345857, 3447212, 2566970, 2329645]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767891, 101767891, 75157854, 115463910, 112196064, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3395679, 3507332, 2568826, 2356776]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 162216607, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 116808993, 150646884, 165016231],[2775038, 2775038, 2775038, 2775038, 2775038, 2749317, 2749317, 2367506, 2749317, 2749317, 2798140, 3385178, 2436247, 2436247, 2436247, 2436247, 3385178, 3385178, 3385178, 3385178, 5143409, 3319200, 3358019, 2560172, 2320885]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767891, 133921104, 133921104, 133921104, 133921104, 101767891, 101767891, 101767891, 101767891, 71057811, 115463910, 112196064, 149331996, 162860960],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 3333657, 3886185, 2907818, 2907818, 2907818, 2907818, 3886185, 3886185, 3886185, 3886185, 5650977, 3395679, 3507332, 2582069, 2356776]⟩]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 107444477250479912 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 107444477250479912 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 107444477250479912 ≤ 109790740539879752 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528500,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305298041757,64260789796,9979561885,0],
![0,0,0,606601147],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,251492569674,66850788420,453619283],
![4092688924309,148875451828,0,1285915929],
![0,0,0,153558924],
![42869872125291,698348550318,57608371622,0],
![16790647291951,203360861520,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314289966587,100842593205,17812151757,514100799]
  | some i => match i.val with
    | 1 => ![440467756696,126610472947,17842158719,406668675]
    | 3 => ![440467756696,126610472947,17842158719,406668675]
    | 4 => ![440467756696,126610472947,17842158719,406668675]
    | 5 => ![1417946507887,100609263117,17812151757,475028890]
    | 7 => ![1486924514187,101226661587,18318507057,456920773]
    | 9 => ![1438031918087,100613183123,17828763057,473948613]
    | 10 => ![1529516376367,100790316413,18607084291,447812405]
    | 12 => ![1359988285196,101959030261,20040806039,496686592]
    | 13 => ![1821052116147,100609263117,17812151757,474526101]
    | 15 => ![1461173343147,100609263117,17812151757,474526101]
    | 16 => ![1614461075407,102397061465,19278435357,431282899]
    | 17 => ![1577562120987,100609263117,17812151757,474526101]
    | 18 => ![1749596787867,103353551703,23319216439,406899603]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,125571151605,17841083007,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,125571151605,17841083007,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767891, 139675955, 139675955, 139675955, 139675955, 101767891, 101767891, 101767891, 101767891, 72672094, 115463910, 112196064, 155950528, 169722927],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 3192072, 3886185, 2781445, 2781445, 2781445, 2781445, 3886185, 3886185, 3886185, 3886185, 5522475, 3395679, 3507332, 2471853, 2242506]⟩,
⟨49888,101129530927,12787939946,0,61995776,0,61995776,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 126101147, 103589315, 143505513, 143505513, 143505513, 143505513, 103589315, 103589315, 103589315, 103589315, 73746317, 116078420, 112793182, 156158883, 170285544],[3297965, 3297965, 3297965, 3297965, 3297965, 3085124, 3085124, 2832310, 3085124, 3085124, 3097854, 3809190, 2697349, 2697349, 2697349, 2697349, 3809190, 3809190, 3809190, 3809190, 5436963, 3378474, 3486571, 2468383, 2233137]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 115467806, 112215653, 156011198, 169741384],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 3164637, 3883659, 2756957, 2756957, 2756957, 2756957, 3883659, 3883659, 3883659, 3883659, 5497575, 3395570, 3506651, 2470842, 2242199]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3781267, 2645423, 2645423, 2645423, 2645423, 3781267, 3781267, 3781267, 3781267, 5384162, 3390635, 3475830, 2466241, 2228840]⟩,
⟨51784,101862512558,13157719234,0,61995776,0,61995776,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 149933566, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 114824586, 155775459, 170904177],[3625445, 3625445, 3625445, 3625445, 3625445, 3282437, 3282437, 2572051, 3282437, 3282437, 3271237, 3591134, 2852105, 2852105, 2852105, 2852105, 3591134, 3591134, 3591134, 3591134, 5594325, 3358063, 3415940, 2474768, 2224883]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767890, 162055806, 162055806, 162055806, 162055806, 101767890, 101767890, 101767890, 101767890, 78949828, 115463910, 112196064, 157168149, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2721589, 3886185, 2370184, 2370184, 2370184, 2370184, 3886185, 3886185, 3886185, 3886185, 5066433, 3395679, 3507332, 2451576, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3395679, 3507332, 2469678, 2242506]⟩,
⟨48940,102300866507,12923269660,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 117243381, 113925172, 156544120, 171352131],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2942911, 3686525, 2561184, 2561184, 2561184, 2561184, 3686525, 3686525, 3686525, 3686525, 5288984, 3345857, 3447212, 2461968, 2219473]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767891, 101767890, 101767890, 75157854, 115463910, 112196064, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3395679, 3507332, 2463824, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173863568, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 118690636, 156952311, 171878198],[2775038, 2775038, 2775038, 2775038, 2775038, 2749317, 2749317, 2189141, 2749317, 2749317, 2798140, 3385178, 2436247, 2436247, 2436247, 2436247, 3385178, 3385178, 3385178, 3385178, 5143409, 3319200, 3305336, 2455170, 2213119]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767890, 101767890, 101767890, 101767890, 71057811, 115463910, 112196064, 155637423, 169722927],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 3333657, 3886185, 2907818, 2907818, 2907818, 2907818, 3886185, 3886185, 3886185, 3886185, 5650977, 3395679, 3507332, 2477067, 2242506]⟩]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 109628986593618510 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 109628986593618510 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 109628986593618510 ≤ 111975249883018350 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23150118199,572200392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41302885496,0,685651127],
![0,0,8231842049,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175013178476,298859875430,0,468427864],
![3490506966796,118302249261,58623408161,1719787321],
![41645122547958,0,0,0],
![0,719711964572,61407701393,0],
![16133335159506,188161248377,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688886086,100625166365,18101627605,464970459]
  | some i => match i.val with
    | 1 => ![440467767739,126063578519,17770119844,406668675]
    | 3 => ![440467767739,126063578519,17770119844,406668675]
    | 4 => ![440467767739,126063578519,17770119844,406668675]
    | 5 => ![1397627385306,100856044662,17740112905,482809631]
    | 7 => ![1467253607086,101113147347,18316347805,457858052]
    | 9 => ![1417713126566,100703687062,17756724205,474916655]
    | 10 => ![1529516392346,101046153681,18535045415,447077823]
    | 12 => ![1398330296240,100850495502,20734246340,482533577]
    | 13 => ![1821138538786,100621427708,17740112905,469475056]
    | 15 => ![1461173359126,100621427708,17740112905,469475056]
    | 16 => ![1614171744946,102034917157,19243107505,430476743]
    | 17 => ![1577562136966,100621427708,17740112905,469475056]
    | 18 => ![1749596803846,103362018200,22780388932,403233347]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5888084, 3818959, 3942615, 2577877, 2356776]⟩,
⟨49888,101085389237,12797503161,0,61995776,0,61995776,[117380254, 117380254, 117380254, 117380254, 117380254, 126591796, 126591796, 137869686, 126591796, 126591796, 111238727, 97553918, 126591796, 126591796, 126591796, 126591796, 97553918, 97553918, 97553918, 97553918, 69382431, 104057521, 101112497, 149794038, 163501221],[3342025, 3342025, 3342025, 3342025, 3342025, 3084117, 3084117, 2821109, 3084117, 3084117, 3540618, 4064319, 3084117, 3084117, 3084117, 3084117, 4064319, 4064319, 4064319, 4064319, 5789665, 3790303, 3913890, 2574375, 2346114]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 103378366, 100452563, 149644396, 162879417],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151342, 3161124, 3161124, 3161124, 3161124, 4151342, 4151342, 4151342, 4151342, 5859692, 3818107, 3941787, 2576867, 2356469]⟩,
⟨58946,101018330662,18533999059,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 104290628, 101339006, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3435007, 4074560, 2992858, 2992858, 2992858, 2992858, 4074560, 4074560, 4074560, 4074560, 5707156, 3782198, 3904315, 2571243, 2342560]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[111866371, 111866371, 111866371, 111866371, 111866371, 122765261, 122765261, 155521121, 122765261, 122765261, 107876275, 95481128, 122765261, 122765261, 122765261, 122765261, 95481128, 95481128, 95481128, 95481128, 68309056, 103949432, 103964203, 149585848, 164138065],[3518795, 3518795, 3518795, 3518795, 3518795, 3191253, 3191253, 2479004, 3191253, 3191253, 3657528, 4151940, 3191253, 3191253, 3191253, 3191253, 4151940, 4151940, 4151940, 4151940, 5887091, 3794061, 3793548, 2577841, 2335509]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 103358207, 100432974, 150862983, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3030604, 4151940, 2637324, 2637324, 2637324, 2637324, 4151940, 4151940, 4151940, 4151940, 5347011, 3818959, 3942615, 2556574, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3550932, 4151940, 3093568, 3093568, 3093568, 3093568, 4151940, 4151940, 4151940, 4151940, 5798260, 3818959, 3942615, 2574680, 2356776]⟩,
⟨48940,102008120452,12984164064,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 133884505, 133884505, 144634356, 133884505, 133884505, 118406159, 100887586, 134748471, 134748471, 134748471, 134748471, 100887586, 100887586, 100887586, 100887586, 71670446, 105182230, 102205374, 150237819, 164530954],[3012947, 3012947, 3012947, 3012947, 3012947, 2908622, 2908622, 2672560, 2908622, 2908622, 3313301, 3923398, 2889650, 2889650, 2889650, 2889650, 3923398, 3923398, 3923398, 3923398, 5602209, 3751198, 3867692, 2566984, 2328966]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3363307, 4151940, 2934283, 2934283, 2934283, 2934283, 4151940, 4151940, 4151940, 4151940, 5647594, 3818959, 3942615, 2568826, 2356776]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 109199496, 106377107, 150646884, 165016231],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2230291, 2724545, 2724545, 3128323, 3759532, 2724545, 2724545, 2724545, 2724545, 3759532, 3759532, 3759532, 3759532, 5434324, 3611521, 3709653, 2560172, 2320885]⟩,
⟨51867,100596899271,17547907592,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 103796938, 100859289, 149771188, 163262643],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 3553450, 4138922, 3095876, 3095876, 3095876, 3095876, 4138922, 4138922, 4138922, 4138922, 5800358, 3800413, 3924594, 2574755, 2350087]⟩]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 105717904553282638 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 105717904553282638 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 105717904553282638 ≤ 108092768851698948 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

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
  | none => ![2023401886504,131090973441,21348586416,397303727]
  | some i => match i.val with
    | 1 => ![440467756696,119740601946,19158185395,406356295]
    | 3 => ![440467756696,119740601946,19158185395,406356295]
    | 4 => ![440467756696,119740601946,19158185395,406356295]
    | 5 => ![1843888917455,110293415723,19128178433,446623729]
    | 7 => ![1866722787775,110293415723,19128178433,446623729]
    | 9 => ![1689727517855,110293415723,20572039627,480152199]
    | 10 => ![2017716274235,110293415723,19128178433,446623729]
    | 12 => ![1923317494775,111644035687,22334298955,417935567]
    | 13 => ![2433960991775,110293415723,19128178433,446623729]
    | 15 => ![1948521423635,110293415723,19128178433,446623729]
    | 16 => ![2201138286504,114748347972,22778735697,370714639]
    | 17 => ![2102101150815,110293415723,19128178433,446623729]
    | 18 => ![2438655091515,117678683026,26829415515,338228195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 2460184, 3680656, 2135853, 2135853, 2135853, 2135853, 3680656, 3680656, 3680656, 3680656, 5177509, 3177413, 3275009, 2464237, 2241602]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 2441641, 3680656, 2120548, 2120548, 2229391, 2120548, 3680656, 3680656, 3680656, 3680656, 5152921, 3177413, 3275009, 2463089, 2241602]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 149070833, 107168383, 169645455, 169645455, 169645455, 169645455, 107168382, 107168383, 107168383, 107168383, 74913038, 123213798, 121429674, 155882489, 170992760],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 2585375, 3680656, 2242891, 2242891, 2242891, 2242891, 3680656, 3680656, 3680656, 3680656, 5343512, 3177413, 3227346, 2471989, 2222917]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 187854911, 187854911, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2319023, 3680656, 2229391, 2019342, 2019342, 2229391, 3680656, 3680656, 3680656, 3680656, 4990328, 3177413, 3275009, 2455497, 2241602]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 160466576, 118702385, 182614028, 182614028, 182614028, 182614028, 118702385, 118702385, 118702385, 118702385, 78550830, 124557068, 123507810, 156588071, 171576735],[3050620, 3050620, 3050620, 3050620, 3050620, 2806450, 2806450, 2353119, 2806450, 2806450, 2395682, 3303674, 2082615, 2082615, 2082615, 2082615, 3303674, 3303674, 3303674, 3303674, 5091979, 3139819, 3169185, 2460243, 2215866]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 185378446, 107168382, 201302772, 201302772, 170456466, 201302772, 107168382, 107168382, 107168382, 107168382, 86503293, 123213798, 119726616, 158130521, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2049240, 3680656, 1856988, 1856988, 2229391, 1856988, 3680656, 3680656, 3680656, 3680656, 4601241, 3177413, 3275009, 2434568, 2241602]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 161696154, 107168382, 184013311, 170456466, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 2375215, 3680656, 2065721, 2229391, 2065721, 2065721, 3680656, 3680656, 3680656, 3680656, 5064839, 3177413, 3275009, 2458976, 2241602]⟩,
⟨48940,114747567969,10334218632,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 174020119, 120301069, 198038219, 198038219, 198038219, 198038219, 120301069, 120301069, 120301069, 120301069, 82877444, 127644486, 124031907, 157427256, 172271287],[2637188, 2637188, 2637188, 2637188, 2637188, 2504824, 2504824, 2299119, 2504824, 2504824, 2186368, 3258932, 1896400, 1896400, 1896400, 1896400, 3258932, 3258932, 3258932, 3258932, 4816796, 3053411, 3154517, 2446274, 2207481]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168383, 192539842, 170456466, 192539842, 192539842, 107168383, 107168383, 107168383, 107168383, 81335104, 123213798, 119726616, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2250496, 3680656, 1962782, 2229391, 1962782, 1962782, 3680656, 3680656, 3680656, 3680656, 4908488, 3177413, 3275009, 2451254, 2241602]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 185607443, 134871871, 170456466, 170456466, 211224815, 211224815, 134871871, 134871871, 134871871, 134871871, 86576394, 130131824, 128808655, 158144700, 172865079],[2370618, 2370618, 2370618, 2370618, 2370618, 2285321, 2285321, 1923004, 2285321, 2285321, 2046476, 2885776, 2229391, 2229391, 1769086, 1769086, 2885776, 2885776, 2885776, 2885776, 4596895, 2989823, 3020829, 2434332, 2200312]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 165349206, 115047780, 170456466, 188170555, 188170555, 188170555, 115047780, 115047780, 115047780, 115047780, 80109482, 125872139, 122309720, 156890385, 171826946],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 2314406, 3406806, 2229391, 2015531, 2015531, 2015531, 3406806, 3406806, 3406806, 3406806, 4984206, 3103014, 3202716, 2455211, 2212846]⟩]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 120092108042461066 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 120092108042461066 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 120092108042461066 ≤ 122621771856961632 := by decide +kernel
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
  | none => ![2023401897547,131090973441,21348586416,397303727]
  | some i => match i.val with
    | 1 => ![440467767739,119740601946,19158185395,406356295]
    | 3 => ![440467767739,119740601946,19158185395,406356295]
    | 4 => ![440467767739,119740601946,19158185395,406356295]
    | 5 => ![1843888933433,110293415723,19128178457,446623730]
    | 7 => ![1866722803753,110293415723,19128178457,446623730]
    | 9 => ![1689727533833,110293415723,20572023493,480152199]
    | 10 => ![2017716290213,110293415723,19128178457,446623730]
    | 12 => ![1923317510753,111644035687,22334282821,417935567]
    | 13 => ![2433961007753,110293415723,19128178457,446623730]
    | 15 => ![1948521439613,110293415723,19128178457,446623730]
    | 16 => ![2201138297547,114748347972,22778735697,370714639]
    | 17 => ![2102101166793,110293415723,19128178457,446623730]
    | 18 => ![2438655107493,117678683026,26829399381,338228195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213799, 119726616, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 97317394, 97317394, 116424077, 97317394, 97317394, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 150042722, 162860960],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 2460184, 3680656, 2135853, 2135853, 2135853, 2135853, 3680656, 3680656, 3680656, 3680656, 5177509, 3177413, 3275009, 2569197, 2355825]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 157705592, 107168382, 179471976, 179471976, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 150111694, 162860960],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 2441641, 3680656, 2120548, 2120548, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5152921, 3177413, 3275009, 2568049, 2355825]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229483, 112229482, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 149070833, 107168383, 169645455, 169645455, 169645455, 169645455, 107168383, 107168383, 107168383, 107168383, 74913038, 123213799, 121429674, 149577062, 164130793],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 2585375, 3680656, 2242891, 2242891, 2242891, 2242891, 3680656, 3680656, 3680656, 3680656, 5343512, 3177413, 3227346, 2576948, 2334688]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 170456466, 187854911, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 150567785, 162860960],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2319023, 3680656, 2229391, 2229391, 2019342, 2019342, 3680656, 3680656, 3680656, 3680656, 4990328, 3177413, 3275009, 2560457, 2355825]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 160466576, 118702385, 170456466, 182614028, 182614028, 182614028, 118702385, 118702385, 118702385, 118702385, 78550830, 124557068, 123507810, 150282644, 164714768],[3050620, 3050620, 3050620, 3050620, 3050620, 2806450, 2806450, 2353119, 2806450, 2806450, 2395682, 3303674, 2229391, 2082615, 2082615, 2082615, 3303674, 3303674, 3303674, 3303674, 5091979, 3139819, 3169185, 2565203, 2324967]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 185378446, 107168382, 201302772, 170456466, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 86503293, 123213798, 119726616, 151825094, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2049240, 3680656, 1856988, 2229391, 1856988, 1856988, 3680656, 3680656, 3680656, 3680656, 4601241, 3177413, 3275009, 2539528, 2355825]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 161696154, 107168383, 170456466, 184013311, 170456466, 184013311, 107168383, 107168383, 107168383, 107168383, 78943341, 123213799, 119726616, 150358775, 162860960],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 2375215, 3680656, 2229391, 2065721, 2229391, 2065721, 3680656, 3680656, 3680656, 3680656, 5064839, 3177413, 3275009, 2563936, 2355825]⟩,
⟨48940,114747567969,10334218632,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 174020119, 120301069, 198038219, 170456466, 198038219, 198038219, 120301069, 120301069, 120301069, 120301069, 82877444, 127644486, 124031907, 151121829, 165409320],[2637188, 2637188, 2637188, 2637188, 2637188, 2504824, 2504824, 2299119, 2504824, 2504824, 2186368, 3258932, 1896400, 2229391, 1896400, 1896400, 3258932, 3258932, 3258932, 3258932, 4816796, 3053411, 3154517, 2551234, 2313406]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168383, 170456466, 192539842, 192539842, 192539842, 107168382, 107168383, 107168383, 107168383, 81335104, 123213798, 119726616, 150822678, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2250496, 3680656, 2229391, 1962782, 1962782, 1962782, 3680656, 3680656, 3680656, 3680656, 4908488, 3177413, 3275009, 2556214, 2355825]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 185607443, 134871871, 170456466, 211224815, 211224815, 211224815, 134871871, 134871871, 134871871, 134871871, 86576394, 130131824, 128808655, 151839273, 166003112],[2370618, 2370618, 2370618, 2370618, 2370618, 2285321, 2285321, 1923004, 2285321, 2285321, 2046476, 2885776, 2229391, 1769086, 1769086, 1769086, 2885776, 2885776, 2885776, 2885776, 4596895, 2989823, 3020829, 2539292, 2303521]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 165349206, 115047780, 188170555, 188170555, 188170555, 188170555, 115047780, 115047780, 115047780, 115047780, 80109482, 125872139, 122309720, 150584958, 164964979],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 2314406, 3406806, 2015531, 2015531, 2015531, 2015531, 3406806, 3406806, 3406806, 3406806, 4984206, 3103014, 3202716, 2560171, 2320802]⟩]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 118085879189144855 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 118085879189144855 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 118085879189144855 ≤ 120615543003645421 := by decide +kernel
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
  | none => ![2023401897547,131090973441,21348586416,397303727]
  | some i => match i.val with
    | 1 => ![440467767739,119740601946,19158185395,406356295]
    | 3 => ![440467767739,119740601946,19158185395,406356295]
    | 4 => ![440467767739,119740601946,19158185395,406356295]
    | 5 => ![1843888933433,110293415723,19128178458,446623833]
    | 7 => ![1866722803753,110293415723,19128178458,446623833]
    | 9 => ![1689727533833,110293415723,21376249125,480152199]
    | 10 => ![2017716290213,110293415723,19128178458,446623833]
    | 12 => ![1906177097547,112359842324,22541594265,422300661]
    | 13 => ![2433961007753,110293415723,19128178458,446623833]
    | 15 => ![1948521439613,110293415723,19128178458,446623833]
    | 16 => ![2308113497547,112983701419,21719414481,388499503]
    | 17 => ![2102101166793,110293415723,19128178458,446623833]
    | 18 => ![2438655107493,117678683026,24874897761,338228195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3328504, 4150265, 2903247, 2903247, 2903247, 2903247, 4150265, 4150265, 4150265, 4150265, 5679988, 3817419, 3941025, 2569197, 2355825]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481129, 71020181, 103358206, 100432974, 150111694, 162860960],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 3297328, 4150265, 2875420, 2875420, 2875420, 2875420, 4150265, 4150265, 4150265, 4150265, 5651692, 3817419, 3941025, 2568049, 2355825]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 103949432, 103084412, 149577062, 164130793],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 3572011, 4150265, 3112950, 3112950, 3112950, 3112950, 4150265, 4150265, 4150265, 4150265, 5888826, 3792531, 3828988, 2576948, 2334688]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481129, 95481129, 95481129, 73371664, 103358207, 100432974, 150567785, 162860960],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3091168, 4150265, 2691409, 2691409, 2691409, 2691409, 4150265, 4150265, 4150265, 4150265, 5464582, 3817419, 3941025, 2560457, 2355825]⟩,
⟨51784,112359062321,10815715378,0,0,0,0,[126605774, 126605774, 126605774, 126605774, 126605774, 137534083, 137534083, 164536657, 137534083, 137534083, 120853933, 102946770, 137534083, 137534083, 137534083, 137534083, 102946770, 102946770, 102946770, 102946770, 71634616, 107501101, 104458617, 150230869, 164671917],[3082482, 3082482, 3082482, 3082482, 3082482, 2827338, 2827338, 2327932, 2827338, 2827338, 3243459, 3834805, 2827338, 2827338, 2827338, 2827338, 3834805, 3834805, 3834805, 3834805, 5602801, 3669092, 3774834, 2566065, 2325680]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481129, 95481129, 95481129, 79854015, 103358207, 100432974, 151825094, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2628291, 4150265, 2289659, 2289659, 2289659, 2289659, 4150265, 4150265, 4150265, 4150265, 5001870, 3817419, 3941025, 2539528, 2355825]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920450, 139618808, 128920450, 128920451, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481129, 95481129, 95481129, 72294063, 103358207, 100432974, 150358775, 162860960],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 3185644, 4150265, 2775735, 2775735, 2775735, 2775735, 4150265, 4150265, 4150265, 4150265, 5550328, 3817419, 3941025, 2563936, 2355825]⟩,
⟨48940,112982921416,10701284556,0,0,0,0,[153301854, 153301854, 153301854, 153301854, 153301854, 146752312, 146752312, 158535344, 146752312, 146752312, 140462489, 104803306, 159848995, 159848995, 159848995, 159848995, 104803306, 104803306, 104803306, 104803306, 77894134, 106503310, 103489066, 151444958, 165676758],[2514946, 2514946, 2514946, 2514946, 2514946, 2624992, 2624992, 2427829, 2624992, 2624992, 2763058, 3762855, 2405962, 2405962, 2405962, 2405962, 3762855, 3762855, 3762855, 3762855, 5137385, 3703771, 3811890, 2545855, 2308954]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 130412146, 95481129, 148411512, 148411512, 148411512, 148411512, 95481128, 95481128, 95481128, 95481128, 74685826, 103358207, 100432974, 150822678, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2983670, 4150265, 2596350, 2596350, 2596350, 2596350, 4150265, 4150265, 4150265, 4150265, 5360013, 3817419, 3941025, 2556214, 2355825]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 181568069, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 110332780, 107210154, 151839273, 166003112],[2370618, 2370618, 2370618, 2370618, 2370618, 2285321, 2285321, 2095242, 2285321, 2285321, 2623265, 3374997, 2285321, 2285321, 2285321, 2285321, 3374997, 3374997, 3374997, 3374997, 4996816, 3570677, 3679204, 2539292, 2303521]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 106016547, 103016079, 150584958, 164964979],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 3083405, 3817321, 2684480, 2684480, 2684480, 2684480, 3817321, 3817321, 3817321, 3817321, 5457537, 3720688, 3831876, 2560171, 2320802]⟩]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 114020488486348912 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 114020488486348912 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 114020488486348912 ≤ 116550152300849478 := by decide +kernel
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
  | none => ![2023401886505,131090973441,21348586416,397303727]
  | some i => match i.val with
    | 1 => ![440467756696,119740601946,19158185395,406357018]
    | 3 => ![440467756696,119740601946,19158185395,406357018]
    | 4 => ![440467756696,119740601946,19158185395,406357018]
    | 5 => ![1843888917456,110293415723,19128178432,446623549]
    | 7 => ![1866722787776,110293415723,19128178432,446623549]
    | 9 => ![1689727517856,110293415723,21376265837,480152199]
    | 10 => ![2017716274236,110293415723,19128178432,446623549]
    | 12 => ![1899614686505,112633896908,22481877213,423971787]
    | 13 => ![2433960991776,110293415723,19128178432,446623549]
    | 15 => ![1948521423636,110293415723,19128178432,446623549]
    | 16 => ![2241559513696,113940822392,22378462971,377377599]
    | 17 => ![2102101150816,110293415723,19128178432,446623549]
    | 18 => ![2438655091516,117678683026,24874897867,338228195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103936882, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3328504, 4150265, 2903247, 2903247, 2903247, 2903247, 4150265, 4150265, 4150265, 4150265, 5679988, 3792967, 3792967, 2464237, 2241602]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481128, 71020181, 103936882, 103936882, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 3297328, 4150265, 2875420, 2875420, 2875420, 2875420, 4150265, 4150265, 4150265, 4150265, 5651692, 3792967, 3792967, 2463089, 2241602]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 103936882, 106588320, 155882489, 170992760],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 3572011, 4150265, 3112950, 3112950, 3112950, 3112950, 4150265, 4150265, 4150265, 4150265, 5888826, 3792967, 3700816, 2471989, 2222917]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481128, 95481128, 95481128, 73371664, 103936882, 103936882, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3091168, 4150265, 2691409, 2691409, 2691409, 2691409, 4150265, 4150265, 4150265, 4150265, 5464582, 3792967, 3792967, 2455497, 2241602]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 137169747, 137169747, 164100789, 137169747, 137169747, 120533783, 103936882, 137169747, 137169747, 137169747, 137169747, 103936882, 103936882, 103936882, 103936882, 71532417, 108410833, 107892107, 156516474, 171517478],[3094680, 3094680, 3094680, 3094680, 3094680, 2835336, 2835336, 2335187, 2835336, 2835336, 3252419, 3792967, 2835336, 2835336, 2835336, 2835336, 3792967, 3792967, 3792967, 3792967, 5610933, 3637474, 3655503, 2461435, 2216582]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481128, 95481128, 95481128, 79854015, 103936882, 103936882, 158130521, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2628291, 4150265, 2289659, 2289659, 2289659, 2289659, 4150265, 4150265, 4150265, 4150265, 5001870, 3792967, 3792967, 2434568, 2241602]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481128, 95481128, 95481128, 72294063, 103936882, 103936882, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 3185644, 4150265, 2775735, 2775735, 2775735, 2775735, 4150265, 4150265, 4150265, 4150265, 5550328, 3792967, 3792967, 2458976, 2241602]⟩,
⟨48940,113940042389,10502192849,0,0,0,0,[148881443, 148881443, 148881443, 148881443, 148881443, 151205339, 151205339, 163345914, 151205339, 151205339, 137215649, 107173983, 156154030, 156154030, 156154030, 156154030, 107173983, 107173983, 107173983, 107173983, 76857666, 110909089, 107770152, 157549353, 172372340],[2588527, 2588527, 2588527, 2588527, 2588527, 2549844, 2549844, 2347753, 2549844, 2549844, 2834328, 3680461, 2467468, 2467468, 2467468, 2467468, 3680461, 3680461, 3680461, 3680461, 5209052, 3550647, 3659741, 2444242, 2206261]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 130412146, 95481129, 148411512, 148411512, 148411512, 148411512, 95481129, 95481129, 95481129, 95481129, 74685826, 103936882, 103936882, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2983670, 4150265, 2596350, 2596350, 2596350, 2596350, 4150265, 4150265, 4150265, 4150265, 5360013, 3792967, 3792967, 2451254, 2241602]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 181568069, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 113938743, 110714062, 158144700, 172865079],[2370618, 2370618, 2370618, 2370618, 2370618, 2285321, 2285321, 2095242, 2285321, 2285321, 2623265, 3374997, 2285321, 2285321, 2285321, 2285321, 3374997, 3374997, 3374997, 3374997, 4996816, 3445351, 3557425, 2434332, 2200312]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 109622510, 106519986, 156890385, 171826946],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 3083405, 3817321, 2684480, 2684480, 2684480, 2684480, 3817321, 3817321, 3817321, 3817321, 5457537, 3595362, 3703191, 2455211, 2212846]⟩]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 116108063912168528 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 116108063912168528 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 116108063912168528 ≤ 118637727726669094 := by decide +kernel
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
  | none => ![2023401701950,131090973441,21348586416,397307552]
  | some i => match i.val with
    | 1 => ![440467522995,119740601946,19158185395,406357017]
    | 3 => ![440467522995,119740601946,19158185395,406357017]
    | 4 => ![440467522995,119740601946,19158185395,406357017]
    | 5 => ![1843889051790,110293415723,19128177906,447927520]
    | 7 => ![1866722922110,110293415723,19128177906,446623848]
    | 9 => ![1689727652804,110293415723,20571985335,500426208]
    | 10 => ![2017716408570,110293415723,19128177906,446623848]
    | 12 => ![1922204852804,111690512201,20794102206,425843496]
    | 13 => ![2433961126110,110293415723,19128177906,446623848]
    | 15 => ![1948521557970,110293415723,19128177906,446623848]
    | 16 => ![2312832452804,113058729438,21673014306,389525291]
    | 17 => ![2102101285150,110293415723,19128177906,446623848]
    | 18 => ![2438655252804,117678683026,26829429583,338228195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481128, 97317394, 97317394, 97317394, 97317394, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 118927719, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3297368, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 118927719, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3297368, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 85514728, 95481129, 97317394, 97317394, 97317394, 97317394, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 118927719, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 4660011, 4150265, 4072674, 4072674, 4072674, 4072674, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3297368, 2410231, 2169350]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 117815193, 95481128, 134075940, 134075940, 134075940, 134075940, 95481128, 95481129, 95481129, 95481129, 70664578, 115439622, 118927719, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3328504, 4150265, 2903247, 2903247, 2903247, 2903247, 4150265, 4150265, 4150265, 4150265, 5679988, 3394990, 3297368, 2376940, 2169350]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920451, 139618809, 128920450, 128920451, 118929152, 95481128, 135343647, 135343647, 135343647, 135343647, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 118927719, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 3297328, 4150265, 2875420, 2875420, 2875420, 2875420, 4150265, 4150265, 4150265, 4150265, 5651692, 3387176, 3297368, 2375792, 2169350]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 110294393, 95481128, 125517126, 125517126, 125517126, 125517126, 95481128, 95481128, 95481128, 95481128, 68263760, 113554594, 118927719, 161126822, 176699544],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 3572011, 4150265, 3112950, 3112950, 3112950, 3112950, 4150265, 4150265, 4150265, 4150265, 5888826, 3458702, 3297368, 2384692, 2154019]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 126295404, 95481128, 143726582, 143726582, 143726582, 143726582, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 118927719, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3091168, 4150265, 2691409, 2691409, 2691409, 2691409, 4150265, 4150265, 4150265, 4150265, 5464582, 3335503, 3297368, 2368200, 2169350]⟩,
⟨51784,111689732198,10965057187,0,0,0,0,[127670305, 127670305, 127670305, 127670305, 127670305, 138423911, 138423911, 151778836, 138423911, 138423911, 121635842, 100528596, 138423911, 138423911, 138423911, 138423911, 100528596, 100528596, 100528596, 100528596, 71884220, 116397237, 120892252, 161829042, 177280737],[3052688, 3052688, 3052688, 3052688, 3052688, 2807806, 2807806, 2540298, 2807806, 2807806, 3221576, 3936985, 2807806, 2807806, 2807806, 2807806, 3936985, 3936985, 3936985, 3936985, 5582940, 3368189, 3242386, 2373003, 2147003]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920450, 139618809, 128920450, 128920450, 146602006, 95481128, 166835883, 166835883, 166835883, 166835883, 95481128, 95481128, 95481128, 95481128, 79854015, 118927719, 118927719, 163374854, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2628291, 4150265, 2289659, 2289659, 2289659, 2289659, 4150265, 4150265, 4150265, 4150265, 5001870, 3297368, 3297368, 2347271, 2169350]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920451, 139618809, 128920451, 128920450, 122919714, 95481128, 139884982, 139884982, 139884982, 139884982, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 118927719, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 3185644, 4150265, 2775735, 2775735, 2775735, 2775735, 4150265, 4150265, 4150265, 4150265, 5550328, 3359183, 3297368, 2371679, 2169350]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 140692705, 104635214, 160110985, 160110985, 160110985, 160110985, 104635214, 104635214, 104635214, 104635214, 77967625, 121173686, 121928705, 163008972, 178257306],[2509728, 2509728, 2509728, 2509728, 2509728, 2631923, 2631923, 2433507, 2631923, 2631923, 2758005, 3768697, 2401601, 2401601, 2401601, 2401601, 3768697, 3768697, 3768697, 3768697, 5132304, 3234510, 3213379, 2353362, 2135213]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920451, 130412146, 95481128, 148411512, 148411512, 148411512, 148411512, 95481128, 95481128, 95481128, 95481128, 74685826, 118596947, 118927719, 162372438, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2983670, 4150265, 2596350, 2596350, 2596350, 2596350, 4150265, 4150265, 4150265, 4150265, 5360013, 3306625, 3297368, 2363957, 2169350]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 195834647, 167096486, 167096486, 146831003, 116153966, 167096486, 167096486, 167096486, 167096486, 116153966, 116153966, 116153966, 116153966, 79927116, 122712201, 128009759, 163389032, 178571863],[2370618, 2370618, 2370618, 2370618, 2370618, 2285321, 2285321, 1923004, 2285321, 2285321, 2623265, 3374997, 2285321, 2285321, 2285321, 2285321, 3374997, 3374997, 3374997, 3374997, 4996816, 3191451, 3043188, 2347035, 2131415]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 126572766, 103360526, 144042225, 144042225, 144042225, 144042225, 103360526, 103360526, 103360526, 103360526, 73460204, 117634637, 121510824, 162134718, 177533729],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 3083405, 3817321, 2684480, 2684480, 2684480, 2684480, 3817321, 3817321, 3817321, 3817321, 5457537, 3333558, 3225074, 2367914, 2143948]⟩]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 118024148703544548 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 118024148703544548 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 118024148703544548 ≤ 120553812518045114 := by decide +kernel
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
  | none => ![1890849116336,111476029485,19927630687,428423835]
  | some i => match i.val with
    | 1 => ![440467756697,119740601946,19158185395,406356295]
    | 3 => ![440467756697,119740601946,19158185395,406356295]
    | 4 => ![440467756697,119740601946,19158185395,406356295]
    | 5 => ![1843888917456,110293415723,19128178433,446623669]
    | 7 => ![1866722787776,110293415723,19128178433,446623669]
    | 9 => ![1699532686505,110293415723,21258938283,477052140]
    | 10 => ![2017716274236,110293415723,19128178433,446623669]
    | 12 => ![1927040286505,111488577853,22289279483,421896295]
    | 13 => ![2259939302776,110293415723,19128178433,446623669]
    | 15 => ![1948521423636,110293415723,19128178433,446623669]
    | 16 => ![2219272286505,114529227537,22599163025,373703795]
    | 17 => ![2102101150816,110293415723,19128178433,446623669]
    | 18 => ![2429028286505,118055115406,26935332411,345014439]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213799, 119726616, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618809, 128920450, 128920450, 156591633, 107168382, 178204269, 178204269, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 2460184, 3680656, 2135853, 2135853, 2135853, 2135853, 3680656, 3680656, 3680656, 3680656, 5177509, 3177413, 3275009, 2464237, 2241602]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168383, 77669459, 123213798, 119726616, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 2441641, 3680656, 2120548, 2120548, 2229391, 2120548, 3680656, 3680656, 3680656, 3680656, 5152921, 3177413, 3275009, 2463089, 2241602]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 149549167, 107168382, 170189808, 170189808, 170189808, 170189808, 107168383, 107168383, 107168383, 107168383, 75065733, 123213798, 122239696, 155912106, 171017273],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 2577413, 3680656, 2233830, 2233830, 2233830, 2233830, 3680656, 3680656, 3680656, 3680656, 5332954, 3177413, 3204675, 2471496, 2222621]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 165071844, 107168382, 187854911, 187854911, 187854911, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2319023, 3680656, 2019342, 2019342, 2019342, 2229391, 3680656, 3680656, 3680656, 3680656, 4990328, 3177413, 3275009, 2455497, 2241602]⟩,
⟨51784,111487797850,11010113042,0,0,0,0,[127991470, 127991470, 127991470, 127991470, 127991470, 136472263, 136472263, 162694964, 136472263, 136472263, 160648181, 118540445, 182820698, 182820698, 182820698, 182820698, 118540445, 118540445, 118540445, 118540445, 78608803, 124402456, 123454721, 156599315, 171586042],[3043700, 3043700, 3043700, 3043700, 3043700, 2850646, 2850646, 2358589, 2850646, 2850646, 2392659, 3308207, 2080120, 2080120, 2080120, 2080120, 3308207, 3308207, 3308207, 3308207, 5087970, 3144146, 3170670, 2460056, 2215754]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920451, 139618809, 128920451, 128920451, 176888747, 107168382, 201302772, 201302772, 201302772, 201302772, 107168383, 107168383, 107168383, 107168383, 83793178, 123213798, 119726616, 157604871, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2151735, 3680656, 1856988, 1856988, 1856988, 1856988, 3680656, 3680656, 3680656, 3680656, 4762356, 3177413, 3275009, 2443318, 2241602]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 161696154, 107168382, 170456466, 184013311, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 2375215, 3680656, 2229391, 2065721, 2065721, 2065721, 3680656, 3680656, 3680656, 3680656, 5064839, 3177413, 3275009, 2458976, 2241602]⟩,
⟨48940,114528447534,10379798097,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 174904794, 119655124, 170456466, 199044996, 199044996, 199044996, 119655124, 119655124, 119655124, 119655124, 83159853, 127426558, 123820146, 157482032, 172316622],[2613168, 2613168, 2613168, 2613168, 2613168, 2525021, 2525021, 2320937, 2525021, 2525021, 2175687, 3277010, 2229391, 1884246, 1884246, 1884246, 3277010, 3277010, 3277010, 3277010, 4800007, 3059510, 3160443, 2445363, 2206934]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920450, 169188586, 107168382, 192539842, 192539842, 192539842, 192539842, 107168382, 107168382, 107168382, 107168382, 81335104, 123213798, 119726616, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2250496, 3680656, 1962782, 1962782, 1962782, 1962782, 3680656, 3680656, 3680656, 3680656, 4908488, 3177413, 3275009, 2451254, 2241602]⟩,
⟨50132,118054335403,9089974354,0,0,0,0,[161332863, 161332863, 161332863, 161332863, 161332863, 164341906, 164341906, 196607759, 164341906, 164341906, 185137791, 135252865, 202924354, 202924354, 210690341, 210690341, 135252865, 135252865, 135252865, 135252865, 86426470, 130394025, 128933557, 158115621, 172841012],[2381262, 2381262, 2381262, 2381262, 2381262, 2331174, 2331174, 1913670, 2331174, 2331174, 2052146, 2877413, 1837411, 1837411, 1773485, 1773485, 2877413, 2877413, 2877413, 2877413, 4605808, 2984067, 3017334, 2434816, 2200603]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587703, 125587704, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 158882589, 109948041, 180811421, 180811421, 180811421, 170456466, 109948041, 109948041, 109948041, 109948041, 78045184, 124151596, 120637872, 156489997, 170581532],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 2422049, 3584048, 2104377, 2104377, 2104377, 2229391, 3584048, 3584048, 3584048, 3584048, 5126941, 3151167, 3249506, 2461876, 2227881]⟩]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 116777637492918055 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 116777637492918055 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 116777637492918055 ≤ 119224311494370831 := by decide +kernel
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
  | none => ![1829373938792,110190055975,19080628362,458005483]
  | some i => match i.val with
    | 1 => ![440467767738,119951296980,19110635299,406356295]
    | 3 => ![440467767738,119951296980,19110635299,406356295]
    | 4 => ![440467767738,119951296980,19110635299,406356295]
    | 5 => ![1843888933432,110190055975,19080628362,458005483]
    | 7 => ![1866722803752,110262415742,19080628362,449416599]
    | 9 => ![1787398179272,110190055975,20178484362,467658339]
    | 10 => ![2017716290212,110285974210,19080628362,447390377]
    | 12 => ![1929839497546,111365956362,22218840149,437239159]
    | 13 => ![2434017950072,110279492694,19080628362,447390377]
    | 15 => ![1948521439612,110279492694,19080628362,447390377]
    | 16 => ![2289147097546,113608804372,21882017345,385641327]
    | 17 => ![2102101166792,110293415723,19128178062,445740664]
    | 18 => ![2471208697546,116405779809,26471244693,351262999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171801, 126171801, 139271728, 126171801, 126171801, 156591633, 107168383, 178204269, 178204269, 178204269, 170456466, 107168383, 107168382, 107168382, 107168382, 77313856, 123213798, 119726616, 150042722, 162860960],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 2460184, 3680656, 2135853, 2135853, 2135853, 2229391, 3680656, 3680656, 3680656, 3680656, 5177509, 3177413, 3275009, 2569197, 2355825]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 157705592, 107168382, 179471976, 179471976, 179471976, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 123213798, 119726616, 150111694, 162860960],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 2441641, 3680656, 2120548, 2120548, 2120548, 2120548, 3680656, 3680656, 3680656, 3680656, 5152921, 3177413, 3275009, 2568049, 2355825]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 153835725, 107168382, 175067993, 170456466, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 123213798, 121021257, 149872086, 164080800],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 2506059, 3680656, 2173717, 2229391, 2173717, 2173717, 3680656, 3680656, 3680656, 3680656, 5238339, 3177413, 3238776, 2572037, 2335520]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 165071844, 107168382, 170456466, 187854911, 170456466, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 123213798, 119726616, 150567785, 162860960],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2319023, 3680656, 2229391, 2019342, 2229391, 2019342, 3680656, 3680656, 3680656, 3680656, 4990328, 3177413, 3275009, 2560457, 2355825]⟩,
⟨51784,111365176359,11037472508,0,0,0,0,[128177390, 128177390, 128177390, 128177390, 128177390, 131749486, 131749486, 157616348, 131749486, 131749486, 160784741, 118458168, 182976106, 182976106, 182976106, 182976106, 118458168, 118458168, 118458168, 118458168, 78652396, 124383299, 123427748, 150302344, 164731073],[3038497, 3038497, 3038497, 3038497, 3038497, 2954314, 2954314, 2443127, 2954314, 2954314, 2390386, 3310509, 2078243, 2078243, 2078243, 2078243, 3310509, 3310509, 3310509, 3310509, 5084956, 3144682, 3171425, 2564875, 2324696]⟩,
⟨46746,110278712691,8756453466,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128734715, 128734715, 139271728, 128734715, 128734715, 185381220, 107168382, 201302772, 201302772, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 86504178, 123213798, 119726616, 151825266, 162860960],[2789196, 2789196, 2789196, 2789196, 2789196, 3022899, 3022899, 2789196, 3022899, 3022899, 2049207, 3680656, 1856988, 1856988, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 4601188, 3177413, 3275009, 2539525, 2355825]⟩,
⟨49416,110278712691,10639321345,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128734715, 128734715, 139271728, 128734715, 128734715, 161696154, 107168382, 184013311, 184013311, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 123213798, 119726616, 150358775, 162860960],[3005487, 3005487, 3005487, 3005487, 3005487, 3022899, 3022899, 2789196, 3022899, 3022899, 2375215, 3680656, 2065721, 2065721, 2065721, 2065721, 3680656, 3680656, 3680656, 3680656, 5064839, 3177413, 3275009, 2563936, 2355825]⟩,
⟨48940,113608024369,10571256255,0,0,0,0,[152042150, 152042150, 152042150, 152042150, 152042150, 147850977, 147850977, 159722223, 147850977, 147850977, 170456466, 117246505, 202924354, 202924354, 202924354, 170456466, 117246505, 117246505, 117246505, 117246505, 84248046, 126613942, 123030528, 151387669, 165629342],[2535915, 2535915, 2535915, 2535915, 2535915, 2605680, 2605680, 2408073, 2605680, 2605680, 2229391, 3344420, 1837411, 1837411, 1837411, 2229391, 3344420, 3344420, 3344420, 3344420, 4735314, 3082253, 3182542, 2546809, 2309743]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 169188586, 107339426, 192539842, 192539842, 170456466, 192539842, 107339426, 107339426, 107339426, 107339426, 81335104, 123271505, 119782689, 150822678, 162913793],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 2250496, 3674711, 1962782, 1962782, 2229391, 1962782, 3674711, 3674711, 3674711, 3674711, 4908488, 3175798, 3273440, 2556214, 2354946]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 187195569, 133754586, 213032133, 213032133, 170456466, 213032133, 133754586, 133754586, 133754586, 133754586, 87083362, 129317188, 128442376, 151937604, 166084496],[2334627, 2334627, 2334627, 2334627, 2334627, 2373394, 2373394, 1954566, 2373394, 2373394, 2027302, 2910301, 1754209, 1754209, 2229391, 1754209, 2910301, 2910301, 2910301, 2910301, 4567793, 3007705, 3031080, 2537655, 2302167]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171801, 155883520, 107168382, 170456466, 177398422, 170456466, 177398422, 107168383, 107168383, 107168383, 107168383, 77087810, 123213799, 119726616, 149998878, 162860960],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 2471971, 3680656, 2229391, 2145582, 2229391, 2145582, 3680656, 3680656, 3680656, 3680656, 5193138, 3177413, 3275009, 2569927, 2355825]⟩]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 113683300093278448 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 113683300093278448 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 113683300093278448 ≤ 116058143363889860 := by decide +kernel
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
  | none => ![1740232689328,110284721770,19080628337,496114447]
  | some i => match i.val with
    | 1 => ![440467756696,119951296980,19110635299,406356226]
    | 3 => ![440467756696,119951296980,19110635299,406356226]
    | 4 => ![440467756696,119951296980,19110635299,406356226]
    | 5 => ![1843888899568,110284721770,19080628337,472277271]
    | 7 => ![1866722769888,110284721770,19080628337,467027014]
    | 9 => ![1863974640828,110284721770,19262157437,467658339]
    | 10 => ![2017716256348,110451410014,19080628337,467027014]
    | 12 => ![1930870832977,111450117930,22206383051,452274775]
    | 13 => ![2336515449248,110284721770,19080628337,467027014]
    | 15 => ![1948521405748,110284721770,19080628337,467027014]
    | 16 => ![2292452432977,113663532909,21849288065,389212485]
    | 17 => ![2102101132928,110293415723,19128178037,465377301]
    | 18 => ![2486280832977,115816428288,26305435275,359675319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 154348225, 169722927],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,110283941767,12905731940,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139271728, 122726252, 122726252, 152855847, 107168382, 173952873, 173952873, 173952873, 170456466, 107168383, 107168383, 107168383, 107168383, 76121304, 123213799, 119726616, 156116843, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3191058, 3191058, 2789196, 3191058, 3191058, 2522370, 3680656, 2187180, 2187180, 2187180, 2229391, 3680656, 3680656, 3680656, 3680656, 5259967, 3177413, 3275009, 2468087, 2241602]⟩,
⟨49888,110283941767,10804653884,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 123993959, 123993959, 139271728, 123993959, 123993959, 153969806, 107168382, 170456466, 175220580, 175220580, 175220580, 107168382, 107168382, 107168382, 107168382, 76476907, 123213798, 119726616, 156185815, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3155579, 3155579, 2789196, 3155579, 3155579, 2503827, 3680656, 2229391, 2171875, 2171875, 2171875, 3680656, 3680656, 3680656, 3680656, 5235379, 3177413, 3275009, 2466939, 2241602]⟩,
⟨53272,110283941767,13923015806,0,0,0,0,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140596761, 123841372, 123841372, 153835725, 107168383, 170456466, 175067993, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 123213799, 119940683, 156177514, 169924626],[3160930, 3160930, 3160930, 3160930, 3160930, 3159849, 3159849, 2760111, 3159849, 3159849, 2506059, 3680656, 2229391, 2173717, 2173717, 2173717, 3680656, 3680656, 3680656, 3680656, 5238339, 3177413, 3269018, 2467078, 2238244]⟩,
⟨58946,110450630011,16446549679,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920450, 161336058, 107168382, 183603515, 170456466, 170456466, 183603515, 107168382, 107168382, 107168382, 107168382, 78828390, 123213799, 119726616, 156641906, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2381209, 3680656, 2070669, 2229391, 2229391, 2070669, 3680656, 3680656, 3680656, 3680656, 5072787, 3177413, 3275009, 2459347, 2241602]⟩,
⟨51784,111449337927,11018694270,0,0,0,0,[128245895, 128245895, 128245895, 128245895, 128245895, 127555352, 127555352, 152598764, 127555352, 127555352, 157099273, 118413299, 178781972, 178781972, 170456466, 170456466, 118413299, 118413299, 118413299, 118413299, 77475907, 124372852, 123413039, 156379580, 171404178],[3036579, 3036579, 3036579, 3036579, 3036579, 3055906, 3055906, 2526649, 3055906, 3055906, 2451734, 3311765, 2128879, 2128879, 2229391, 2229391, 3311765, 3311765, 3311765, 3311765, 5166304, 3144975, 3171837, 2463714, 2217950]⟩,
⟨46746,110283941767,8755326128,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 124143804, 124143804, 139271728, 124143804, 124143804, 176888747, 107168382, 201302772, 201302772, 170456466, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 123213798, 119726616, 157604871, 169722927],[2789196, 2789196, 2789196, 2789196, 2789196, 3151385, 3151385, 2789196, 3151385, 3151385, 2151735, 3680656, 1856988, 1856988, 2229391, 1856988, 3680656, 3680656, 3680656, 3680656, 4762356, 3177413, 3275009, 2443318, 2241602]⟩,
⟨49416,110283941767,10638195006,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 124143804, 124143804, 139271728, 124143804, 124143804, 157960367, 107168382, 179761915, 170456466, 179761915, 170456466, 107168383, 107168382, 107168382, 107168382, 77750789, 123213799, 119726616, 156432896, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3151385, 3151385, 2789196, 3151385, 3151385, 2437400, 3680656, 2117048, 2229391, 2117048, 2229391, 3680656, 3680656, 3680656, 3680656, 5147297, 3177413, 3275009, 2462827, 2241602]⟩,
⟨48940,113662752906,10559872117,0,0,0,0,[152261674, 152261674, 152261674, 152261674, 152261674, 147629834, 147629834, 159483324, 147629834, 147629834, 174739119, 117128774, 198856454, 198856454, 170456466, 198856454, 117128774, 117128774, 117128774, 117128774, 83106966, 126574222, 122991932, 157471774, 172308132],[2532260, 2532260, 2532260, 2532260, 2532260, 2609362, 2609362, 2412049, 2609362, 2609362, 2177687, 3347715, 1886522, 1886522, 2229391, 1886522, 3347715, 3347715, 3347715, 3347715, 4803151, 3083365, 3183623, 2445533, 2207036]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 124392940, 124392940, 139618808, 124392940, 124392940, 165452799, 107339426, 188288445, 170456466, 188288445, 170456466, 107339426, 107339426, 107339426, 107339426, 80142552, 123222445, 119782689, 156896799, 169775760],[2781577, 2781577, 2781577, 2781577, 2781577, 3144412, 3144412, 2781577, 3144412, 3144412, 2312682, 3674711, 2014108, 2229391, 2014108, 2229391, 3674711, 3674711, 3674711, 3674711, 4981920, 3177171, 3273440, 2455104, 2240722]⟩,
⟨50132,115815648285,9578250843,0,0,0,0,[165135500, 165135500, 165135500, 165135500, 165135500, 158390900, 158390900, 189488370, 158390900, 158390900, 184195082, 133158093, 209617521, 209617521, 170456466, 209617521, 133158093, 133158093, 133158093, 133158093, 86125535, 128715401, 128246827, 158057252, 172792703],[2317964, 2317964, 2317964, 2317964, 2317964, 2430234, 2430234, 1999622, 2430234, 2430234, 2063527, 2923394, 1782316, 1782316, 2229391, 1782316, 2923394, 2923394, 2923394, 2923394, 4623698, 3023439, 3036553, 2435788, 2201186]⟩,
⟨45067,110283941767,10752507906,0,0,0,0,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139271728, 116971401, 116971401, 147798945, 107168382, 168198022, 168198022, 168198022, 168198022, 107168382, 107168382, 107168382, 107168382, 74507021, 123213798, 119726616, 155803739, 169722927],[3390950, 3390950, 3390950, 3390950, 3390950, 3352120, 3352120, 2789196, 3352120, 3352120, 2606547, 3680656, 2266985, 2266985, 2266985, 2266985, 3680656, 3680656, 3680656, 3680656, 5374241, 3177413, 3275009, 2473299, 2241602]⟩]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 115523094693070769 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 115523094693070769 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 115523094693070769 ≤ 117869336954665711 := by decide +kernel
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
  | none => ![1829374057149,110190055975,19080627810,458005483]
  | some i => match i.val with
    | 1 => ![440467522994,119951296980,19110635299,406356295]
    | 3 => ![440467522994,119951296980,19110635299,406356295]
    | 4 => ![440467522994,119951296980,19110635299,406356295]
    | 5 => ![1843889051789,110190055975,19080627810,458005483]
    | 7 => ![1866722922109,110262415742,19080627810,449416599]
    | 9 => ![1787398297629,110190055975,20178483810,467659124]
    | 10 => ![2017716408569,110285974210,19080627810,447390377]
    | 12 => ![1929839252803,111365956362,22218869965,437239159]
    | 13 => ![2096875503049,110279492694,19080627810,447390377]
    | 15 => ![1948521557969,110279492694,19080627810,447390377]
    | 16 => ![2257726452803,113786675054,22193171325,380462067]
    | 17 => ![2102101285149,110293415723,19128178410,445740762]
    | 18 => ![2471208452803,116405779809,26471274509,351262999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 127199362, 123599381, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199362, 123599381, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 127199362, 123599381, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 156591633, 107168382, 170456466, 178204269, 170456466, 178204269, 107168382, 107168383, 107168383, 107168383, 77313856, 127199362, 123599381, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 2460184, 3680656, 2229391, 2135853, 2229391, 2135853, 3680656, 3680656, 3680656, 3680656, 5177509, 3065869, 3166622, 2376940, 2169350]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 157705592, 107168382, 179471976, 179471976, 170456466, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 127199362, 123599381, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 2441641, 3680656, 2120548, 2120548, 2229391, 2120548, 3680656, 3680656, 3680656, 3680656, 5152921, 3065869, 3166622, 2375792, 2169350]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 153835725, 107168382, 175067993, 175067993, 175067993, 175067993, 107168383, 107168383, 107168383, 107168383, 76434105, 127199362, 124894022, 161421846, 176649550],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 2506059, 3680656, 2173717, 2173717, 2173717, 2173717, 3680656, 3680656, 3680656, 3680656, 5238339, 3065869, 3130389, 2379781, 2154623]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 165071844, 107168382, 187854911, 187854911, 170456466, 187854911, 107168382, 107168382, 107168382, 107168382, 80020942, 127199362, 123599381, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2319023, 3680656, 2019342, 2019342, 2229391, 2019342, 3680656, 3680656, 3680656, 3680656, 4990328, 3065869, 3166622, 2368200, 2169350]⟩,
⟨51784,111365176359,11037472508,0,0,0,0,[128177390, 128177390, 128177390, 128177390, 128177390, 131749486, 131749486, 157616348, 131749486, 131749486, 160784741, 118458168, 182976106, 182976106, 182976106, 182976106, 118458168, 118458168, 118458168, 118458168, 78652396, 128852860, 127300513, 161852103, 177299823],[3038497, 3038497, 3038497, 3038497, 3038497, 2954314, 2954314, 2443127, 2954314, 2954314, 2390386, 3310509, 2078243, 2078243, 2078243, 2078243, 3310509, 3310509, 3310509, 3310509, 5084956, 3019592, 3063038, 2372619, 2146772]⟩,
⟨46746,110278712691,8756453466,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128734715, 128734715, 139271728, 128734715, 128734715, 168933651, 107168382, 170456466, 192249721, 192249721, 170456466, 107168382, 107168382, 107168382, 107168382, 81253722, 127199362, 123599381, 162356653, 175429710],[2789196, 2789196, 2789196, 2789196, 2789196, 3022899, 3022899, 2789196, 3022899, 3022899, 2254740, 3680656, 2229391, 1966284, 1966284, 2229391, 3680656, 3680656, 3680656, 3680656, 4913326, 3065869, 3166622, 2364220, 2169350]⟩,
⟨49416,110278712691,10639321345,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128734715, 128734715, 139271728, 128734715, 128734715, 161696154, 107168382, 184013311, 170456466, 184013311, 184013311, 107168382, 107168382, 107168382, 107168382, 78943341, 127199362, 123599381, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3022899, 3022899, 2789196, 3022899, 3022899, 2375215, 3680656, 2065721, 2229391, 2065721, 2065721, 3680656, 3680656, 3680656, 3680656, 5064839, 3065869, 3166622, 2371679, 2169350]⟩,
⟨48940,113785895051,10534257194,0,0,0,0,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 176780795, 118365727, 201179920, 201179920, 201179920, 201179920, 118365727, 118365727, 118365727, 118365727, 83758718, 130977107, 127270208, 162842519, 178119541],[2570653, 2570653, 2570653, 2570653, 2570653, 2570685, 2570685, 2370268, 2570685, 2570685, 2153039, 3313097, 1858471, 1858471, 1858471, 1858471, 3313097, 3313097, 3313097, 3313097, 4764405, 2971268, 3063886, 2356132, 2136876]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 169188586, 107339426, 192539842, 170456466, 192539842, 170456466, 107339426, 107339426, 107339426, 107339426, 81335104, 127257069, 123655454, 162372438, 175482544],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 2250496, 3674711, 1962782, 2229391, 1962782, 2229391, 3674711, 3674711, 3674711, 3674711, 4908488, 3064254, 3165052, 2363957, 2168712]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 187195569, 133754586, 170456466, 213032133, 213032133, 213032133, 133754586, 133754586, 133754586, 133754586, 87083362, 133150943, 132315141, 163487363, 178653246],[2334627, 2334627, 2334627, 2334627, 2334627, 2373394, 2373394, 1954566, 2373394, 2373394, 2027302, 2910301, 2229391, 1754209, 1754209, 1754209, 2910301, 2910301, 2910301, 2910301, 4567793, 2923551, 2941898, 2345398, 2130433]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171802, 155883520, 107168382, 170456466, 170456466, 177398422, 170456466, 107168383, 107168382, 107168382, 107168382, 77087810, 127199362, 123599381, 161548638, 175429710],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 2471971, 3680656, 2229391, 2229391, 2145582, 2229391, 3680656, 3680656, 3680656, 3680656, 5193138, 3065869, 3166622, 2377670, 2169350]⟩]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 117719326542200964 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 117719326542200964 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 117719326542200964 ≤ 120094169812812376 := by decide +kernel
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
  | none => ![1890848801253,111476029485,19927630687,428423835]
  | some i => match i.val with
    | 1 => ![440467767738,119951296980,19110635299,406356295]
    | 3 => ![440467767738,119951296980,19110635299,406356295]
    | 4 => ![440467767738,119951296980,19110635299,406356295]
    | 5 => ![1843888933433,110285548634,19080628361,447746924]
    | 7 => ![1866722803753,110285548634,19080628361,447746924]
    | 9 => ![1699532697547,110285548634,20297370981,477052087]
    | 10 => ![2017716290213,110285974210,19080628361,447746924]
    | 12 => ![1899943497547,112614438817,22580391349,426783551]
    | 13 => ![2434017950073,110285548634,19080628361,447746924]
    | 15 => ![1948521439613,110285548634,19080628361,447746924]
    | 16 => ![2302684297547,113540725133,21747967377,387872723]
    | 17 => ![2102101166793,110293415723,19128178061,445740659]
    | 18 => ![2429028297547,118055115406,26935315701,345014439]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,110284768631,12905548513,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128908255, 128908255, 139271728, 128908255, 128908255, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767891, 101767891, 101767891, 101767891, 74722124, 115463911, 112196064, 150042722, 162860960],[3198267, 3198267, 3198267, 3198267, 3198267, 3018042, 3018042, 2789196, 3018042, 3018042, 3011200, 3884618, 2620108, 2620108, 2620108, 2620108, 3884618, 3884618, 3884618, 3884618, 5357125, 3394310, 3505918, 2569197, 2355825]⟩,
⟨49888,110284768631,10804474745,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128908255, 128908255, 139271728, 128908255, 128908255, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767891, 101767891, 101767891, 75077727, 115463910, 112196064, 150111694, 162860960],[3155822, 3155822, 3155822, 3155822, 3155822, 3018042, 3018042, 2789196, 3018042, 3018042, 2986748, 3884618, 2599006, 2599006, 2599006, 2599006, 3884618, 3884618, 3884618, 3884618, 5332125, 3394310, 3505918, 2568049, 2355825]⟩,
⟨53272,110284768631,13922841493,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 122115492, 101767891, 138969762, 138969762, 138969762, 138969762, 101767891, 101767891, 101767891, 101767891, 72474001, 115463910, 113631313, 149606679, 164155306],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 3208152, 3884618, 2795824, 2795824, 2795824, 2795824, 3884618, 3884618, 3884618, 3884618, 5536010, 3394310, 3456035, 2576455, 2334280]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 115463910, 112196064, 150567785, 162860960],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2825054, 3884618, 2459465, 2459465, 2459465, 2459465, 3884618, 3884618, 3884618, 3884618, 5169532, 3394310, 3505918, 2560457, 2355825]⟩,
⟨51784,112613658814,10758909477,0,0,0,0,[126191750, 126191750, 126191750, 126191750, 126191750, 134967901, 134967901, 161466646, 134967901, 134967901, 131892594, 114358221, 150096290, 150096290, 150096290, 150096290, 114358221, 114358221, 114358221, 114358221, 75595085, 117780127, 116323554, 150212040, 164656333],[3094069, 3094069, 3094069, 3094069, 3094069, 2883668, 2883668, 2379035, 2883668, 2883668, 2951173, 3430772, 2568305, 2568305, 2568305, 2568305, 3430772, 3430772, 3430772, 3430772, 5296352, 3329486, 3370251, 2566378, 2325940]⟩,
⟨46746,110284768631,8755147864,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128908255, 128908255, 139271728, 128908255, 128908255, 157947545, 101767891, 179747323, 179747323, 170456466, 179747323, 101767891, 101767891, 101767891, 101767891, 83912446, 115463910, 112196064, 151825266, 162860960],[2789196, 2789196, 2789196, 2789196, 2789196, 3018042, 3018042, 2789196, 3018042, 3018042, 2437614, 3884618, 2117224, 2117224, 2229391, 2117224, 3884618, 3884618, 3884618, 3884618, 4755266, 3394310, 3505918, 2539525, 2355825]⟩,
⟨49416,110284768631,10638016901,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128908255, 128908255, 139271728, 128908255, 128908255, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767891, 101767890, 101767891, 76351609, 115463910, 112196064, 150358775, 162860960],[3005487, 3005487, 3005487, 3005487, 3005487, 3018042, 3018042, 2789196, 3018042, 3018042, 2899152, 3884618, 2523412, 2523412, 2523412, 2523412, 3884618, 3884618, 3884618, 3884618, 5244043, 3394310, 3505918, 2563936, 2355825]⟩,
⟨48940,113539945130,10585417487,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 151540392, 111363819, 172455861, 172455861, 172455861, 172455861, 111363819, 111363819, 111363819, 111363819, 81867130, 118701372, 115341899, 151428559, 165663185],[2520948, 2520948, 2520948, 2520948, 2520948, 2620757, 2620757, 2424360, 2620757, 2620757, 2544267, 3534843, 2205253, 2205253, 2205253, 2205253, 3534843, 3534843, 3534843, 3534843, 4876859, 3303703, 3397725, 2546128, 2309180]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 115471735, 112252137, 150822678, 162913793],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 2734688, 3877391, 2381480, 2381480, 2381480, 2381480, 3877391, 3877391, 3877391, 3877391, 5078665, 3394091, 3503969, 2556214, 2354946]⟩,
⟨50132,118054335403,9089974354,0,0,0,0,[161332863, 161332863, 161332863, 161332863, 161332863, 164341906, 164341906, 196607759, 164341906, 164341906, 157704116, 129463028, 179470296, 170456466, 179470296, 179470296, 129463028, 129463028, 129463028, 129463028, 83834738, 123191194, 121459078, 151810194, 165979045],[2381262, 2381262, 2381262, 2381262, 2381262, 2331174, 2331174, 1913670, 2331174, 2331174, 2441666, 3004503, 2120569, 2229391, 2120569, 2120569, 3004503, 3004503, 3004503, 3004503, 4759885, 3178046, 3226523, 2539776, 2303922]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587704, 125587704, 125587703, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 131448915, 104718593, 149591375, 149591375, 149591375, 149591375, 104718593, 104718593, 104718593, 104718593, 75453452, 116459414, 113163393, 150184569, 163772399],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 2960912, 3765799, 2576710, 2576710, 2576710, 2576710, 3765799, 3765799, 3765799, 3765799, 5306145, 3366449, 3472298, 2566836, 2340654]⟩]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 112880255784519243 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 112880255784519243 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 112880255784519243 ≤ 115326929785972019 := by decide +kernel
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
  | none => ![1890848801254,111476029485,19927630687,428423835]
  | some i => match i.val with
    | 1 => ![440467767739,119740601946,19158185395,406357017]
    | 3 => ![440467767739,119740601946,19158185395,406357017]
    | 4 => ![440467767739,119740601946,19158185395,406357017]
    | 5 => ![1843888933434,110293415723,19128178458,446623832]
    | 7 => ![1866722803754,110293415723,19128178458,446623832]
    | 9 => ![1699532697548,110293415723,21258922390,477051478]
    | 10 => ![2017716290214,110293415723,19128178458,446623832]
    | 12 => ![1899614697548,112633896908,22620958650,426842899]
    | 13 => ![2433961007754,110293415723,19128178458,446623832]
    | 15 => ![1948521439614,110293415723,19128178458,446623832]
    | 16 => ![2312832297548,113058729438,21673013958,389525291]
    | 17 => ![2102101166794,110293415723,19128178458,446623832]
    | 18 => ![2448792297548,117282299314,26717889122,342311219]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3383103, 4150265, 2951980, 2951980, 2951980, 2951980, 4150265, 4150265, 4150265, 4150265, 5679988, 3817419, 3941025, 2569197, 2355825]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985281, 123985280, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 103358207, 100432974, 150111694, 162860960],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 3351927, 4150265, 2924153, 2924153, 2924153, 2924153, 4150265, 4150265, 4150265, 4150265, 5651692, 3817419, 3941025, 2568049, 2355825]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 103949432, 102946055, 149606679, 164155306],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5874972, 3792531, 3834835, 2576455, 2334280]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481128, 95481129, 95481129, 73371664, 103358207, 100432974, 150567785, 162860960],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3145767, 4150265, 2740142, 2740142, 2740142, 2740142, 4150265, 4150265, 4150265, 4150265, 5464582, 3817419, 3941025, 2560457, 2355825]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 107597417, 104552207, 150211047, 164655511],[3094680, 3094680, 3094680, 3094680, 3094680, 2884069, 2884069, 2379399, 2884069, 2884069, 3307018, 3792967, 2884069, 2884069, 2884069, 2884069, 3792967, 3792967, 3792967, 3792967, 5610933, 3665745, 3771582, 2566395, 2325954]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 103358207, 100432974, 151825094, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2671114, 4150265, 2326615, 2326615, 2326615, 2326615, 4150265, 4150265, 4150265, 4150265, 5001870, 3817419, 3941025, 2539528, 2355825]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 103358207, 100432974, 150358775, 162860960],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 3240242, 4150265, 2824467, 2824467, 2824467, 2824467, 4150265, 4150265, 4150265, 4150265, 5550328, 3817419, 3941025, 2563936, 2355825]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 138741853, 104635214, 157890879, 157890879, 157890879, 157890879, 104635214, 104635214, 104635214, 104635214, 77967625, 106446600, 103433960, 151459212, 165688555],[2509728, 2509728, 2509728, 2509728, 2509728, 2631923, 2631923, 2433507, 2631923, 2631923, 2800827, 3768697, 2438557, 2438557, 2438557, 2438557, 3768697, 3768697, 3768697, 3768697, 5132304, 3705742, 3814218, 2545618, 2308758]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 103358207, 100432974, 150822678, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 3030551, 4150265, 2637304, 2637304, 2637304, 2637304, 4150265, 4150265, 4150265, 4150265, 5360013, 3817419, 3941025, 2556214, 2355825]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 112569420, 109383493, 151869893, 166028455],[2359411, 2359411, 2359411, 2359411, 2359411, 2312909, 2312909, 1932832, 2312909, 2312909, 2655232, 3396402, 2312909, 2312909, 2312909, 2312909, 3396402, 3396402, 3396402, 3396402, 4985900, 3492942, 3603669, 2538782, 2303100]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 104296004, 101344230, 150184569, 163719565],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 4032811, 2894751, 2894751, 2894751, 2894751, 4032811, 4032811, 4032811, 4032811, 5621795, 3780486, 3902520, 2566836, 2341533]⟩]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 110681628794497143 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 110681628794497143 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 110681628794497143 ≤ 113128302795949919 := by decide +kernel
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
  | none => ![1890849116337,111476029485,19927630687,428423835]
  | some i => match i.val with
    | 1 => ![440467756698,119740601946,19158185395,406356295]
    | 3 => ![440467756698,119740601946,19158185395,406356295]
    | 4 => ![440467756698,119740601946,19158185395,406356295]
    | 5 => ![1843888917457,110293415723,19128178433,446623550]
    | 7 => ![1866722787777,110293415723,19128178433,446623550]
    | 9 => ![1699532686506,110293415723,20297387661,477051478]
    | 10 => ![2017716274237,110293415723,19128178433,446623550]
    | 12 => ![1899614686506,112633896908,22620955149,426842899]
    | 13 => ![2433960991777,110293415723,19128178433,446623550]
    | 15 => ![1948521423637,110293415723,19128178433,446623550]
    | 16 => ![2305229966077,113540538067,21747967011,387872723]
    | 17 => ![2102101150817,110293415723,19128178433,446623550]
    | 18 => ![2448792286506,117282299314,26717889227,342311219]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103936882, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3383103, 4150265, 2951980, 2951980, 2951980, 2951980, 4150265, 4150265, 4150265, 4150265, 5679988, 3792967, 3792967, 2464237, 2241602]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 103936882, 103936882, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 3351927, 4150265, 2924153, 2924153, 2924153, 2924153, 4150265, 4150265, 4150265, 4150265, 5651692, 3792967, 3792967, 2463089, 2241602]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 103936882, 105316058, 155912106, 171017273],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5874972, 3792967, 3745034, 2471496, 2222621]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481129, 95481129, 95481129, 73371664, 103936882, 103936882, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3145767, 4150265, 2740142, 2740142, 2740142, 2740142, 4150265, 4150265, 4150265, 4150265, 5464582, 3792967, 3792967, 2455497, 2241602]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 108410833, 108056114, 156516474, 171517478],[3094680, 3094680, 3094680, 3094680, 3094680, 2884069, 2884069, 2379399, 2884069, 2884069, 3307018, 3792967, 2884069, 2884069, 2884069, 2884069, 3792967, 3792967, 3792967, 3792967, 5610933, 3637474, 3649803, 2461435, 2216582]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 103936882, 103936882, 158130521, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2671114, 4150265, 2326615, 2326615, 2326615, 2326615, 4150265, 4150265, 4150265, 4150265, 5001870, 3792967, 3792967, 2434568, 2241602]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618808, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 103936882, 103936882, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 3240242, 4150265, 2824467, 2824467, 2824467, 2824467, 4150265, 4150265, 4150265, 4150265, 5550328, 3792967, 3792967, 2458976, 2241602]⟩,
⟨48940,113539758064,10585456399,0,0,0,0,[153110343, 153110343, 153110343, 153110343, 153110343, 146945236, 146945236, 158743758, 146945236, 146945236, 138370971, 104906014, 157468808, 157468808, 157468808, 157468808, 104906014, 104906014, 104906014, 104906014, 77849230, 110143924, 107026643, 157741676, 172531516],[2518133, 2518133, 2518133, 2518133, 2518133, 2620757, 2620757, 2424360, 2620757, 2620757, 2808968, 3759285, 2445583, 2445583, 2445583, 2445583, 3759285, 3759285, 3759285, 3759285, 5140490, 3577240, 3685582, 2441041, 2204339]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920451, 139618808, 128920451, 128920451, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 103936882, 103936882, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 3030551, 4150265, 2637304, 2637304, 2637304, 2637304, 4150265, 4150265, 4150265, 4150265, 5360013, 3792967, 3792967, 2451254, 2241602]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 116175383, 112887400, 158175320, 172890422],[2359411, 2359411, 2359411, 2359411, 2359411, 2312909, 2312909, 1932832, 2312909, 2312909, 2655232, 3396402, 2312909, 2312909, 2312909, 2312909, 3396402, 3396402, 3396402, 3396402, 4985900, 3374398, 3481890, 2433822, 2200006]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587704, 125587703, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 106197509, 104848138, 156489997, 170581532],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 4032811, 2894751, 2894751, 2894751, 2894751, 4032811, 4032811, 4032811, 4032811, 5621795, 3714399, 3761296, 2461876, 2227881]⟩]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 112769197810672950 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 112769197810672950 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 112769197810672950 ≤ 115215871812125726 := by decide +kernel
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
  | none => ![1829373922814,110190055975,19080628337,458005483]
  | some i => match i.val with
    | 1 => ![440467756695,120827895655,19110635299,406356295]
    | 3 => ![440467756695,120827895655,19110635299,406356295]
    | 4 => ![440467756695,120827895655,19110635299,406356295]
    | 5 => ![1843888917454,110190055975,19080628337,458005483]
    | 7 => ![1866722787774,110262415742,19080628337,449416599]
    | 9 => ![1787398494354,110190055975,20178484337,467658907]
    | 10 => ![2017716274234,110285974210,19080628337,447746924]
    | 12 => ![1902885886503,112491568088,22544825403,442100663]
    | 13 => ![2266671076814,110276488252,19080628337,447746924]
    | 15 => ![1948521423634,110276488252,19080628337,447746924]
    | 16 => ![2257726497734,113988472210,22193160569,380462067]
    | 17 => ![2102101150814,110293415723,19128178037,445740659]
    | 18 => ![2419437486503,118430132130,27040850171,358344059]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 115463910, 112196064, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 3011200, 3884618, 2620108, 2620108, 2620108, 2620108, 3884618, 3884618, 3884618, 3884618, 5357125, 3394310, 3505918, 2464237, 2241602]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 115463910, 112196064, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 2986748, 3884618, 2599006, 2599006, 2599006, 2599006, 3884618, 3884618, 3884618, 3884618, 5332125, 3394310, 3505918, 2463089, 2241602]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767891, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 115463910, 113490706, 156177514, 170942767],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 3088183, 3884618, 2688745, 2688745, 2688745, 2688745, 3884618, 3884618, 3884618, 3884618, 5427127, 3394310, 3460922, 2467078, 2223520]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 115463910, 112196064, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2825054, 3884618, 2459465, 2459465, 2459465, 2459465, 3884618, 3884618, 3884618, 3884618, 5169532, 3394310, 3505918, 2455497, 2241602]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 117752897, 116281594, 156526355, 171525656],[3088600, 3088600, 3088600, 3088600, 3088600, 2987162, 2987162, 2472927, 2987162, 2987162, 2948022, 3435220, 2565586, 2565586, 2565586, 2565586, 3435220, 3435220, 3435220, 3435220, 5293184, 3330248, 3371425, 2461271, 2216483]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 149783485, 101767890, 170456466, 170456466, 170456466, 170456466, 101767890, 101767890, 101767890, 101767890, 81306284, 115463910, 112196064, 157625205, 169722927],[2789196, 2789196, 2789196, 2789196, 2789196, 3025308, 3025308, 2789196, 3025308, 3025308, 2573512, 3884618, 2229391, 2229391, 2229391, 2229391, 3884618, 3884618, 3884618, 3884618, 4910201, 3394310, 3505918, 2442979, 2241602]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 115463910, 112196064, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3025308, 3025308, 2789196, 3025308, 3025308, 2899152, 3884618, 2523412, 2523412, 2523412, 2523412, 3884618, 3884618, 3884618, 3884618, 5244043, 3394310, 3505918, 2458976, 2241602]⟩,
⟨48940,113987692207,10492281162,0,0,0,0,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 149347120, 112965235, 169959875, 169959875, 169959875, 169959875, 112965235, 112965235, 112965235, 112965235, 81166986, 119241655, 115866891, 157598187, 172412757],[2570653, 2570653, 2570653, 2570653, 2570653, 2570685, 2570685, 2370268, 2570685, 2570685, 2580776, 3479185, 2237658, 2237658, 2237658, 2237658, 3479185, 3479185, 3479185, 3479185, 4918483, 3288582, 3383032, 2443429, 2205773]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 115521617, 112252137, 157128105, 169775760],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 2734688, 3877391, 2381480, 2381480, 2381480, 2381480, 3877391, 3877391, 3877391, 3877391, 5078665, 3392695, 3503969, 2451254, 2240722]⟩,
⟨50132,118429352127,9008180053,0,0,0,0,[160695859, 160695859, 160695859, 160695859, 160695859, 158931257, 158931257, 190134817, 158931257, 158931257, 157236230, 130402978, 178937833, 170456466, 170456466, 178937833, 130402978, 130402978, 130402978, 130402978, 83685377, 123659143, 121583510, 158086651, 172817035],[2391866, 2391866, 2391866, 2391866, 2391866, 2421239, 2421239, 1991817, 2421239, 2421239, 2449454, 2983871, 2126997, 2229391, 2229391, 2126997, 2983871, 2983871, 2983871, 2983871, 4768765, 3164949, 3223040, 2435298, 2200892]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171801, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767890, 101767890, 101767890, 101767890, 74496078, 115463910, 112196064, 156304305, 169722927],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 3030871, 3884618, 2637590, 2637590, 2637590, 2637590, 3884618, 3884618, 3884618, 3884618, 5375111, 3394310, 3505918, 2464967, 2241602]⟩]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 113951638734781522 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 113951638734781522 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 113951638734781522 ≤ 116326482005392934 := by decide +kernel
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
  | none => ![1829373938793,110190055975,19080628361,458005483]
  | some i => match i.val with
    | 1 => ![440467767738,119951296980,19110635299,406356295]
    | 3 => ![440467767738,119951296980,19110635299,406356295]
    | 4 => ![440467767738,119951296980,19110635299,406356295]
    | 5 => ![1843888933433,110190055975,19080628361,458005483]
    | 7 => ![1866722803753,110262415742,19080628361,449416599]
    | 9 => ![1787398179273,110190055975,20178484361,467658339]
    | 10 => ![2017716290213,110285974210,19080628361,447749782]
    | 12 => ![1901952697547,112530537159,22556113617,442268939]
    | 13 => ![2434017950073,110276488252,19080628361,447749782]
    | 15 => ![1948521439613,110276488252,19080628361,447749782]
    | 16 => ![2302684297547,112990864045,21747967377,387872723]
    | 17 => ![2102101166793,110293415723,19128178061,445740870]
    | 18 => ![2471208697547,116405779809,26471263921,351262999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 100432974, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 103358207, 100432974, 150042722, 162860960],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 3527406, 4150265, 3072074, 3072074, 3072074, 3072074, 4150265, 4150265, 4150265, 4150265, 5679988, 3817419, 3941025, 2569197, 2355825]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 103358207, 100432974, 150111694, 162860960],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 3488690, 4150265, 3036594, 3036594, 3036594, 3036594, 4150265, 4150265, 4150265, 4150265, 5651692, 3817419, 3941025, 2568049, 2355825]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 103949432, 101727616, 149872086, 164080800],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5750821, 3792531, 3886320, 2572037, 2335520]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920450, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 103358207, 100432974, 150567785, 162860960],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 3265735, 4150265, 2847221, 2847221, 2847221, 2847221, 4150265, 4150265, 4150265, 4150265, 5464582, 3817419, 3941025, 2560457, 2355825]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 107576428, 104531812, 150218109, 164661356],[3090334, 3090334, 3090334, 3090334, 3090334, 2988299, 2988299, 2473958, 2988299, 2988299, 3428957, 3792967, 2988299, 2988299, 2988299, 2988299, 3792967, 3792967, 3792967, 3792967, 5608036, 3666474, 3772290, 2566277, 2325856]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 140367370, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 103358207, 100432974, 151825266, 162860960],[2789196, 2789196, 2789196, 2789196, 2789196, 3025308, 3025308, 2789196, 3025308, 3025308, 2765146, 4150265, 2407764, 2407764, 2407764, 2407764, 4150265, 4150265, 4150265, 4150265, 5001809, 3817419, 3941025, 2539525, 2355825]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 103358207, 100432974, 150358775, 162860960],[3005487, 3005487, 3005487, 3005487, 3005487, 3025308, 3025308, 2789196, 3025308, 3025308, 3360211, 4150265, 2931547, 2931547, 2931547, 2931547, 4150265, 4150265, 4150265, 4150265, 5550328, 3817419, 3941025, 2563936, 2355825]⟩,
⟨48940,112990084042,10699794651,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 133960217, 105077057, 152449285, 152449285, 152449285, 152449285, 105077057, 105077057, 105077057, 105077057, 77809584, 106595668, 103578809, 151428559, 165663185],[2520948, 2520948, 2520948, 2520948, 2520948, 2620757, 2620757, 2424360, 2620757, 2620757, 2905787, 3753340, 2529137, 2529137, 2529137, 2529137, 3753340, 3753340, 3753340, 3753340, 5143232, 3700561, 3808098, 2546128, 2309180]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 103415913, 100489047, 150822678, 162913793],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 3150519, 4143038, 2744384, 2744384, 2744384, 2744384, 4143038, 4143038, 4143038, 4143038, 5360013, 3814981, 3938656, 2556214, 2354946]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 142181719, 113535403, 161805512, 161805512, 161805512, 161805512, 113535403, 113535403, 113535403, 113535403, 80434084, 112327824, 109148734, 151937604, 166084496],[2334627, 2334627, 2334627, 2334627, 2334627, 2373394, 2373394, 1954566, 2373394, 2373394, 2725320, 3459369, 2373394, 2373394, 2373394, 2373394, 3459369, 3459369, 3459369, 3459369, 4962053, 3501338, 3611828, 2537655, 2302167]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171801, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 103358206, 100432974, 149998878, 162860960],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 3552017, 4150265, 3094627, 3094627, 3094627, 3094627, 4150265, 4150265, 4150265, 4150265, 5697975, 3817419, 3941025, 2569927, 2355825]⟩]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 109539381855546115 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 109539381855546115 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 109539381855546115 ≤ 111914225126157527 := by decide +kernel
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
  | none => ![1829373922817,110190055975,19080628337,458005483]
  | some i => match i.val with
    | 1 => ![440467756697,119951296980,19110635299,406357018]
    | 3 => ![440467756697,119951296980,19110635299,406357018]
    | 4 => ![440467756697,119951296980,19110635299,406357018]
    | 5 => ![1843888917457,110190055975,19080628337,458005483]
    | 7 => ![1866722787777,110262415742,19080628337,449416599]
    | 9 => ![1787398494357,110190055975,20178484337,467658339]
    | 10 => ![2017716274237,110285974210,19080628337,447750028]
    | 12 => ![1901952686506,112530537159,22556110285,442268939]
    | 13 => ![2434017934097,110276488252,19080628337,447750028]
    | 15 => ![1948521423637,110276488252,19080628337,447750028]
    | 16 => ![2257726497737,113719819540,22193161027,380462067]
    | 17 => ![2102101150817,110293415723,19128178037,445740268]
    | 18 => ![2462681886506,116739187378,26442039571,352429239]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103880808, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3795337, 2497528, 2241602]⟩,
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103880808, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3795337, 2497528, 2241602]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103880808, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3795337, 2497528, 2241602]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 103936882, 103880808, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 3527406, 4150265, 3072074, 3072074, 3072074, 3072074, 4150265, 4150265, 4150265, 4150265, 5679988, 3792967, 3795337, 2464237, 2241602]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 104075201, 103880808, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 3488690, 4150265, 3036594, 3036594, 3036594, 3036594, 4150265, 4150265, 4150265, 4150265, 5651692, 3788160, 3795337, 2463089, 2241602]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 103936882, 105175450, 156177514, 170942767],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5750821, 3792967, 3749921, 2467078, 2223520]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920450, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 104120234, 103880808, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 3265735, 4150265, 2847221, 2847221, 2847221, 2847221, 4150265, 4150265, 4150265, 4150265, 5464582, 3786595, 3795337, 2455497, 2241602]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 108410833, 107979646, 156523536, 171523323],[3090334, 3090334, 3090334, 3090334, 3090334, 2988299, 2988299, 2473958, 2988299, 2988299, 3428957, 3792967, 2988299, 2988299, 2988299, 2988299, 3792967, 3792967, 3792967, 3792967, 5608036, 3637474, 3652460, 2461318, 2216511]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 140367370, 95481129, 159740748, 159740748, 159740748, 159740748, 95481129, 95481129, 95481129, 95481129, 79854900, 104102101, 103880808, 158130693, 169722927],[2789196, 2789196, 2789196, 2789196, 2789196, 3025308, 3025308, 2789196, 3025308, 3025308, 2765146, 4150265, 2407764, 2407764, 2407764, 2407764, 4150265, 4150265, 4150265, 4150265, 5001809, 3787225, 3795337, 2434565, 2241602]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 104102101, 103880808, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3025308, 3025308, 2789196, 3025308, 3025308, 3360211, 4150265, 2931547, 2931547, 2931547, 2931547, 4150265, 4150265, 4150265, 4150265, 5550328, 3787225, 3795337, 2458976, 2241602]⟩,
⟨48940,113719039537,10548163877,0,0,0,0,[149955226, 149955226, 149955226, 149955226, 149955226, 149953300, 149953300, 161993346, 149953300, 149953300, 131766945, 106678473, 149953300, 149953300, 149953300, 149953300, 106678473, 106678473, 106678473, 106678473, 77109440, 110684208, 107551636, 157598187, 172412757],[2570653, 2570653, 2570653, 2570653, 2570653, 2570685, 2570685, 2370268, 2570685, 2570685, 2953931, 3697683, 2570685, 2570685, 2570685, 2570685, 3697683, 3697683, 3697683, 3697683, 5191643, 3558463, 3667336, 2443429, 2205773]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 104134459, 103936882, 157128105, 169775760],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 3150519, 4143038, 2744384, 2744384, 2744384, 2744384, 4143038, 4143038, 4143038, 4143038, 5360013, 3786101, 3792967, 2451254, 2240722]⟩,
⟨50132,116738407375,9376989325,0,0,0,0,[163568100, 163568100, 163568100, 163568100, 163568100, 161332127, 161332127, 193007058, 161332127, 161332127, 141765747, 114361214, 161332127, 161332127, 161332127, 161332127, 114361214, 114361214, 114361214, 114361214, 80301295, 115840614, 112562106, 158217275, 172925146],[2344054, 2344054, 2344054, 2344054, 2344054, 2381274, 2381274, 1957141, 2381274, 2381274, 2734451, 3430668, 2381274, 2381274, 2381274, 2381274, 3430668, 3430668, 3430668, 3430668, 4970943, 3383767, 3493196, 2433124, 2199587]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 103936882, 103880808, 156304305, 169722927],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 3552017, 4150265, 3094627, 3094627, 3094627, 3094627, 4150265, 4150265, 4150265, 4150265, 5697975, 3792967, 3795337, 2464967, 2241602]⟩]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 111627082370905618 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 111627082370905618 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 111627082370905618 ≤ 114001925641517030 := by decide +kernel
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
  | none => ![1890848919610,111476029485,19927630687,428423835]
  | some i => match i.val with
    | 1 => ![440467522996,120617200621,19158185395,406356295]
    | 3 => ![440467522996,120617200621,19158185395,406356295]
    | 4 => ![440467522996,120617200621,19158185395,406356295]
    | 5 => ![1843889051790,110293415723,19128177908,446623832]
    | 7 => ![1866722922110,110293415723,19128177908,446623832]
    | 9 => ![1699532452804,110293415723,21258952430,477051478]
    | 10 => ![2017716408570,110293415723,19128177908,446623832]
    | 12 => ![1900137801090,112612050119,22614642398,426748475]
    | 13 => ![2266670880090,110293415723,19128177908,446623832]
    | 15 => ![1948521557970,110293415723,19128177908,446623832]
    | 16 => ![2219272052804,114234599719,22599174030,373703795]
    | 17 => ![2102101285150,110293415723,19128177908,446623832]
    | 18 => ![2433042852804,117898129147,26891175086,344465211]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 119449474, 116068829, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3011200, 3884618, 2620108, 2620108, 2620108, 2620108, 3884618, 3884618, 3884618, 3884618, 5357125, 3282766, 3377380, 2376940, 2169350]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 119449474, 116068829, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 2986748, 3884618, 2599006, 2599006, 2599006, 2599006, 3884618, 3884618, 3884618, 3884618, 5332125, 3282766, 3377380, 2375792, 2169350]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 122115492, 101767890, 138969762, 138969762, 138969762, 138969762, 101767891, 101767891, 101767891, 101767891, 72474001, 119449475, 118581910, 161156438, 176724056],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 3208152, 3884618, 2795824, 2795824, 2795824, 2795824, 3884618, 3884618, 3884618, 3884618, 5536010, 3282766, 3307046, 2384199, 2153724]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 119449474, 116068829, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2825054, 3884618, 2459465, 2459465, 2459465, 2459465, 3884618, 3884618, 3884618, 3884618, 5169532, 3282766, 3377380, 2368200, 2169350]⟩,
⟨51784,112611270116,10759442446,0,0,0,0,[126204652, 126204652, 126204652, 126204652, 126204652, 134978685, 134978685, 161479548, 134978685, 134978685, 131902070, 114310275, 150107074, 150107074, 150107074, 150107074, 114310275, 114310275, 114310275, 114310275, 75598110, 122709832, 120180601, 161762387, 177225569],[3093708, 3093708, 3093708, 3093708, 3093708, 2883431, 2883431, 2378820, 2883431, 2883431, 2950965, 3432438, 2568126, 2568126, 2568126, 2568126, 3432438, 3432438, 3432438, 3432438, 5296143, 3191518, 3262303, 2374112, 2147669]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 149783485, 101767890, 170456466, 170456466, 170456466, 170456466, 101767891, 101767890, 101767890, 101767890, 81306284, 119449474, 116068829, 162869537, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2573512, 3884618, 2229391, 2229391, 2229391, 2229391, 3884618, 3884618, 3884618, 3884618, 4910201, 3282766, 3377380, 2355683, 2169350]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 119449474, 116068829, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 2899152, 3884618, 2523412, 2523412, 2523412, 2523412, 3884618, 3884618, 3884618, 3884618, 5244043, 3282766, 3377380, 2371679, 2169350]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 147471120, 114254632, 167824950, 167824950, 167824950, 167824950, 114254632, 114254632, 114254632, 114254632, 80568121, 123662234, 120162360, 162726364, 178023405],[2613168, 2613168, 2613168, 2613168, 2613168, 2525021, 2525021, 2320937, 2525021, 2525021, 2612004, 3434372, 2273195, 2273195, 2273195, 2273195, 3434372, 3434372, 3434372, 3434372, 4954085, 3164863, 3262814, 2358066, 2138037]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 141754911, 101767890, 161319796, 161319796, 161319796, 161319796, 101767890, 101767890, 101767890, 101767890, 78743372, 119449474, 116068829, 162372438, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2734688, 3884618, 2381480, 2381480, 2381480, 2381480, 3884618, 3884618, 3884618, 3884618, 5078665, 3282766, 3377380, 2363957, 2169350]⟩,
⟨50132,117897349144,9124214378,0,0,0,0,[161599520, 161599520, 161599520, 161599520, 161599520, 164564801, 164564801, 170456466, 164564801, 164564801, 157899979, 129133696, 179693191, 179693191, 179693191, 179693191, 129133696, 129133696, 129133696, 129133696, 83897262, 128870973, 125223682, 163372080, 178557832],[2376823, 2376823, 2376823, 2376823, 2376823, 2327463, 2327463, 2229391, 2327463, 2327463, 2438406, 3011732, 2117878, 2117878, 2117878, 2117878, 3011732, 3011732, 3011732, 3011732, 4756168, 3019085, 3121162, 2347317, 2131585]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 131448915, 104547549, 149591375, 149591375, 149591375, 149591375, 104547549, 104547549, 104547549, 104547549, 75453452, 120387272, 116980085, 161734329, 176288316],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 2960912, 3771743, 2576710, 2576710, 2576710, 2576710, 3771743, 3771743, 3771743, 3771743, 5306145, 3256519, 3351877, 2374579, 2158984]⟩]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 117037641698754216 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 117037641698754216 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 117037641698754216 ≤ 119484315700206992 := by decide +kernel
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
  | none => ![1890848919610,111476029485,19927630687,428427087]
  | some i => match i.val with
    | 1 => ![440467522996,119740601946,19158185395,406356295]
    | 3 => ![440467522996,119740601946,19158185395,406356295]
    | 4 => ![440467522996,119740601946,19158185395,406356295]
    | 5 => ![1843889051790,110293415723,19128177907,446624159]
    | 7 => ![1866722922110,110293415723,19128177907,446624159]
    | 9 => ![1699532452804,110293415723,20297333215,490734671]
    | 10 => ![2017716408570,110293415723,19128177907,446624159]
    | 12 => ![1899614852804,112633896908,22117952930,426842899]
    | 13 => ![2433961126110,110293415723,19128177907,446624159]
    | 15 => ![1948521557970,110293415723,19128177907,446624159]
    | 16 => ![2305230052804,113025167832,21747977792,387872723]
    | 17 => ![2102101285150,110293415723,19128177907,446624159]
    | 18 => ![2448792452804,117282299314,26717899728,342311219]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 118664039, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3304748, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 118664039, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3304748, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481128, 95097288, 95097288, 95097288, 95097288, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 118664039, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3304748, 2410231, 2169350]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481128, 95481128, 95481128, 95481128, 70664578, 115439622, 118664039, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3383103, 4150265, 2951980, 2951980, 2951980, 2951980, 4150265, 4150265, 4150265, 4150265, 5679988, 3394990, 3304748, 2376940, 2169350]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 118664039, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 3351927, 4150265, 2924153, 2924153, 2924153, 2924153, 4150265, 4150265, 4150265, 4150265, 5651692, 3387176, 3304748, 2375792, 2169350]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 113674484, 118664039, 161156438, 176724056],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5874972, 3454535, 3304748, 2384199, 2153724]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 118664039, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3145767, 4150265, 2740142, 2740142, 2740142, 2740142, 4150265, 4150265, 4150265, 4150265, 5464582, 3335503, 3304748, 2368200, 2169350]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906, 126169906, 126169906, 126169906, 126169906, 134949641, 134949641, 161444801, 134949641, 134949641, 118582932, 103936882, 134949641, 134949641, 134949641, 134949641, 103936882, 103936882, 103936882, 103936882, 71532417, 116121015, 121955116, 161760807, 177224262],[3094680, 3094680, 3094680, 3094680, 3094680, 2884069, 2884069, 2379399, 2884069, 2884069, 3307018, 3792967, 2884069, 2884069, 2884069, 2884069, 3792967, 3792967, 3792967, 3792967, 5610933, 3375920, 3212640, 2374139, 2147685]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 118664039, 118664039, 163374854, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2671114, 4150265, 2326615, 2326615, 2326615, 2326615, 4150265, 4150265, 4150265, 4150265, 5001870, 3304748, 3304748, 2347271, 2169350]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 118664039, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 3240242, 4150265, 2824467, 2824467, 2824467, 2824467, 4150265, 4150265, 4150265, 4150265, 5550328, 3359183, 3304748, 2371679, 2169350]⟩,
⟨48940,113024387829,10692659085,0,0,0,0,[153110343, 153110343, 153110343, 153110343, 153110343, 146945236, 146945236, 158743758, 146945236, 146945236, 138370971, 104906014, 157468808, 157468808, 157468808, 157468808, 104906014, 104906014, 104906014, 104906014, 77849230, 121080727, 121753801, 162986008, 178238300],[2518133, 2518133, 2518133, 2518133, 2518133, 2620757, 2620757, 2424360, 2620757, 2620757, 2808968, 3759285, 2445583, 2445583, 2445583, 2445583, 3759285, 3759285, 3759285, 3759285, 5140490, 3237112, 3218274, 2353744, 2135442]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 118596947, 118664039, 162372438, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 3030551, 4150265, 2637304, 2637304, 2637304, 2637304, 4150265, 4150265, 4150265, 4150265, 5360013, 3306625, 3304748, 2363957, 2169350]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 122836155, 127614558, 163419653, 178597206],[2359411, 2359411, 2359411, 2359411, 2359411, 2312909, 2312909, 1932832, 2312909, 2312909, 2655232, 3396402, 2312909, 2312909, 2312909, 2312909, 3396402, 3396402, 3396402, 3396402, 4985900, 3187982, 3054249, 2346526, 2131109]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 116013832, 119575295, 161734329, 176288316],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 4032811, 2894751, 2894751, 2894751, 2894751, 4032811, 4032811, 4032811, 4032811, 5621795, 3378919, 3279244, 2374579, 2158984]⟩]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 114685416168405598 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 114685416168405598 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 114685416168405598 ≤ 117132090169858374 := by decide +kernel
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
  | none => ![1829374057149,110190055975,19080627811,458005483]
  | some i => match i.val with
    | 1 => ![440467522995,120827895655,19110635299,406356295]
    | 3 => ![440467522995,120827895655,19110635299,406356295]
    | 4 => ![440467522995,120827895655,19110635299,406356295]
    | 5 => ![1843889051789,110190055975,19080627811,458005483]
    | 7 => ![1866722922109,110262415742,19080627811,449416599]
    | 9 => ![1787398297629,110190055975,20178483811,467658339]
    | 10 => ![2017716408569,110285974210,19080627811,447746924]
    | 12 => ![1902885652803,112491568088,22544839085,442100663]
    | 13 => ![2434017737369,110276488252,19080627811,447746924]
    | 15 => ![1948521557969,110276488252,19080627811,447746924]
    | 16 => ![2302684052803,112897382204,21747977893,387872723]
    | 17 => ![2102101285149,110293415723,19128178411,445740828]
    | 18 => ![2435686452803,117794769398,26688003741,356121543]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171801, 126171801, 139271728, 126171801, 126171801, 129157959, 101767891, 146984224, 146984224, 146984224, 146984224, 101767891, 101767891, 101767891, 101767891, 74722124, 119449474, 116068829, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 3011200, 3884618, 2620108, 2620108, 2620108, 2620108, 3884618, 3884618, 3884618, 3884618, 5357125, 3282766, 3377380, 2376940, 2169350]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281, 123985281, 123985281, 123985280, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 119449474, 116068829, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 2986748, 3884618, 2599006, 2599006, 2599006, 2599006, 3884618, 3884618, 3884618, 3884618, 5332125, 3282766, 3377380, 2375792, 2169350]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767890, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 119449474, 117363471, 161421846, 176649550],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 3088183, 3884618, 2688745, 2688745, 2688745, 2688745, 3884618, 3884618, 3884618, 3884618, 5427127, 3282766, 3341147, 2379781, 2154623]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 137638170, 101767890, 156634866, 156634866, 156634866, 156634866, 101767890, 101767890, 101767890, 101767890, 77429210, 119449474, 116068829, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2825054, 3884618, 2459465, 2459465, 2459465, 2459465, 3884618, 3884618, 3884618, 3884618, 5169532, 3282766, 3377380, 2368200, 2169350]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 122685755, 120154359, 161770687, 177232439],[3088600, 3088600, 3088600, 3088600, 3088600, 2987162, 2987162, 2472927, 2987162, 2987162, 2948022, 3435220, 2565586, 2565586, 2565586, 2565586, 3435220, 3435220, 3435220, 3435220, 5293184, 3192192, 3263038, 2373974, 2147586]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 157947545, 101767890, 179747323, 179747323, 170456466, 170456466, 101767890, 101767890, 101767890, 101767890, 83912446, 119449474, 116068829, 163375025, 175429710],[2789196, 2789196, 2789196, 2789196, 2789196, 3025308, 3025308, 2789196, 3025308, 3025308, 2437614, 3884618, 2117224, 2117224, 2229391, 2229391, 3884618, 3884618, 3884618, 3884618, 4755266, 3282766, 3377380, 2347268, 2169350]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 119449474, 116068829, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3025308, 3025308, 2789196, 3025308, 3025308, 2899152, 3884618, 2523412, 2523412, 2523412, 2523412, 3884618, 3884618, 3884618, 3884618, 5244043, 3282766, 3377380, 2371679, 2169350]⟩,
⟨48940,112896602201,10719239904,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 151540392, 111363819, 172455861, 172455861, 172455861, 170456466, 111363819, 111363819, 111363819, 111363819, 81867130, 122686936, 119214664, 162978318, 178231935],[2520948, 2520948, 2520948, 2520948, 2520948, 2620757, 2620757, 2424360, 2620757, 2620757, 2544267, 3534843, 2205253, 2205253, 2205253, 2229391, 3534843, 3534843, 3534843, 3534843, 4876859, 3192158, 3289337, 2353872, 2135519]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 119507181, 116124902, 162372438, 175482544],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 2734688, 3877391, 2381480, 2381480, 2381480, 2381480, 3877391, 3877391, 3877391, 3877391, 5078665, 3281151, 3375811, 2363957, 2168712]⟩,
⟨50132,117793989395,9146758008,0,0,0,0,[161775087, 161775087, 161775087, 161775087, 161775087, 159833370, 159833370, 191214045, 159833370, 159833370, 158028934, 129133696, 179839945, 179839945, 179839945, 179839945, 129133696, 129133696, 129133696, 129133696, 83938428, 128682113, 125040166, 163380065, 178564441],[2373901, 2373901, 2373901, 2373901, 2373901, 2406222, 2406222, 1978788, 2406222, 2406222, 2436259, 3011732, 2116106, 2116106, 2116106, 2116106, 3011732, 3011732, 3011732, 3011732, 4753721, 3024371, 3126298, 2347184, 2131505]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171801, 126171802, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767891, 101767890, 101767890, 101767890, 74496078, 119449474, 116068829, 161548638, 175429710],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 3030871, 3884618, 2637590, 2637590, 2637590, 2637590, 3884618, 3884618, 3884618, 3884618, 5375111, 3282766, 3377380, 2377670, 2169350]⟩]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 115949300335453543 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 115949300335453543 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 115949300335453543 ≤ 118324143606064955 := by decide +kernel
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
  | none => ![1829374057149,110190055975,19080627811,458009025]
  | some i => match i.val with
    | 1 => ![440467522995,119951296980,19110635299,406357018]
    | 3 => ![440467522995,119951296980,19110635299,406357018]
    | 4 => ![440467522995,119951296980,19110635299,406357018]
    | 5 => ![1843889051789,110190055975,19080627811,458005483]
    | 7 => ![1866722922109,110262415742,19080627811,449416599]
    | 9 => ![1787398297629,110190055975,20178483811,472212313]
    | 10 => ![2017716408569,110285974210,19080627811,447746858]
    | 12 => ![1901952852803,112530537159,21431009009,442268939]
    | 13 => ![2434017737369,110276488252,19080627811,447746858]
    | 15 => ![1948521557969,110276488252,19080627811,447746858]
    | 16 => ![2302684052803,112990864045,21747977841,387872723]
    | 17 => ![2102101285149,110293415723,19128178411,445740353]
    | 18 => ![2469666940289,116466059651,26488235089,351473899]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 119161199, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3290834, 2410231, 2169350]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 119161199, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3290834, 2410231, 2169350]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 119161199, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3290834, 2410231, 2169350]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 115439622, 119071932, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 3527406, 4150265, 3072074, 3072074, 3072074, 3072074, 4150265, 4150265, 4150265, 4150265, 5679988, 3394990, 3293332, 2376940, 2169350]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 115718827, 119161199, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 3488690, 4150265, 3036594, 3036594, 3036594, 3036594, 4150265, 4150265, 4150265, 4150265, 5651692, 3387176, 3290834, 2375792, 2169350]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 114748876, 119071932, 161421846, 176649550],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5750821, 3417194, 3293332, 2379781, 2154623]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920450, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 117565119, 119161199, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 3265735, 4150265, 2847221, 2847221, 2847221, 2847221, 4150265, 4150265, 4150265, 4150265, 5464582, 3335503, 3290834, 2368200, 2169350]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191, 126325191, 126325191, 126325191, 126325191, 130201256, 130201256, 155764149, 130201256, 130201256, 114410432, 103936882, 130201256, 130201256, 130201256, 130201256, 103936882, 103936882, 103936882, 103936882, 71568827, 116149603, 121933250, 161767869, 177230107],[3090334, 3090334, 3090334, 3090334, 3090334, 2988299, 2988299, 2473958, 2988299, 2988299, 3428957, 3792967, 2988299, 2988299, 2988299, 2988299, 3792967, 3792967, 3792967, 3792967, 5608036, 3375119, 3213252, 2374021, 2147614]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 139271728, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 119193469, 119161199, 163375025, 175429710],[2789196, 2789196, 2789196, 2789196, 2789196, 3025308, 3025308, 2789196, 3025308, 3025308, 2789196, 4150265, 2407764, 2407764, 2407764, 2407764, 4150265, 4150265, 4150265, 4150265, 5001809, 3289930, 3290834, 2347268, 2169350]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 116719029, 119161199, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3025308, 3025308, 2789196, 3025308, 3025308, 3360211, 4150265, 2931547, 2931547, 2931547, 2931547, 4150265, 4150265, 4150265, 4150265, 5550328, 3359183, 3290834, 2371679, 2169350]⟩,
⟨48940,112990084042,10699794651,0,0,0,0,[152941257, 152941257, 152941257, 152941257, 152941257, 146945236, 146945236, 158743758, 146945236, 146945236, 133960217, 105077057, 152449285, 152449285, 152449285, 152449285, 105077057, 105077057, 105077057, 105077057, 77809584, 121049599, 122307034, 162978318, 178231935],[2520948, 2520948, 2520948, 2520948, 2520948, 2620757, 2620757, 2424360, 2620757, 2620757, 2905787, 3753340, 2529137, 2529137, 2529137, 2529137, 3753340, 3753340, 3753340, 3753340, 5143232, 3237983, 3202791, 2353872, 2135519]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 118596947, 119217272, 162372438, 175482544],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 3150519, 4143038, 2744384, 2744384, 2744384, 2744384, 4143038, 4143038, 4143038, 4143038, 5360013, 3306625, 3289264, 2363957, 2168712]⟩,
⟨50132,116465279648,9436560779,0,0,0,0,[164032035, 164032035, 164032035, 164032035, 164032035, 161719924, 161719924, 193344177, 161719924, 161719924, 142106512, 113684709, 161719924, 161719924, 161719924, 161719924, 113684709, 113684709, 113684709, 113684709, 80410076, 123091402, 127896960, 163482707, 178649392],[2336332, 2336332, 2336332, 2336332, 2336332, 2374819, 2374819, 1953071, 2374819, 2374819, 2726971, 3454180, 2374819, 2374819, 2374819, 2374819, 3454180, 3454180, 3454180, 3454180, 4963481, 3180839, 3046345, 2345476, 2130479]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171802, 126171801, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 115262139, 119071932, 161548638, 175429710],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 3552017, 4150265, 3094627, 3094627, 3094627, 3094627, 4150265, 4150265, 4150265, 4150265, 5697975, 3399957, 3293332, 2377670, 2169350]⟩]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 113543128902855388 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 113543128902855388 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 113543128902855388 ≤ 115917972173466800 := by decide +kernel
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
  | none => ![1740232492603,110293415723,19128177907,496114447]
  | some i => match i.val with
    | 1 => ![440467522996,119740601946,19158185395,406359605]
    | 3 => ![440467522996,119740601946,19158185395,406359605]
    | 4 => ![440467522996,119740601946,19158185395,406359605]
    | 5 => ![1843889033903,110293415723,19128177907,472277271]
    | 7 => ![1866722904223,110293415723,19128177907,467030190]
    | 9 => ![1863974444103,110293415723,19291521607,467658339]
    | 10 => ![2017716390683,110465333043,19128177907,467030190]
    | 12 => ![1902780635183,112633896908,21918693038,458734383]
    | 13 => ![2433961108223,110293415723,19128177907,467030190]
    | 15 => ![1948521540083,110293415723,19128177907,467030190]
    | 16 => ![2327010199277,113284146590,21532617907,399736302]
    | 17 => ![2102101267263,110293415723,19128177907,467030190]
    | 18 => ![2486280599277,115816428288,25713602430,359675319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 117052263, 159592557, 175429710],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3349857, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117052263, 159592557, 175429710],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3349857, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 117052263, 159592557, 175429710],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3349857, 2410231, 2169350]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139618808, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 114503277, 117052263, 161361176, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3191058, 3191058, 2781577, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5779201, 3425730, 3349857, 2380791, 2169350]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 123993959, 123993959, 139618808, 123993959, 123993959, 108955956, 95481128, 123993959, 123993959, 123993959, 123993959, 95481128, 95481129, 95481129, 95481129, 69827629, 114782482, 117052263, 161430148, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3155579, 3155579, 2781577, 3155579, 3155579, 3618528, 4150265, 3155579, 3155579, 3155579, 3155579, 4150265, 4150265, 4150265, 4150265, 5746938, 3416026, 3349857, 2379643, 2169350]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140811101, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 114748876, 117052263, 161421846, 175611203],[3160930, 3160930, 3160930, 3160930, 3160930, 3159849, 3159849, 2755406, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5750821, 3417194, 3349857, 2379781, 2167159]⟩,
⟨58946,110464553040,16443468392,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 116322208, 95481128, 132376894, 132376894, 132376894, 132376894, 95481128, 95481128, 95481128, 95481128, 72179112, 116628774, 117052263, 161886239, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3370289, 4150265, 2940542, 2940542, 2940542, 2940542, 4150265, 4150265, 4150265, 4150265, 5559475, 3361709, 3349857, 2372051, 2169350]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126380193, 126380193, 126380193, 126380193, 126380193, 125995835, 125995835, 150733062, 125995835, 125995835, 110715045, 103936882, 125995835, 125995835, 125995835, 125995835, 103936882, 103936882, 103936882, 103936882, 70389172, 115223384, 120343340, 161539064, 177040736],[3088795, 3088795, 3088795, 3088795, 3088795, 3099552, 3099552, 2557705, 3099552, 3099552, 3557391, 3792967, 3099552, 3099552, 3099552, 3099552, 3792967, 3792967, 3792967, 3792967, 5701902, 3401042, 3257749, 2377830, 2149900]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 123993959, 123993959, 139618808, 123993959, 123993959, 136628810, 95481128, 155486195, 155486195, 155486195, 155486195, 95481128, 95481128, 95481128, 95481128, 78661463, 117052263, 117052263, 163143548, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3155579, 3155579, 2781577, 3155579, 3155579, 2847210, 4150265, 2478585, 2478585, 2478585, 2478585, 4150265, 4150265, 4150265, 4150265, 5084329, 3349857, 3349857, 2351122, 2169350]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 123993959, 123993959, 139618808, 123993959, 123993959, 112946518, 95481128, 128535294, 128535294, 128535294, 128535294, 95481128, 95481128, 95481129, 95481128, 71101511, 115782684, 117052263, 161677229, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3155579, 3155579, 2781577, 3155579, 3155579, 3479836, 4150265, 3028480, 3028480, 3028480, 3028480, 4150265, 4150265, 4150265, 4150265, 5645221, 3385388, 3349857, 2375530, 2169350]⟩,
⟨48940,113283366587,10638788651,0,0,0,0,[154556956, 154556956, 154556956, 154556956, 154556956, 145487949, 145487949, 157169463, 145487949, 145487949, 131411179, 104130192, 149548431, 149548431, 149548431, 149548431, 104130192, 104130192, 104130192, 104130192, 76995871, 120410703, 119887687, 162820491, 178101310],[2494053, 2494053, 2494053, 2494053, 2494053, 2652746, 2652746, 2450566, 2652746, 2652746, 2961740, 3786249, 2577425, 2577425, 2577425, 2577425, 3786249, 3786249, 3786249, 3786249, 5199495, 3255864, 3270501, 2356499, 2137096]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 123993959, 123993959, 139618808, 123993959, 123993959, 120438950, 95481129, 137061825, 137061825, 137061825, 137061825, 95481129, 95481129, 95481129, 95481129, 73493274, 117052263, 117052263, 162141132, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3155579, 3155579, 2781577, 3155579, 3155579, 3255073, 4150265, 2837705, 2837705, 2837705, 2837705, 4150265, 4150265, 4150265, 4150265, 5454906, 3349857, 3349857, 2367808, 2169350]⟩,
⟨50132,115815648285,9578250843,0,0,0,0,[165135500, 165135500, 165135500, 165135500, 165135500, 158390900, 158390900, 187689925, 158390900, 158390900, 139181232, 111819638, 158390900, 158390900, 158390900, 158390900, 111819638, 111819638, 111819638, 111819638, 79476257, 122358204, 124818469, 163301584, 178499486],[2317964, 2317964, 2317964, 2317964, 2317964, 2430234, 2430234, 2021334, 2430234, 2430234, 2791182, 3519001, 2430234, 2430234, 2430234, 2430234, 3519001, 3519001, 3519001, 3519001, 5027990, 3201359, 3132503, 2348491, 2132289]⟩,
⟨45067,110292635720,10750848825,0,0,0,0,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139618808, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 113235806, 117052263, 161048071, 175429710],[3390950, 3390950, 3390950, 3390950, 3390950, 3352120, 3352120, 2781577, 3352120, 3352120, 3841636, 4150265, 3352120, 3352120, 3352120, 3352120, 4150265, 4150265, 4150265, 4150265, 5925664, 3469781, 3349857, 2386003, 2169350]⟩]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 113378280288218294 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 113378280288218294 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 113378280288218294 ≤ 115724522549813236 := by decide +kernel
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
  | none => ![1563023651495,133098358930,20971264856,428300943]
  | some i => match i.val with
    | 1 => ![440467563418,123355710055,18342320235,406356235]
    | 3 => ![415724972652,123355710055,18342320235,430885918]
    | 4 => ![415724972652,123355710055,18342320235,430885918]
    | 5 => ![1397627503661,111826668654,18312312747,501879359]
    | 7 => ![1410164745861,111826668654,18312312747,501879359]
    | 9 => ![1293568062341,111830585437,18328924047,522250655]
    | 10 => ![1529516179641,112007827492,19080628347,480376623]
    | 12 => ![1325930170521,111987211504,20131579941,509459650]
    | 13 => ![1820454356121,111826668654,18312312747,501879359]
    | 15 => ![1461173477481,111826668654,18312312747,501879359]
    | 16 => ![1514074851495,114125616185,20537361509,443311666]
    | 17 => ![1577561924261,111826668654,18312312747,501879359]
    | 18 => ![1654081251495,114516414058,23352618901,403010500]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 125498240, 94994938, 142819394, 142819394, 142819394, 142819394, 94994938, 94994938, 94994938, 94994938, 67388104, 127199363, 123599381, 159667295, 175429710],[5495874, 5495874, 5495874, 5495874, 5495874, 3743448, 3743448, 2912298, 3743448, 3743448, 3113478, 4170809, 2711322, 2711322, 2711322, 2711322, 4170809, 4170809, 4170809, 4170809, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002778, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,111825888651,12563675157,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 127199362, 123599381, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 3065869, 3166622, 2384581, 2169350]⟩,
⟨49888,111825888651,10470593963,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168382, 170463967, 170463967, 170456466, 170463967, 107168382, 107168382, 107168382, 107168383, 75142637, 127199362, 123599381, 161171355, 175429710],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 2573402, 3680656, 2229301, 2229301, 2229391, 2229301, 3680656, 3680656, 3680656, 3680656, 5327637, 3065869, 3166622, 2383950, 2169350]⟩,
⟨53272,111829805434,13597127793,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 127204870, 123618970, 160819163, 175448167],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 2683171, 3678579, 2337020, 2337020, 2337020, 2337020, 3678579, 3678579, 3678579, 3678579, 5468150, 3065715, 3166074, 2389813, 2169127]⟩,
⟨58946,112007047489,16102101037,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2149303, 2229391, 2149303, 2149303, 3584602, 3584602, 3584602, 3584602, 5199117, 3058739, 3141265, 2377949, 2159044]⟩,
⟨51784,111986431501,10898857252,0,0,0,0,[106074363, 106074363, 106074363, 106074363, 106074363, 128329675, 128329675, 146945236, 128329675, 128329675, 145680671, 110271876, 165787386, 165787386, 165787386, 165787386, 110271876, 110271876, 110271876, 110271876, 73830817, 127425110, 125745118, 160916916, 176525815],[3718679, 3718679, 3718679, 3718679, 3718679, 3034235, 3034235, 2620757, 3034235, 3034235, 2648515, 3572793, 2307112, 2307112, 2307112, 2307112, 3572793, 3572793, 3572793, 3572793, 5428047, 3059551, 3106569, 2388186, 2156117]⟩,
⟨46746,111825888651,8422897433,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 123729133, 123729133, 133663588, 123729133, 123729133, 150004538, 107168382, 170456466, 193242650, 193242650, 193242650, 107168382, 107168382, 107168382, 107168383, 81532247, 127199362, 123599381, 162410676, 175429710],[2912298, 2912298, 2912298, 2912298, 2912298, 3162990, 3162990, 2912298, 3162990, 3162990, 2569832, 3680656, 2229391, 1954297, 1954297, 1954297, 3680656, 3680656, 3680656, 3680656, 4896768, 3065869, 3166622, 2363321, 2169350]⟩,
⟨49416,111825888651,10306061035,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 150004538, 107168382, 173295900, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2569832, 3680656, 2195111, 2195111, 2195111, 2195111, 3680656, 3680656, 3680656, 3680656, 5272709, 3065869, 3166622, 2381386, 2169350]⟩,
⟨48940,114124836182,10463753704,0,0,0,0,[121125925, 121125925, 121125925, 121125925, 121125925, 138765395, 138765395, 149907141, 138765395, 138765395, 154859348, 115173299, 176232895, 176232895, 176232895, 176232895, 115173299, 115173299, 115173299, 115173299, 76760870, 129900050, 126223634, 161485225, 176996177],[3235847, 3235847, 3235847, 3235847, 3235847, 2800310, 2800310, 2571454, 2800310, 2800310, 2489020, 3402443, 2159653, 2159653, 2159653, 2159653, 3402443, 3402443, 3402443, 3402443, 5215745, 2994910, 3093177, 2378726, 2150438]⟩,
⟨54848,111825888651,13103679841,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 150004538, 107168382, 170456466, 179757626, 170456466, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2569832, 3680656, 2229391, 2117100, 2229391, 2117100, 3680656, 3680656, 3680656, 3680656, 5147380, 3065869, 3166622, 2375534, 2169350]⟩,
⟨50132,114515634055,9861794880,0,0,0,0,[132326452, 132326452, 132326452, 132326452, 132326452, 146548147, 146548147, 170456466, 146548147, 146548147, 161689604, 122389716, 184005857, 184005857, 184005857, 184005857, 122389716, 122389716, 122389716, 122389716, 78941250, 130224409, 129543513, 161908129, 177346193],[2941649, 2941649, 2941649, 2941649, 2941649, 2629474, 2629474, 2229391, 2629474, 2629474, 2375324, 3200477, 2065811, 2065811, 2065811, 2065811, 3200477, 3200477, 3200477, 3200477, 5064983, 2987791, 3002737, 2371686, 2146213]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 157247331, 116625275, 170456466, 178950466, 178950466, 178950466, 116625275, 116625275, 116625275, 116625275, 77523171, 130389916, 126699636, 161633080, 177118549],[3126252, 3126252, 3126252, 3126252, 3126252, 2740443, 2740443, 2522409, 2740443, 2740443, 2449269, 3361807, 2229391, 2126844, 2126844, 2126844, 3361807, 3361807, 3361807, 3361807, 5163036, 2984158, 3079855, 2376265, 2148961]⟩]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 119119905721426370 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 119119905721426370 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 119119905721426370 ≤ 121649569535926936 := by decide +kernel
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
  | none => ![1563023496240,133098358930,20971264856,428300652]
  | some i => match i.val with
    | 1 => ![440467445063,123355710055,18342320235,406356235]
    | 3 => ![415725217397,123355710055,18342320235,430885918]
    | 4 => ![415725217397,123355710055,18342320235,430885918]
    | 5 => ![1397627385306,110582412625,18312313297,537302444]
    | 7 => ![1410164627506,110582412625,18312313297,537302444]
    | 9 => ![1293567943986,110621326412,18328924597,536600300]
    | 10 => ![1529516392346,110798568467,19080627997,528126076]
    | 12 => ![1322358696240,111206333577,20131550365,510820854]
    | 13 => ![1820454237766,110582412625,18312313297,537302444]
    | 15 => ![1461173359126,110582412625,18312313297,537302444]
    | 16 => ![1661233579246,111347199177,19080438097,504845244]
    | 17 => ![1577562136966,110617409629,18312313297,537302444]
    | 18 => ![1660196696240,113473276776,23352608337,424799314]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 92583405, 95481128, 105361683, 105361683, 105361683, 105361683, 95481128, 95481128, 95481128, 95481128, 60738826, 103358206, 100432974, 148117535, 162860960],[5495874, 5495874, 5495874, 5495874, 5495874, 3743448, 3743448, 2912298, 3743448, 3743448, 4290115, 4150265, 3743448, 3743448, 3743448, 3743448, 4150265, 4150265, 4150265, 4150265, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 91376334, 95481128, 103988013, 103988013, 103988013, 103988013, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 4351056, 4150265, 3791190, 3791190, 3791190, 3791190, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 91376334, 95481128, 103988013, 103988013, 103988013, 103988013, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 4351056, 4150265, 3791190, 3791190, 3791190, 3791190, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,110581632622,12839693883,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726253, 133663588, 122726253, 122726253, 116263615, 95481128, 132310214, 132310214, 132310214, 132310214, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 3371929, 4150265, 2942006, 2942006, 2942006, 2942006, 4150265, 4150265, 4150265, 4150265, 5885710, 3817419, 3941025, 2576837, 2355825]⟩,
⟨49888,110581632622,10740159715,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 122726253, 122726253, 133663588, 122726253, 122726253, 116875241, 95481128, 133006257, 133006257, 133006257, 133006257, 95481128, 95481128, 95481128, 95481128, 68493359, 103358207, 100432974, 149621595, 162860960],[3484471, 3484471, 3484471, 3484471, 3484471, 3191058, 3191058, 2912298, 3191058, 3191058, 3354811, 4150265, 2926727, 2926727, 2926727, 2926727, 4150265, 4150265, 4150265, 4150265, 5867995, 3817419, 3941025, 2576207, 2355825]⟩,
⟨53272,110620546409,13852055203,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 111187050, 95540882, 126532986, 126532986, 126532986, 126532986, 95540882, 95540882, 95540882, 95540882, 66677553, 103378366, 100452563, 149269403, 162879417],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3540986, 4147740, 3084519, 3084519, 3084519, 3084519, 4147740, 4147740, 4147740, 4147740, 6032742, 3816567, 3940197, 2582069, 2355518]⟩,
⟨58946,110797788464,16369720512,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 122697843, 96262062, 139632488, 139632488, 139632488, 139632488, 96262062, 96262062, 96262062, 96262062, 70352072, 104290628, 101339006, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3191853, 4117267, 2781277, 2781277, 2781277, 2781277, 4117267, 4117267, 4117267, 4117267, 5704855, 3780673, 3902741, 2570206, 2341615]⟩,
⟨51784,111205553574,11073087752,0,0,0,0,[105788652, 105788652, 105788652, 105788652, 105788652, 128131397, 128131397, 146945236, 128131397, 128131397, 112591605, 97735247, 128131397, 128131397, 128131397, 128131397, 97735247, 97735247, 97735247, 97735247, 67125920, 105142089, 102578712, 149356368, 163948136],[3728609, 3728609, 3728609, 3728609, 3728609, 3039784, 3039784, 2620757, 3039784, 3039784, 3492171, 4055018, 3039784, 3039784, 3039784, 3039784, 4055018, 4055018, 4055018, 4055018, 5992062, 3751080, 3850357, 2580622, 2337728]⟩,
⟨46746,110581632622,8691146886,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 122726253, 122726253, 133663588, 122726253, 122726253, 136891323, 95481128, 155784940, 155784940, 155784940, 155784940, 95481128, 95481128, 95481128, 95481128, 74882969, 103358207, 100432974, 150860916, 162860960],[2912298, 2912298, 2912298, 2912298, 2912298, 3191058, 3191058, 2912298, 3191058, 3191058, 2841447, 4150265, 2473612, 2473612, 2473612, 2473612, 4150265, 4150265, 4150265, 4150265, 5345591, 3817419, 3941025, 2555577, 2355825]⟩,
⟨49416,110581632622,10574072664,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122726253, 122726253, 133663588, 122726253, 122726253, 119363717, 95481128, 135838190, 135838190, 135838190, 135838190, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3191058, 3191058, 2912298, 3191058, 3191058, 3285166, 4150265, 2864564, 2864564, 2864564, 2864564, 4150265, 4150265, 4150265, 4150265, 5795921, 3817419, 3941025, 2573642, 2355825]⟩,
⟨48940,111346419174,11041695052,0,0,0,0,[132898641, 132898641, 132898641, 132898641, 132898641, 128919170, 128919170, 139270344, 128919170, 128919170, 129123699, 98244170, 146945236, 146945236, 146945236, 146945236, 98244170, 98244170, 98244170, 98244170, 72403359, 104290398, 101338783, 150379974, 163714432],[2929089, 2929089, 2929089, 2929089, 2929089, 3017736, 3017736, 2789226, 3017736, 3017736, 3012012, 4033513, 2620757, 2620757, 2620757, 2620757, 4033513, 4033513, 4033513, 4033513, 5541631, 3780681, 3902750, 2563583, 2341619]⟩,
⟨54848,110616629626,13373076425,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 125041764, 95481128, 142299915, 142299915, 142299915, 142299915, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3126254, 4150265, 2722725, 2722725, 2722725, 2722725, 4150265, 4150265, 4150265, 4150265, 5645317, 3817419, 3941025, 2567790, 2355825]⟩,
⟨50132,113472496773,10089311894,0,0,0,0,[132815680, 132815680, 132815680, 132815680, 132815680, 146887662, 146887662, 170456466, 146887662, 146887662, 129073108, 105300116, 146887662, 146887662, 146887662, 146887662, 105300116, 105300116, 105300116, 105300116, 72387209, 109475469, 106377107, 150376841, 164792731],[2930910, 2930910, 2930910, 2930910, 2930910, 2622021, 2622021, 2229391, 2622021, 2622021, 3013428, 3745588, 2622021, 2622021, 2622021, 2622021, 3745588, 3745588, 3745588, 3745588, 5542916, 3600473, 3708157, 2563635, 2323669]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 124332497, 104938021, 141492755, 141492755, 141492755, 141492755, 104938021, 104938021, 104938021, 104938021, 70873893, 106548760, 103533229, 150083320, 164549798],[3126252, 3126252, 3126252, 3126252, 3126252, 2740443, 2740443, 2522409, 2740443, 2740443, 3146104, 3758173, 2740443, 2740443, 2740443, 2740443, 3758173, 3758173, 3758173, 3758173, 5663333, 3702191, 3810024, 2568521, 2327713]⟩]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 111091708348214628 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 111091708348214628 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 111091708348214628 ≤ 113621372162715194 := by decide +kernel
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
  | none => ![1220544869395,132172163096,21145358800,457754314]
  | some i => match i.val with
    | 1 => ![440467563418,123282104215,18358931755,406356056]
    | 3 => ![415724972652,123282104215,18358931755,432056320]
    | 4 => ![415724972652,123282104215,18358931755,432056320]
    | 5 => ![1071753231741,112892241033,18328924266,535740634]
    | 7 => ![1190496177241,112892241033,18328924266,535740634]
    | 9 => ![1001534081501,112906860259,18328924266,563839060]
    | 10 => ![1172989062321,112996319710,18708331866,525121978]
    | 12 => ![1001534081501,112892241033,20229713093,563839060]
    | 13 => ![1375986777821,112892241033,18328924266,535740634]
    | 15 => ![1108680326261,112892241033,18328924266,535740634]
    | 16 => ![1108949809101,112906860259,18328924266,535740634]
    | 17 => ![1197915231841,112892241033,18328924266,535740634]
    | 18 => ![1063384869395,113091543828,19204240866,529411097]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123281324212,18357856043,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 109273199, 109273199, 133784840, 109273199, 109273199, 126826202, 96000129, 144330640, 144330640, 144330640, 144330640, 96000129, 96000129, 96000129, 96000129, 67388104, 127199363, 123599381, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 3607503, 3607503, 2909637, 3607503, 3607503, 3076312, 4128335, 2678149, 2678149, 2678149, 2678149, 4128335, 4128335, 4128335, 4128335, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,123281324212,18357856043,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 107899529, 107899529, 133784840, 107899529, 107899529, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3655245, 3655245, 2909637, 3655245, 3655245, 3110095, 4166943, 2708302, 2708302, 2708302, 2708302, 4166943, 4166943, 4166943, 4166943, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,123281324212,18357856043,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 107899529, 107899529, 133784840, 107899529, 107899529, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199363, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3655245, 3655245, 2909637, 3655245, 3655245, 3110095, 4166943, 2708302, 2708302, 2708302, 2708302, 4166943, 4166943, 4166943, 4166943, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,112891461030,12327294602,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422441, 123422441, 133784840, 123422441, 123422441, 145006297, 107168382, 165019935, 165019935, 165019935, 165019935, 107168382, 107168382, 107168382, 107168382, 73191624, 127199362, 123599381, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2909637, 3171574, 3171574, 2663318, 3680656, 2319887, 2319887, 2319887, 2319887, 3680656, 3680656, 3680656, 3680656, 5478908, 3065869, 3166622, 2390250, 2169350]⟩,
⟨49888,112891461030,10239739691,0,0,0,0,[114470738, 114470738, 114470738, 114470738, 114470738, 123422441, 123422441, 133784840, 123422441, 123422441, 150799194, 107168382, 171612363, 171612363, 170456466, 171612363, 107168382, 107168382, 107168382, 107168382, 75040854, 127199363, 123599381, 161151613, 175429710],[3426861, 3426861, 3426861, 3426861, 3426861, 3171574, 3171574, 2909637, 3171574, 3171574, 2556605, 3680656, 2215436, 2215436, 2229391, 2215436, 3680656, 3680656, 3680656, 3680656, 5334674, 3065869, 3166622, 2384279, 2169350]⟩,
⟨53272,112906080256,13370235169,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841373, 123841373, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199363, 123599381, 160580834, 175429710],[4115609, 4115609, 4115609, 4115609, 4115609, 3159849, 3159849, 2909637, 3159849, 3159849, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5565923, 3065869, 3166622, 2393780, 2169350]⟩,
⟨58946,112995539707,15883339164,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149945107, 108533158, 170456466, 170640395, 170456466, 170456466, 108533158, 108533158, 108533158, 108533158, 74768209, 127345713, 124046795, 161098731, 175851274],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 2570822, 3633223, 2229391, 2227171, 2229391, 2229391, 3633223, 3633223, 3633223, 3633223, 5353526, 3061773, 3154100, 2385159, 2164260]⟩,
⟨51784,112891461030,10696925884,0,0,0,0,[96301307, 96301307, 96301307, 96301307, 96301307, 123422442, 123422442, 147661536, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199362, 125841252, 160580834, 176247657],[4115609, 4115609, 4115609, 4115609, 4115609, 3171574, 3171574, 2608834, 3171574, 3171574, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5565923, 3065869, 3103878, 2393780, 2159475]⟩,
⟨46746,112891461030,8193170431,0,0,0,0,[132306361, 132306361, 132306361, 132306361, 132306361, 123422442, 123422442, 133784840, 123422442, 123422442, 151161141, 107168382, 181910524, 170456466, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 77929574, 127199363, 123599381, 161711906, 175429710],[2942090, 2942090, 2942090, 2942090, 2942090, 3171574, 3171574, 2909637, 3171574, 3171574, 2550580, 3680656, 2091108, 2229391, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5134935, 3065869, 3166622, 2374953, 2169350]⟩,
⟨49416,112891461030,10076537703,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133784840, 123422442, 123422442, 146807789, 107168382, 167070068, 167070068, 167070068, 167070068, 107168382, 107168382, 107168382, 107168382, 73766703, 127199363, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2909637, 3171574, 3171574, 2623774, 3680656, 2285761, 2285761, 2285761, 2285761, 3680656, 3680656, 3680656, 3680656, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,112906080256,10717268364,0,0,0,0,[106629731, 106629731, 106629731, 106629731, 106629731, 123841373, 123841373, 133784840, 123841373, 123841373, 146820929, 107168383, 167085022, 167085022, 167085022, 167085022, 107168383, 107168383, 107168383, 107168383, 73770898, 127199363, 123599381, 160905294, 175429710],[3699377, 3699377, 3699377, 3699377, 3699377, 3159849, 3159849, 2909637, 3159849, 3159849, 2623486, 3680656, 2285512, 2285512, 2285512, 2285512, 3680656, 3680656, 3680656, 3680656, 5432815, 3065869, 3166622, 2388379, 2169350]⟩,
⟨54848,112891461030,12866293513,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 151161141, 107168382, 170456466, 172024265, 172024265, 170456466, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2909637, 3171574, 3171574, 2550580, 3680656, 2229391, 2210463, 2210463, 2229391, 3680656, 3680656, 3680656, 3680656, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,113090763825,10172571061,0,0,0,0,[102248492, 102248492, 102248492, 102248492, 102248492, 129133696, 129133696, 140174012, 129133696, 129133696, 144598035, 109452383, 164555325, 164555325, 164555325, 164555325, 109452383, 109452383, 109452383, 109452383, 73061297, 127479613, 124631593, 160767660, 176402284],[3864310, 3864310, 3864310, 3864310, 3864310, 3011732, 3011732, 2769390, 3011732, 3011732, 2672280, 3601275, 2327621, 2327621, 2327621, 2327621, 3601275, 3601275, 3601275, 3601275, 5489278, 3058025, 3137733, 2390670, 2157608]⟩,
⟨65075,132171383093,21144232591,0,0,0,0,[117360035, 117360035, 117360035, 117360035, 117360035, 138223181, 138223181, 154124246, 138223181, 138223181, 152265127, 115255930, 173280623, 173280623, 173280623, 173280623, 115255930, 115255930, 115255930, 115255930, 75508815, 130581036, 126885346, 161242378, 176795184],[3341243, 3341243, 3341243, 3341243, 3341243, 2812212, 2812212, 2501256, 2812212, 2812212, 2532203, 3400131, 2195296, 2195296, 2195296, 2195296, 3400131, 3400131, 3400131, 3400131, 5302317, 2979962, 3074657, 2382768, 2152865]⟩]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 117025740431649007 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 117025740431649007 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 117025740431649007 ≤ 119555404246149573 := by decide +kernel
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
  | none => ![1452973783402,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467315847,123355710055,18342320235,406356291]
    | 3 => ![436927793841,123355710055,18342320235,409865369]
    | 4 => ![436927793841,123355710055,18342320235,409865369]
    | 5 => ![1397627503662,100512438671,18312312747,482148837]
    | 7 => ![1410164745862,100512438671,18312312747,477373154]
    | 9 => ![1293568062342,100516355454,18328924047,522250655]
    | 10 => ![1529516179642,100693597509,19080628347,446624201]
    | 12 => ![1385864451496,100782681709,21325106021,486629696]
    | 13 => ![1820454356122,100512438671,18312312747,468126937]
    | 15 => ![1461173477482,100512438671,18312312747,468126937]
    | 16 => ![1569149689662,102013945913,19991981333,426418735]
    | 17 => ![1577561924262,100512438671,18312312747,468126937]
    | 18 => ![1745920051496,103402706819,23486329845,386394795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 127199363, 123599381, 159603249, 175429710],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 3142428, 4207895, 2737162, 2737162, 2737162, 2737162, 4207895, 4207895, 4207895, 4207895, 5998233, 3065869, 3166622, 2410053, 2169350]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 127199363, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 127199362, 123599381, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 3065869, 3166622, 2384581, 2169350]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168383, 170463967, 170463967, 170463967, 170456466, 107168383, 107168383, 107168383, 107168383, 75142637, 127199362, 123599381, 161171355, 175429710],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 2573402, 3680656, 2229301, 2229301, 2229301, 2229391, 3680656, 3680656, 3680656, 3680656, 5327637, 3065869, 3166622, 2383950, 2169350]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 127204870, 123618970, 160819163, 175448167],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 2683171, 3678579, 2337020, 2337020, 2337020, 2337020, 3678579, 3678579, 3678579, 3678579, 5468150, 3065715, 3166074, 2389813, 2169127]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 170456466, 177090198, 177090198, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2229391, 2149303, 2149303, 2229391, 3584602, 3584602, 3584602, 3584602, 5199117, 3058739, 3141265, 2377949, 2159044]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 127579366, 127152578, 161097953, 176675651],[3552037, 3552037, 3552037, 3552037, 3552037, 2999255, 2999255, 2475740, 2999255, 2999255, 2593136, 3495872, 2251724, 2251724, 2251724, 2251724, 3495872, 3495872, 3495872, 3495872, 5353804, 3055234, 3067178, 2385172, 2154308]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 169806158, 107168383, 193242650, 193242650, 193242650, 170456466, 107168383, 107168383, 107168383, 107168383, 81532247, 127199363, 123599381, 162410676, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2240216, 3680656, 1954297, 1954297, 1954297, 2229391, 3680656, 3680656, 3680656, 3680656, 4896768, 3065869, 3166622, 2363321, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2229391, 2195111, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5272709, 3065869, 3166622, 2381386, 2169350]⟩,
⟨48940,102013165910,12983114553,0,0,0,0,[125531925, 125531925, 125531925, 125531925, 125531925, 135080394, 135080394, 145926265, 135080394, 135080394, 157546195, 113211500, 179290579, 179290579, 179290579, 179290579, 113211500, 113211500, 113211500, 113211500, 77618575, 129238181, 125580497, 161651585, 177133864],[3112536, 3112536, 3112536, 3112536, 3112536, 2881198, 2881198, 2643124, 2881198, 2881198, 2444295, 3470626, 2122738, 2122738, 2122738, 2122738, 3470626, 3470626, 3470626, 3470626, 5156439, 3009439, 3111176, 2375957, 2148776]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729132, 123729132, 157956599, 107168383, 179757626, 170456466, 170456466, 170456466, 107168382, 107168382, 107168383, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2229391, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 3065869, 3166622, 2375534, 2169350]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 129701191, 162185537, 177575790],[2780376, 2780376, 2780376, 2780376, 2780376, 2610771, 2610771, 2217608, 2610771, 2610771, 2300744, 3105562, 2229391, 2004255, 2004255, 2229391, 3105562, 3105562, 3105562, 3105562, 4966090, 2984137, 2999276, 2367069, 2143441]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 129127288, 125472742, 161300664, 176843424],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 2538638, 3482050, 2200607, 2200607, 2200607, 2200607, 3482050, 3482050, 3482050, 3482050, 5281539, 3011912, 3114192, 2381798, 2152282]⟩]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 115813212654736910 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 115813212654736910 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 115813212654736910 ≤ 118259886656189686 := by decide +kernel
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
  | none => ![811155967096,112260226834,19779616675,541605135]
  | some i => match i.val with
    | 1 => ![440467522996,125565171267,17843684407,406863627]
    | 3 => ![440467522996,125565171267,17843684407,406863627]
    | 4 => ![440467522996,125565171267,17843684407,406863627]
    | 5 => ![757044136342,91668606951,17813676919,623547295]
    | 7 => ![910790767096,93043141919,19193894459,565210180]
    | 9 => ![716307865462,91719107214,17837919685,623544588]
    | 10 => ![828644137842,95395825754,19779526975,541605055]
    | 12 => ![663453567096,91668606951,18247606519,667799455]
    | 13 => ![1024314171302,91668606951,17813676919,623547295]
    | 15 => ![829279110922,91668606951,17813676919,623547295]
    | 16 => ![634772422302,91746402785,17813676919,699343842]
    | 17 => ![835221637922,91685547109,17813676919,623544588]
    | 18 => ![651983238522,91668606951,18221798119,679332663]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 3598630, 3598630, 2992192, 3598630, 3598630, 4117994, 4150265, 3598630, 3598630, 3598630, 3598630, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3509409, 2410231, 2169350]⟩,
⟨66736,125564391264,17842608695,135946601,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 3598630, 3598630, 2992192, 3598630, 3598630, 4117994, 4150265, 3598630, 3598630, 3598630, 3598630, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3509409, 2410231, 2169350]⟩,
⟨66736,125564391264,17842608695,135946601,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 109528488, 109528488, 130023911, 109528488, 109528488, 96244859, 95481128, 109528488, 109528488, 109528488, 109528488, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 112095597, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 3598630, 3598630, 2992192, 3598630, 3598630, 4117994, 4150265, 3598630, 3598630, 3598630, 3598630, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3509409, 2410231, 2169350]⟩,
⟨53888,91667826948,17035425647,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 130023911, 118912828, 118912828, 110219299, 95481128, 125431668, 125431668, 125431668, 125431668, 95481128, 95481128, 95481128, 95481128, 64814475, 110846351, 111602123, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2992192, 3297785, 3297785, 3574621, 4150265, 3115341, 3115341, 3115341, 3115341, 4150265, 4150265, 4150265, 4150265, 6210644, 3552827, 3526560, 2395828, 2169350]⟩,
⟨49888,93042361916,14540010052,0,0,0,0,[112443253, 112443253, 112443253, 112443253, 112443253, 129687917, 129687917, 140100816, 129687917, 129687917, 117719877, 100447085, 133967469, 133967469, 133967469, 133967469, 100447085, 100447085, 100447085, 100447085, 67208838, 112726311, 113723587, 160922210, 176530197],[3497327, 3497327, 3497327, 3497327, 3497327, 2999567, 2999567, 2770997, 2999567, 2999567, 3331172, 3940429, 2905628, 2905628, 2905628, 2905628, 3940429, 3940429, 3940429, 3940429, 5984539, 3487489, 3452828, 2388098, 2156064]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 108231976, 95481128, 123170056, 123170056, 123170056, 123170056, 95481128, 95481128, 95481128, 95481128, 64180074, 110348245, 111922456, 160334755, 175429710],[4499655, 4499655, 4499655, 4499655, 4499655, 3257283, 3257283, 2992192, 3257283, 3257283, 3643690, 4150265, 3178637, 3178637, 3178637, 3178637, 4150265, 4150265, 4150265, 4150265, 6275746, 3570139, 3515427, 2397876, 2169350]⟩,
⟨58946,95395045751,19778480619,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 129406794, 129406794, 144178889, 129406794, 129406794, 113712322, 102456783, 129406794, 129406794, 129406794, 129406794, 102456783, 102456783, 102456783, 102456783, 65929531, 111721849, 114382427, 160674078, 176324830],[3862064, 3862064, 3862064, 3862064, 3862064, 3005738, 3005738, 2681480, 3005738, 3005738, 3453220, 3855509, 3005738, 3005738, 3005738, 3005738, 3855509, 3855509, 3855509, 3855509, 6100610, 3522399, 3429930, 2392228, 2158543]⟩,
⟨51784,91667826948,15432370767,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 118912827, 118912828, 133191276, 118912828, 118912828, 105653454, 95481128, 120235648, 120235648, 120235648, 120235648, 95481128, 95481128, 95481128, 95481128, 63356948, 109701959, 111602123, 160175102, 175911854],[4874444, 4874444, 4874444, 4874444, 4874444, 3297785, 3297785, 2922666, 3297785, 3297785, 3733308, 4150265, 3260763, 3260763, 3260763, 3260763, 4150265, 4150265, 4150265, 4150265, 6360215, 3592601, 3526560, 2400534, 2163529]⟩,
⟨46746,91667826948,12768778742,0,0,0,0,[126458483, 126458483, 126458483, 126458483, 126458483, 118912827, 118912827, 130023911, 118912827, 118912827, 123258143, 95481128, 140270120, 140270120, 140270120, 140270120, 95481128, 95481128, 95481128, 95481128, 68976784, 111602123, 111602123, 161265119, 175429710],[3086604, 3086604, 3086604, 3086604, 3086604, 3297785, 3297785, 2992192, 3297785, 3297785, 3176172, 4150265, 2767281, 2767281, 2767281, 2767281, 4150265, 4150265, 4150265, 4150265, 5824134, 3526560, 3526560, 2382390, 2169350]⟩,
⟨49416,91667826948,14648089390,0,0,0,0,[102380079, 102380079, 102380079, 102380079, 102380079, 118912827, 118912827, 130023911, 118912827, 118912827, 113743308, 95481128, 129442057, 129442057, 129442057, 129442057, 95481128, 95481128, 95481128, 95481128, 65939422, 111602123, 111602123, 160675996, 175429710],[3858750, 3858750, 3858750, 3858750, 3858750, 3297785, 3297785, 2992192, 3297785, 3297785, 3452143, 4150265, 3004964, 3004964, 3004964, 3004964, 4150265, 4150265, 4150265, 4150265, 6099712, 3526560, 3526560, 2392196, 2169350]⟩,
⟨48940,91745622782,15118876640,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 118643332, 118643332, 130023911, 118643332, 118643332, 104254254, 95481128, 118643332, 118643332, 118643332, 118643332, 95481128, 95481128, 95481128, 95481128, 62910290, 109351261, 112095597, 160088469, 175429710],[5104695, 5104695, 5104695, 5104695, 5104695, 3305327, 3305327, 2992192, 3305327, 3305327, 3781937, 4150265, 3305327, 3305327, 3305327, 3305327, 4150265, 4150265, 4150265, 4150265, 6406051, 3604789, 3509409, 2401976, 2169350]⟩,
⟨54848,91684767106,17590683230,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 130023911, 119398268, 119398268, 114033215, 95481128, 129771976, 129771976, 129771976, 129771976, 95481128, 95481128, 95481128, 95481128, 66031967, 111709578, 111709578, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2992192, 3284199, 3284199, 3442067, 4150265, 2997722, 2997722, 2997722, 2997722, 4150265, 4150265, 4150265, 4150265, 6091316, 3522826, 3522826, 2391897, 2169350]⟩,
⟨50132,91667826948,14845093767,0,0,0,0,[80491693, 80491693, 80491693, 80491693, 80491693, 118912828, 118912828, 133002899, 118912828, 118912828, 105093883, 95481128, 119598846, 119598846, 119598846, 119598846, 95481128, 95481128, 95481128, 95481128, 63178320, 109561707, 111602123, 160140456, 175883178],[4958628, 4958628, 4958628, 4958628, 4958628, 3297785, 3297785, 2926801, 3297785, 3297785, 3752756, 4150265, 3278585, 3278585, 3278585, 3278585, 4150265, 4150265, 4150265, 4150265, 6378545, 3597475, 3526560, 2401111, 2163875]⟩,
⟨57995,112259446831,19778529406,0,0,0,0,[100142655, 100142655, 100142655, 100142655, 100142655, 128435888, 128435888, 144178889, 128435888, 128435888, 112859167, 102456783, 128435888, 128435888, 128435888, 128435888, 102456783, 102456783, 102456783, 102456783, 65657183, 111508013, 114382427, 160621253, 176281110],[3953292, 3953292, 3953292, 3953292, 3953292, 3031262, 3031262, 2681480, 3031262, 3031262, 3482871, 3855509, 3031262, 3031262, 3031262, 3031262, 3855509, 3855509, 3855509, 3855509, 6125319, 3529831, 3429930, 2393107, 2159071]⟩]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 107456171059492953 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 107456171059492953 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 107456171059492953 ≤ 109902845060945729 := by decide +kernel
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
  | none => ![1128983669396,113046568489,19631197935,497643126]
  | some i => match i.val with
    | 1 => ![440467522995,123556834866,18296929967,407526438]
    | 3 => ![440467522995,123556834866,18296929967,407526438]
    | 4 => ![440467522995,123556834866,18296929967,407526438]
    | 5 => ![1071753231742,91823254502,18266922479,524752960]
    | 7 => ![1138194869396,93230365682,19679859095,493425855]
    | 9 => ![1001534081502,91837873729,18328924379,563839060]
    | 10 => ![1172989269396,92578332293,20403062633,477499526]
    | 12 => ![996235669396,92028743238,18991153379,566788396]
    | 13 => ![1376060935262,91823254502,18266922479,509544318]
    | 15 => ![1108680326262,91823254502,18266922479,509544318]
    | 16 => ![1111891277202,91823254502,18266922479,509544318]
    | 17 => ![1197915231842,91823254502,18266922479,509544318]
    | 18 => ![1197802869396,93827131034,20900691623,468810446]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353501, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 4207684, 4150265, 3678870, 3678870, 3678870, 3678870, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 4207684, 4150265, 3678870, 3678870, 3678870, 3678870, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 4207684, 4150265, 3678870, 3678870, 3678870, 3678870, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422441, 133332273, 123422442, 123422442, 113603304, 95481128, 129282729, 129282729, 129282729, 129282729, 95481128, 95481128, 95481128, 95481128, 66542346, 112203008, 115173299, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2919571, 3171574, 3171574, 3457009, 4150265, 3008461, 3008461, 3008461, 3008461, 4150265, 4150265, 4150265, 4150265, 6045009, 3505676, 3402443, 2390250, 2169350]⟩,
⟨49888,93229585679,14499448373,0,0,0,0,[109441754, 109441754, 109441754, 109441754, 109441754, 132971458, 132971458, 143647998, 132971458, 132971458, 116844663, 100564777, 132971458, 132971458, 132971458, 132971458, 100564777, 100564777, 100564777, 100564777, 67577065, 113015428, 116839873, 160993631, 176589309],[3601644, 3601644, 3601644, 3601644, 3601644, 2927491, 2927491, 2693134, 2927491, 2927491, 3355667, 3935456, 2927491, 2927491, 2927491, 2927491, 3935456, 3935456, 3935456, 3935456, 5951130, 3477441, 3355801, 2386909, 2155350]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841372, 123841372, 110177639, 95533945, 125384257, 125384257, 125384257, 125384257, 95533945, 95533945, 95533945, 95533945, 65448792, 111344392, 115246414, 160580834, 175498601],[4115609, 4115609, 4115609, 4115609, 4115609, 3159849, 3159849, 2909637, 3159849, 3159849, 3576069, 4148034, 3116668, 3116668, 3116668, 3116668, 4148034, 4148034, 4148034, 4148034, 6145551, 3535518, 3400397, 2393780, 2168518]⟩,
⟨58946,92577552290,20402016277,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133003330, 133003330, 148730244, 133003330, 133003330, 118542114, 98209094, 134903189, 134903189, 134903189, 134903189, 98209094, 98209094, 98209094, 98209094, 68118931, 113440881, 116523531, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 2926791, 2926791, 2591044, 2926791, 2926791, 3308160, 4034995, 2885088, 2885088, 2885088, 2885088, 4034995, 4034995, 4034995, 4034995, 5901967, 3462654, 3364654, 2385159, 2154300]⟩,
⟨51784,91880669446,15384881071,0,0,0,0,[95791824, 95791824, 95791824, 95791824, 95791824, 125090086, 125090086, 138618627, 125090086, 125090086, 109919144, 95691377, 125090086, 125090086, 125090086, 125090086, 95691377, 95691377, 95691377, 95691377, 65366274, 111279603, 115543606, 160564829, 176234411],[4137137, 4137137, 4137137, 4137137, 4137137, 3124901, 3124901, 2803532, 3124901, 3124901, 3585053, 4141381, 3124901, 3124901, 3124901, 3124901, 4141381, 4141381, 4141381, 4141381, 6154019, 3537770, 3392080, 2394047, 2159635]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422441, 123422441, 128449016, 95481128, 146177434, 146177434, 146177434, 146177434, 95481128, 95481128, 95481128, 95481128, 71281451, 115461775, 115173299, 161712130, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3030895, 4150265, 2637611, 2637611, 2637611, 2637611, 4150265, 4150265, 4150265, 4150265, 5630903, 3394370, 3402443, 2374949, 2169350]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 115404796, 95481128, 131332862, 131332862, 131332862, 131332862, 95481128, 95481128, 95481128, 95481128, 67117425, 112654537, 115173299, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2919571, 3171574, 3171574, 3395964, 4150265, 2963459, 2963459, 2963459, 2963459, 4150265, 4150265, 4150265, 4150265, 5992833, 3489983, 3402443, 2388393, 2169350]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422442, 123422442, 133332273, 123422442, 123422442, 115561450, 95481128, 131511137, 131511137, 131511137, 131511137, 95481128, 95481128, 95481128, 95481128, 67167433, 112693801, 115173299, 160914179, 175429710],[3689546, 3689546, 3689546, 3689546, 3689546, 3171574, 3171574, 2919571, 3171574, 3171574, 3391580, 4150265, 2959546, 2959546, 2959546, 2959546, 4150265, 4150265, 4150265, 4150265, 5988295, 3488619, 3402443, 2388231, 2169350]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 119758147, 95481128, 136287059, 136287059, 136287059, 136287059, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3274127, 4150265, 2854711, 2854711, 2854711, 2854711, 4150265, 4150265, 4150265, 4150265, 5866747, 3452061, 3402443, 2383906, 2169350]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 136280811, 136280811, 152559187, 136280811, 136280811, 119752657, 102720787, 136280811, 136280811, 136280811, 136280811, 102720787, 102720787, 102720787, 102720787, 68505366, 113744294, 118279534, 161173683, 176738329],[3402443, 3402443, 3402443, 3402443, 3402443, 2854849, 2854849, 2527308, 2854849, 2854849, 3274280, 3844353, 2854849, 2854849, 2854849, 2854849, 3844353, 3844353, 3844353, 3844353, 5866906, 3452109, 3315509, 2383912, 2153551]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 116395289, 100292523, 132460061, 132460061, 132460061, 132460061, 100292523, 100292523, 100292523, 100292523, 67433614, 112902796, 116750619, 160965808, 176566281],[3632427, 3632427, 3632427, 3632427, 3632427, 2938716, 2938716, 2705261, 2938716, 2938716, 3368243, 3946960, 2938716, 2938716, 2938716, 2938716, 3946960, 3946960, 3946960, 3946960, 5964145, 3481355, 3358299, 2387372, 2155628]⟩]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 109644010548212693 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 109644010548212693 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 109644010548212693 ≤ 112090684549665469 := by decide +kernel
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
  | none => ![1049733769023,94538693319,18697741226,537009665]
  | some i => match i.val with
    | 1 => ![440467522996,123556834866,18296929967,407526438]
    | 3 => ![440467522996,123556834866,18296929967,407526438]
    | 4 => ![440467522996,123556834866,18296929967,407526438]
    | 5 => ![1071753231743,91823254502,18266922479,524752960]
    | 7 => ![1149944069397,93048212959,19496910727,488046824]
    | 9 => ![1007758009503,91837873729,18328924379,560374604]
    | 10 => ![1172989269397,92578332293,20403062633,477499526]
    | 12 => ![997629269397,91953981417,18994288979,566012702]
    | 13 => ![1376060935263,91823254502,18266922479,509544318]
    | 15 => ![1108680326263,91823254502,18266922479,509544318]
    | 16 => ![1111891277203,91823254502,18266922479,509544318]
    | 17 => ![1197915231843,91823254502,18266922479,509544318]
    | 18 => ![1217732869397,93047830919,22078892905,461831598]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 4291462, 4150265, 3744503, 3744503, 3744503, 3744503, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 4291462, 4150265, 3744503, 3744503, 3744503, 3744503, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 92556737, 95481129, 105331334, 105331334, 105331334, 105331334, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 4291462, 4150265, 3744503, 3744503, 3744503, 3744503, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 111943903, 95481128, 127394300, 127394300, 127394300, 127394300, 95481129, 95481128, 95481128, 95481128, 66542346, 112203008, 115173299, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2919571, 3171574, 3171574, 3514682, 4150265, 3060413, 3060413, 3060413, 3060413, 4150265, 4150265, 4150265, 4150265, 6045009, 3505676, 3402443, 2390250, 2169350]⟩,
⟨49888,93047432956,14538911421,0,0,0,0,[110571478, 110571478, 110571478, 110571478, 110571478, 131735323, 131735323, 142312611, 131735323, 131735323, 115758446, 99906691, 131735323, 131735323, 131735323, 131735323, 99906691, 99906691, 99906691, 99906691, 67760039, 113159092, 116624132, 161029121, 176618682],[3562381, 3562381, 3562381, 3562381, 3562381, 2954625, 2954625, 2722447, 2954625, 2954625, 3386067, 3963263, 2954625, 2954625, 2954625, 2954625, 3963263, 3963263, 3963263, 3963263, 5934529, 3472448, 3361839, 2386318, 2154996]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95533945, 123841372, 123841372, 123841372, 123841372, 95533945, 95533945, 95533945, 95533945, 65545720, 111420497, 115246414, 160599634, 175498601],[4090321, 4090321, 4090321, 4090321, 4090321, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4148034, 3159849, 3159849, 3159849, 3159849, 4148034, 4148034, 4148034, 4148034, 6135605, 3532873, 3400397, 2393467, 2168518]⟩,
⟨58946,92577552290,20402016277,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133003330, 133003330, 148730244, 133003330, 133003330, 116882713, 98209094, 133014760, 133014760, 133014760, 133014760, 98209094, 98209094, 98209094, 98209094, 68118931, 113440881, 116523531, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 2926791, 2926791, 2591044, 2926791, 2926791, 3354602, 4034995, 2926540, 2926540, 2926540, 2926540, 4034995, 4034995, 4034995, 4034995, 5901967, 3462654, 3364654, 2385159, 2154300]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[95925816, 95925816, 95925816, 95925816, 95925816, 123279022, 123279022, 138641513, 123279022, 123279022, 108327727, 95481129, 123279022, 123279022, 123279022, 123279022, 95481129, 95481129, 95481129, 95481129, 65387976, 111296642, 115461775, 160569038, 176237895],[4131475, 4131475, 4131475, 4131475, 4131475, 3175588, 3175588, 2803030, 3175588, 3175588, 3640363, 4150265, 3175588, 3175588, 3175588, 3175588, 4150265, 4150265, 4150265, 4150265, 6151792, 3537177, 3394370, 2393977, 2159593]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 126789616, 95481128, 144289004, 144289004, 144289004, 144289004, 95481129, 95481129, 95481128, 95481128, 71281451, 115461775, 115173299, 161712130, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3077336, 4150265, 2679063, 2679063, 2679063, 2679063, 4150265, 4150265, 4150265, 4150265, 5630903, 3394370, 3402443, 2374949, 2169350]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 113745396, 95481128, 129444432, 129444432, 129444432, 129444432, 95481128, 95481129, 95481129, 95481129, 67117425, 112654537, 115173299, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2919571, 3171574, 3171574, 3452070, 4150265, 3004912, 3004912, 3004912, 3004912, 4150265, 4150265, 4150265, 4150265, 5992833, 3489983, 3402443, 2388393, 2169350]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422441, 123422441, 133332273, 123422441, 123422441, 113902049, 95481128, 129622707, 129622707, 129622707, 129622707, 95481128, 95481128, 95481128, 95481128, 67167433, 112693801, 115173299, 160914179, 175429710],[3689546, 3689546, 3689546, 3689546, 3689546, 3171574, 3171574, 2919571, 3171574, 3171574, 3446626, 4150265, 3000998, 3000998, 3000998, 3000998, 4150265, 4150265, 4150265, 4150265, 5988295, 3488619, 3402443, 2388231, 2169350]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 118098747, 95481128, 134398629, 134398629, 134398629, 134398629, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3320569, 4150265, 2896164, 2896164, 2896164, 2896164, 4150265, 4150265, 4150265, 4150265, 5866747, 3452061, 3402443, 2383906, 2169350]⟩,
⟨50132,93047050916,14544273420,0,0,0,0,[117089639, 117089639, 117089639, 117089639, 117089639, 135498862, 135498862, 161159704, 135498862, 135498862, 119065543, 99905311, 135498862, 135498862, 135498862, 135498862, 99905311, 99905311, 99905311, 99905311, 68815743, 113987989, 117183718, 161233884, 176788154],[3348811, 3348811, 3348811, 3348811, 3348811, 2872013, 2872013, 2384144, 2872013, 2872013, 3293511, 3963321, 2872013, 2872013, 2872013, 2872013, 3963321, 3963321, 3963321, 3963321, 5838745, 3443639, 3346178, 2382910, 2152950]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 110869670, 96944817, 126171801, 126171801, 126171801, 126171801, 96944817, 96944817, 96944817, 96944817, 66199425, 111933760, 115653140, 160726426, 175881827],[3919774, 3919774, 3919774, 3919774, 3919774, 3094627, 3094627, 2854375, 3094627, 3094627, 3552017, 4088417, 3094627, 3094627, 3094627, 3094627, 4088417, 4088417, 4088417, 4088417, 6076122, 3515034, 3389014, 2391357, 2163892]⟩]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 107207272985644623 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 107207272985644623 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 107207272985644623 ≤ 109582116256256035 := by decide +kernel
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
  | none => ![1087522281661,91823254502,18103791116,516628672]
  | some i => match i.val with
    | 1 => ![440467522994,124279671851,18133798604,407526438]
    | 3 => ![440467522994,124279671851,18133798604,407526438]
    | 4 => ![440467522994,124279671851,18133798604,407526438]
    | 5 => ![1185375672221,91823254502,18103791116,516628672]
    | 7 => ![1300786498821,93791003247,19166794616,486878288]
    | 9 => ![1205461082421,91837873729,18165793016,516005769]
    | 10 => ![1251636069395,93227267356,20259447694,457043328]
    | 12 => ![1109579269395,91823254502,19083045116,516625987]
    | 13 => ![1376255929601,91823254502,18103791116,516628672]
    | 15 => ![1108680326261,91823254502,18103791116,516628672]
    | 16 => ![1119631460001,91823254502,18103791116,516628672]
    | 17 => ![1197915231841,91823254502,18103791116,516628672]
    | 18 => ![1232252869395,92480070097,19359060716,488751205]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124278891848,18132722892,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353501, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4200666, 4200666, 3054881, 4200666, 4200666, 4814757, 4150265, 4200666, 4200666, 4200666, 4200666, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨66736,124278891848,18132722892,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4200666, 4200666, 3054881, 4200666, 4200666, 4814757, 4150265, 4200666, 4200666, 4200666, 4200666, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨66736,124278891848,18132722892,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 94355146, 94355146, 127591959, 94355146, 94355146, 82911743, 95481129, 94355146, 94355146, 94355146, 94355146, 95481129, 95481129, 95481129, 95481129, 60353501, 107343770, 115173299, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4200666, 4200666, 3054881, 4200666, 4200666, 4814757, 4150265, 4200666, 4200666, 4200666, 4200666, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3402443, 2410231, 2169350]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[113978375, 113978375, 113978375, 113978375, 113978375, 122726252, 122726252, 133332273, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481129, 95481128, 95481128, 95481128, 68311832, 113592338, 115173299, 161136146, 175429710],[3443973, 3443973, 3443973, 3443973, 3443973, 3191058, 3191058, 2919571, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5884465, 3457390, 3402443, 2384537, 2169350]⟩,
⟨49888,93790223244,14377987288,0,0,0,0,[125075574, 125075574, 125075574, 125075574, 125075574, 129133696, 129133696, 141091419, 129133696, 129133696, 113472345, 99304881, 129133696, 129133696, 129133696, 129133696, 99304881, 99304881, 99304881, 99304881, 70109173, 115003540, 116426840, 161484756, 176610825],[3125307, 3125307, 3125307, 3125307, 3125307, 3011732, 3011732, 2749252, 3011732, 3011732, 3461560, 3988693, 3011732, 3011732, 3011732, 3011732, 3988693, 3988693, 3988693, 3988693, 5724182, 3408343, 3367360, 2378734, 2155091]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[115257608, 115257608, 115257608, 115257608, 115257608, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95533945, 123841372, 123841372, 123841372, 123841372, 95533945, 95533945, 95533945, 95533945, 68624632, 113837937, 115246414, 161196816, 175498601],[3400084, 3400084, 3400084, 3400084, 3400084, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4148034, 3159849, 3159849, 3159849, 3159849, 4148034, 4148034, 4148034, 4148034, 5856085, 3448854, 3400397, 2383527, 2168518]⟩,
⟨58946,93226487353,20258401338,0,0,0,0,[120349574, 120349574, 120349574, 120349574, 120349574, 126404937, 126404937, 148872700, 126404937, 126404937, 111074531, 100553584, 126404937, 126404937, 126404937, 126404937, 100553584, 100553584, 100553584, 100553584, 69343733, 114402547, 117683958, 161336292, 176872912],[3257574, 3257574, 3257574, 3257574, 3257574, 3088102, 3088102, 2588673, 3088102, 3088102, 3544897, 3935929, 3088102, 3088102, 3088102, 3088102, 3935929, 3935929, 3935929, 3935929, 5790841, 3429231, 3332177, 2381205, 2151926]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[106690247, 106690247, 106690247, 106690247, 106690247, 118518140, 118518140, 140480109, 118518140, 118518140, 104144245, 95481128, 118518140, 118518140, 118518140, 118518140, 95481128, 95481128, 95481128, 95481128, 67131421, 112665526, 115709699, 160907195, 176517770],[3697274, 3697274, 3697274, 3697274, 3697274, 3308831, 3308831, 2762671, 3308831, 3308831, 3785760, 4150265, 3308831, 3308831, 3308831, 3308831, 4150265, 4150265, 4150265, 4150265, 5991563, 3489601, 3387431, 2388348, 2156214]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422442, 123422442, 117154137, 95481128, 133323645, 133323645, 133323645, 133323645, 95481128, 95481128, 95481128, 95481128, 71284488, 115709699, 115173299, 161712719, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3347005, 4150265, 2919760, 2919760, 2919760, 2919760, 4150265, 4150265, 4150265, 4150265, 5630661, 3387431, 3402443, 2374939, 2169350]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118468245, 118468245, 133332273, 118468245, 118468245, 104100401, 95481128, 118468245, 118468245, 118468245, 118468245, 95481129, 95481128, 95481128, 95481128, 67117425, 112654537, 115173299, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3310227, 3310227, 2919571, 3310227, 3310227, 3787284, 4150265, 3310227, 3310227, 3310227, 3310227, 4150265, 4150265, 4150265, 4150265, 5992833, 3489983, 3402443, 2388393, 2169350]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[107656818, 107656818, 107656818, 107656818, 107656818, 119076231, 119076231, 133332273, 119076231, 119076231, 104634651, 95481128, 119076231, 119076231, 119076231, 119076231, 95481128, 95481128, 95481128, 95481128, 67287970, 112788443, 115173299, 160937559, 175429710],[3663680, 3663680, 3663680, 3663680, 3663680, 3293212, 3293212, 2919571, 3293212, 3293212, 3768716, 4150265, 3293212, 3293212, 3293212, 3293212, 4150265, 4150265, 4150265, 4150265, 5977359, 3485329, 3402443, 2387842, 2169350]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 108453752, 95481128, 123422442, 123422442, 123422442, 123422442, 95481128, 95481128, 95481128, 95481128, 68507118, 113745670, 115173299, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3635983, 4150265, 3171574, 3171574, 3171574, 3171574, 4150265, 4150265, 4150265, 4150265, 5866747, 3452061, 3402443, 2383906, 2169350]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 125328803, 125328803, 142494823, 125328803, 125328803, 110128910, 97854089, 125328803, 125328803, 125328803, 125328803, 97854089, 97854089, 97854089, 97854089, 69041869, 114165535, 116633283, 161277743, 176824454],[3309736, 3309736, 3309736, 3309736, 3309736, 3118220, 3118220, 2718447, 3118220, 3118220, 3577762, 4049996, 3118220, 3118220, 3118220, 3118220, 4049996, 4049996, 4049996, 4049996, 5818229, 3437468, 3361583, 2382180, 2152511]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[104569414, 104569414, 104569414, 104569414, 104569414, 117293586, 117293586, 133332273, 117293586, 117293586, 103068205, 95481128, 117293586, 117293586, 117293586, 117293586, 95481128, 95481128, 95481128, 95481128, 66787923, 112395826, 115173299, 160840570, 175429710],[3770984, 3770984, 3770984, 3770984, 3770984, 3343103, 3343103, 2919571, 3343103, 3343103, 3829673, 4150265, 3343103, 3343103, 3343103, 3343103, 4150265, 4150265, 4150265, 4150265, 6022728, 3498975, 3402443, 2389457, 2169350]⟩]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 106367251418804019 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 106367251418804019 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 106367251418804019 ≤ 108713493680398961 := by decide +kernel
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
  | none => ![1452973885197,111476029485,19927630687,462054310]
  | some i => match i.val with
    | 1 => ![440467512573,123355710055,18342320235,406356291]
    | 3 => ![436928027542,123355710055,18342320235,409865369]
    | 4 => ![436928027542,123355710055,18342320235,409865369]
    | 5 => ![1397627369328,100512438671,18312313272,482148837]
    | 7 => ![1410164611528,100512438671,18312313272,477373154]
    | 9 => ![1293567928008,100516355454,18328924572,522250655]
    | 10 => ![1529516376368,100693597509,19080627972,446623836]
    | 12 => ![1382875485197,100907503555,21361240035,487768166]
    | 13 => ![1820454221788,100512438671,18312313272,468126572]
    | 15 => ![1461173343148,100512438671,18312313272,468126572]
    | 16 => ![1614171728968,102018395286,19546467972,436204343]
    | 17 => ![1577562120988,100512438671,18312313272,468126572]
    | 18 => ![1745919885197,103402706819,23692219043,386394795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 123213799, 119726616, 154358917, 169722927],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 3142428, 4207895, 2737162, 2737162, 2737162, 2737162, 4207895, 4207895, 4207895, 4207895, 5998233, 3177413, 3275009, 2497350, 2241602]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 123213798, 119726616, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 3177413, 3275009, 2471878, 2241602]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170456466, 107168382, 107168382, 107168382, 107168382, 75142637, 123213798, 119726616, 155927022, 169722927],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 2573402, 3680656, 2229301, 2229301, 2229301, 2229391, 3680656, 3680656, 3680656, 3680656, 5327637, 3177413, 3275009, 2471247, 2241602]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 123217694, 119746205, 155574830, 169741384],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 2683171, 3678579, 2337020, 2337020, 2337020, 2337020, 3678579, 3678579, 3678579, 3678579, 5468150, 3177304, 3274461, 2477110, 2241294]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2149303, 2229391, 2149303, 2149303, 3584602, 3584602, 3584602, 3584602, 5199117, 3172371, 3249652, 2465246, 2227941]⟩,
⟨51784,100906723552,13370976122,0,0,0,0,[110629983, 110629983, 110629983, 110629983, 110629983, 130571224, 130571224, 155920956, 130571224, 130571224, 148458759, 112374728, 168948903, 168948903, 168948903, 168948903, 112374728, 112374728, 112374728, 112374728, 74717649, 123606713, 123322440, 155844592, 170961395],[3560347, 3560347, 3560347, 3560347, 3560347, 2980178, 2980178, 2471348, 2980178, 2980178, 2595563, 3499708, 2254486, 2254486, 2254486, 2254486, 3499708, 3499708, 3499708, 3499708, 5357481, 3166417, 3174373, 2472619, 2223295]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729132, 169806158, 107168382, 193242650, 193242650, 170456466, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 123213799, 119726616, 157166343, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2240216, 3680656, 1954297, 1954297, 2229391, 1954297, 3680656, 3680656, 3680656, 3680656, 4896768, 3177413, 3275009, 2450618, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 123213799, 119726616, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2195111, 2195111, 2195111, 2229391, 3680656, 3680656, 3680656, 3680656, 5272709, 3177413, 3275009, 2468682, 2241602]⟩,
⟨48940,102017615283,12982189035,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 159742611, 111607789, 170456466, 181790142, 170456466, 181790142, 111607789, 111607789, 111607789, 111607789, 78319724, 124711559, 121181987, 156543246, 171094210],[3011732, 3011732, 3011732, 3011732, 3011732, 2947322, 2947322, 2714557, 2947322, 2947322, 2407733, 3526363, 2229391, 2092561, 2229391, 2092561, 3526363, 3526363, 3526363, 3526363, 5107958, 3135495, 3234278, 2460990, 2221692]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2229391, 2117100, 2117100, 2117100, 3680656, 3680656, 3680656, 3680656, 5147380, 3177413, 3275009, 2462830, 2241602]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 172935400, 147545180, 147545180, 166169974, 125781098, 189104604, 170456466, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 126071236, 156941204, 171869006],[2780376, 2780376, 2780376, 2780376, 2780376, 2610771, 2610771, 2199463, 2610771, 2610771, 2300744, 3105562, 2004255, 2229391, 2004255, 2004255, 3105562, 3105562, 3105562, 3105562, 4966090, 3096963, 3097442, 2454365, 2212338]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 170456466, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 125141724, 121599977, 156056331, 171136641],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 2538638, 3482050, 2200607, 2200607, 2229391, 2200607, 3482050, 3482050, 3482050, 3482050, 5281539, 3123456, 3222579, 2469095, 2221180]⟩]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 113783417930427314 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 113783417930427314 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 113783417930427314 ≤ 116230091931880090 := by decide +kernel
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
  | none => ![1452973896239,111476029485,19927630687,462054310]
  | some i => match i.val with
    | 1 => ![440467528550,123355710055,18342320235,406356291]
    | 3 => ![436928038584,123355710055,18342320235,409865369]
    | 4 => ![436928038584,123355710055,18342320235,409865369]
    | 5 => ![1397627385305,100512438671,18312313297,482148837]
    | 7 => ![1410164627505,100512438671,18312313297,477373154]
    | 9 => ![1293567943985,100516355454,18328924597,522250655]
    | 10 => ![1529516392345,100693597509,19080627997,446624154]
    | 12 => ![1385864296239,100782681709,21325076205,486629696]
    | 13 => ![1820454237765,100512438671,18312313297,468126572]
    | 15 => ![1461173359125,100512438671,18312313297,468126572]
    | 16 => ![1581183933365,102416997598,19873128397,429033891]
    | 17 => ![1577562136965,100512438671,18312313297,468126572]
    | 18 => ![1745919896239,103402706819,23486300029,386394795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 123213798, 119726616, 148053490, 162860960],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 3142428, 4207895, 2737162, 2737162, 2737162, 2737162, 4207895, 4207895, 4207895, 4207895, 5998233, 3177413, 3275009, 2602309, 2355825]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213799, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168383, 107168383, 74947391, 123213799, 119726616, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 3177413, 3275009, 2576837, 2355825]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 149790076, 107168382, 170463967, 170463967, 170456466, 170463967, 107168382, 107168382, 107168382, 107168382, 75142637, 123213798, 119726616, 149621595, 162860960],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 2573402, 3680656, 2229301, 2229301, 2229391, 2229301, 3680656, 3680656, 3680656, 3680656, 5327637, 3177413, 3275009, 2576207, 2355825]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 123217694, 119746205, 149269403, 162879417],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 2683171, 3678579, 2337020, 2337020, 2337020, 2337020, 3678579, 3678579, 3678579, 3678579, 5468150, 3177304, 3274461, 2582069, 2355518]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2149303, 2149303, 2149303, 2149303, 3584602, 3584602, 3584602, 3584602, 5199117, 3172371, 3249652, 2570206, 2341615]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 123279813, 149548193, 164106900],[3552037, 3552037, 3552037, 3552037, 3552037, 2999255, 2999255, 2475740, 2999255, 2999255, 2593136, 3495872, 2251724, 2251724, 2251724, 2251724, 3495872, 3495872, 3495872, 3495872, 5353804, 3169891, 3175566, 2577429, 2335086]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 193242650, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 123213798, 119726616, 150860916, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2240216, 3680656, 1954297, 1954297, 1954297, 1954297, 3680656, 3680656, 3680656, 3680656, 4896768, 3177413, 3275009, 2555577, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 123213799, 119726616, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2229391, 2195111, 2195111, 2195111, 3680656, 3680656, 3680656, 3680656, 5272709, 3177413, 3275009, 2573642, 2355825]⟩,
⟨48940,102416217595,12899275363,0,0,0,0,[126494678, 126494678, 126494678, 126494678, 126494678, 134275186, 134275186, 145056405, 134275186, 134275186, 158133297, 112782828, 179958712, 179958712, 179958712, 179958712, 112782828, 112782828, 112782828, 112782828, 77805992, 125107993, 121567200, 150138176, 164595199],[3085591, 3085591, 3085591, 3085591, 3085591, 2898873, 2898873, 2662218, 2898873, 2898873, 2434522, 3485525, 2114672, 2114672, 2114672, 2114672, 3485525, 3485525, 3485525, 3485525, 5143480, 3124400, 3223497, 2567608, 2326957]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 123213799, 119726616, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2117100, 2117100, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 3177413, 3275009, 2567790, 2355825]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2780376, 2780376, 2780376, 2780376, 2780376, 2610771, 2610771, 2217608, 2610771, 2610771, 2300744, 3105562, 2229391, 2004255, 2004255, 2229391, 3105562, 3105562, 3105562, 3105562, 4966090, 3096963, 3104237, 2559325, 2320102]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 170456466, 170456466, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 125141724, 121599977, 149750904, 164274674],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 2538638, 3482050, 2229391, 2229391, 2200607, 2200607, 3482050, 3482050, 3482050, 3482050, 5281539, 3123456, 3222579, 2574054, 2332293]⟩]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 111777189130481514 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 111777189130481514 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 111777189130481514 ≤ 114223863131934290 := by decide +kernel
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
  | none => ![1459688870108,100555205037,18183066371,459994673]
  | some i => match i.val with
    | 1 => ![440467756696,125530280470,17851558635,406356315]
    | 3 => ![440467756696,125530280470,17851558635,406356315]
    | 4 => ![440467756696,125530280470,17851558635,406356315]
    | 5 => ![1397627369328,100512438671,17821551671,482148837]
    | 7 => ![1468162019748,100622727230,18424755971,457395479]
    | 9 => ![1417713110588,100512438671,17838162971,474497935]
    | 10 => ![1529516376368,100651123272,18616484206,446623939]
    | 12 => ![1385115885197,100781276645,19640804658,486914793]
    | 13 => ![1821041191168,100512438671,17821551671,468126572]
    | 15 => ![1461173343148,100512438671,17821551671,468126572]
    | 16 => ![1605003022268,102410541735,19377076571,429150071]
    | 17 => ![1577562120988,100512438671,17821551671,468126572]
    | 18 => ![1745919885197,103402706819,22995554562,403733883]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168383, 107168383, 107168383, 74947391, 123213798, 119726616, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 3177413, 3275009, 2471878, 2241602]⟩,
⟨49888,100621947227,12897907009,0,0,0,0,[117452916, 117452916, 117452916, 117452916, 117452916, 126642222, 126642222, 138066541, 126642222, 126642222, 152619490, 109338183, 173683894, 173683894, 173683894, 173683894, 109338183, 109338183, 109338183, 109338183, 76045853, 123323487, 120437942, 156102209, 170393154],[3338643, 3338643, 3338643, 3338643, 3338643, 3081462, 3081462, 2815651, 3081462, 3081462, 2526304, 3605244, 2190427, 2190427, 2190427, 2190427, 3605244, 3605244, 3605244, 3605244, 5265184, 3174343, 3255101, 2468331, 2230445]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 150158328, 107168383, 170456466, 170883044, 170883044, 170456466, 107168382, 107168383, 107168383, 107168383, 75260192, 123213798, 119746205, 155949823, 169741384],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2567272, 3680656, 2229391, 2224241, 2224241, 2229391, 3680656, 3680656, 3680656, 3680656, 5319508, 3177413, 3274461, 2470868, 2241294]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109896842, 177090198, 177090198, 177090198, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 123351728, 120632647, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3585828, 2149303, 2149303, 2149303, 2149303, 3585828, 3585828, 3585828, 3585828, 5199117, 3173553, 3249652, 2465246, 2227941]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 146945236, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 123481173, 121872353, 155851359, 170966996],[3554118, 3554118, 3554118, 3554118, 3554118, 3210499, 3210499, 2620757, 3210499, 3210499, 2593744, 3496833, 2252416, 2252416, 2252416, 2252416, 3496833, 3496833, 3496833, 3496833, 5354704, 3169930, 3214956, 2472507, 2223228]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 193275227, 193275227, 193275227, 193275227, 107168383, 107168383, 107168383, 107168383, 81541385, 123213798, 119726616, 157168116, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2239740, 3680656, 1953903, 1953903, 1953903, 1953903, 3680656, 3680656, 3680656, 3680656, 4896225, 3177413, 3275009, 2450588, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168382, 107168383, 107168383, 107168383, 75937018, 123213798, 119726616, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2195111, 2195111, 2195111, 2229391, 3680656, 3680656, 3680656, 3680656, 5272709, 3177413, 3275009, 2468682, 2241602]⟩,
⟨48940,102409761732,12900618253,0,0,0,0,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 181281110, 181281110, 181281110, 112763797, 112763797, 112763797, 112763797, 78176936, 125101572, 121560961, 156515551, 171451288],[3032261, 3032261, 3032261, 3032261, 3032261, 2899658, 2899658, 2663066, 2899658, 2899658, 2415179, 3486186, 2098707, 2098707, 2098707, 2098707, 3486186, 3486186, 3486186, 3486186, 5117831, 3124580, 3223671, 2461451, 2217381]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 170456466, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2229391, 2117100, 2117100, 3680656, 3680656, 3680656, 3680656, 5147380, 3177413, 3275009, 2462830, 2241602]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 156941204, 171869006],[2780376, 2780376, 2780376, 2780376, 2780376, 2727927, 2727927, 2217608, 2727927, 2727927, 2300744, 3105562, 2229391, 2004255, 2004255, 2004255, 3105562, 3105562, 3105562, 3105562, 4966090, 3096963, 3104237, 2454365, 2212338]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171801, 126171802, 152206122, 108009761, 173213473, 173213473, 173213473, 170456466, 108009761, 108009761, 108009761, 108009761, 75913897, 123256332, 120152930, 156076615, 170124610],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 2533185, 3651414, 2196106, 2196106, 2196106, 2229391, 3651414, 3651414, 3651414, 3651414, 5274308, 3176223, 3263078, 2468757, 2234915]⟩]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 111780312536072955 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 111780312536072955 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 111780312536072955 ≤ 114155155806684367 := by decide +kernel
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
  | none => ![1459688886085,100555205037,18183066397,459994673]
  | some i => match i.val with
    | 1 => ![440467767738,125530280470,17851558635,406356315]
    | 3 => ![440467767738,125530280470,17851558635,406356315]
    | 4 => ![440467767738,125530280470,17851558635,406356315]
    | 5 => ![1397627385305,100512438671,17821551697,482148837]
    | 7 => ![1468162035725,100622727230,18424755997,457395479]
    | 9 => ![1417713126565,100512438671,17838162997,474497935]
    | 10 => ![1529516392345,100651123272,18616484206,446623939]
    | 12 => ![1385115896239,100781276645,20956692028,486914793]
    | 13 => ![1821040876085,100512438671,17821551697,468126572]
    | 15 => ![1461173359125,100512438671,17821551697,468126572]
    | 16 => ![1605003038245,102410541735,19377076597,429150071]
    | 17 => ![1577562136965,100512438671,17821551697,468126572]
    | 18 => ![1745919896239,103402706819,22995538428,403733883]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168383, 169767924, 169767924, 169767924, 169767924, 107168382, 107168383, 107168383, 107168383, 74947391, 123213798, 119726616, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 3177413, 3275009, 2576837, 2355825]⟩,
⟨49888,100621947227,12897907009,0,0,0,0,[117452916, 117452916, 117452916, 117452916, 117452916, 126642222, 126642222, 138066541, 126642222, 126642222, 152619490, 109338183, 173683894, 173683894, 170456466, 173683894, 109338183, 109338183, 109338183, 109338183, 76045853, 123323487, 120437942, 149796782, 163531187],[3338643, 3338643, 3338643, 3338643, 3338643, 3081462, 3081462, 2815651, 3081462, 3081462, 2526304, 3605244, 2190427, 2190427, 2229391, 2190427, 3605244, 3605244, 3605244, 3605244, 5265184, 3174343, 3255101, 2573291, 2344669]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 150158328, 107168383, 170456466, 170456466, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 75260192, 123213799, 119746205, 149644396, 162879417],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2567272, 3680656, 2229391, 2229391, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5319508, 3177413, 3274461, 2575827, 2355518]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109896842, 177090198, 177090198, 170456466, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 123351728, 120632647, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3585828, 2149303, 2149303, 2229391, 2149303, 3585828, 3585828, 3585828, 3585828, 5199117, 3173553, 3249652, 2570206, 2341615]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 156550368, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 123481173, 123424126, 149545932, 164105029],[3554118, 3554118, 3554118, 3554118, 3554118, 3210499, 3210499, 2460871, 3210499, 3210499, 2593744, 3496833, 2252416, 2252416, 2252416, 2252416, 3496833, 3496833, 3496833, 3496833, 5354704, 3169930, 3171527, 2577466, 2335117]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 193275227, 193275227, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 81541385, 123213798, 119726616, 150862688, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2239740, 3680656, 1953903, 1953903, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 4896225, 3177413, 3275009, 2555548, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 170456466, 173295900, 173295900, 107168382, 107168383, 107168382, 107168382, 75937018, 123213798, 119726616, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2229391, 2229391, 2195111, 2195111, 3680656, 3680656, 3680656, 3680656, 5272709, 3177413, 3275009, 2573642, 2355825]⟩,
⟨48940,102409761732,12900618253,0,0,0,0,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 170456466, 170456466, 170456466, 112763797, 112763797, 112763797, 112763797, 78176936, 125101572, 121560961, 150210124, 164589321],[3032261, 3032261, 3032261, 3032261, 3032261, 2899658, 2899658, 2663066, 2899658, 2899658, 2415179, 3486186, 2098707, 2229391, 2229391, 2229391, 3486186, 3486186, 3486186, 3486186, 5117831, 3124580, 3223671, 2566410, 2327055]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 123213799, 119726616, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2117100, 2117100, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 3177413, 3275009, 2567790, 2355825]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2780376, 2780376, 2780376, 2780376, 2780376, 2727927, 2727927, 2217608, 2727927, 2727927, 2300744, 3105562, 2229391, 2004255, 2004255, 2229391, 3105562, 3105562, 3105562, 3105562, 4966090, 3096963, 3104237, 2559325, 2320102]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 152206122, 108009761, 173213473, 173213473, 170456466, 173213473, 108009761, 108009761, 108009761, 108009761, 75913897, 123256332, 120152930, 149771188, 163262643],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 2533185, 3651414, 2196106, 2196106, 2229391, 2196106, 3651414, 3651414, 3651414, 3651414, 5274308, 3176223, 3263078, 2573717, 2349139]⟩]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 109774083708319425 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 109774083708319425 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 109774083708319425 ≤ 112148926978930837 := by decide +kernel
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
  | none => ![1314289982565,100512438671,17812151781,513893518]
  | some i => match i.val with
    | 1 => ![440467767738,125571931608,17842158719,406356315]
    | 3 => ![440467767738,125571931608,17842158719,406356315]
    | 4 => ![440467767738,125571931608,17842158719,406356315]
    | 5 => ![1417946523865,100512438671,17812151781,474409022]
    | 7 => ![1486924530165,101130310930,18318507081,456414927]
    | 9 => ![1438031934065,100516355454,17828763081,467661869]
    | 10 => ![1529516392345,100693597509,18607084291,446624155]
    | 12 => ![1385864296239,100782681709,20940409745,486629696]
    | 13 => ![1821052132125,100512438671,17812151781,468126573]
    | 15 => ![1461173359125,100512438671,17812151781,468126573]
    | 16 => ![1614461091385,102301646510,19278435381,431108999]
    | 17 => ![1577562136965,100512438671,17812151781,468126573]
    | 18 => ![1745919896239,103402706819,22986138513,407398659]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 75263826, 123213799, 119726616, 149645101, 162860960],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 2567083, 3680656, 2224085, 2224085, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5319257, 3177413, 3275009, 2575816, 2355825]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 153534821, 108989807, 170456466, 174725559, 170456466, 174725559, 108989807, 108989807, 108989807, 108989807, 76338049, 123828308, 120323733, 149853456, 163423577],[3296635, 3296635, 3296635, 3296635, 3296635, 3083880, 3083880, 2831168, 3083880, 3083880, 2511068, 3617352, 2229391, 2177851, 2229391, 2177851, 3617352, 3617352, 3617352, 3617352, 5244980, 3160215, 3258298, 2572347, 2346460]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 170456466, 172011120, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 123217694, 119746205, 149705771, 162879417],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 2550772, 3678579, 2229391, 2210622, 2210622, 2229391, 3678579, 3678579, 3678579, 3678579, 5297628, 3177304, 3274461, 2574806, 2355518]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920450, 155612677, 109932106, 177090198, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2149303, 2149303, 2149303, 2149303, 3584602, 3584602, 3584602, 3584602, 5199117, 3172371, 3249652, 2570206, 2341615]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 123416010, 149548193, 164106900],[3552037, 3552037, 3552037, 3552037, 3552037, 3240907, 3240907, 2461707, 3240907, 3240907, 2593136, 3495872, 2251724, 2251724, 2251724, 2251724, 3495872, 3495872, 3495872, 3495872, 5353804, 3169891, 3171754, 2577429, 2335086]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168383, 193275851, 193275851, 193275851, 193275851, 107168383, 107168382, 107168382, 107168382, 81541560, 123213799, 119726616, 150862722, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 1953896, 1953896, 1953896, 1953896, 3680656, 3680656, 3680656, 3680656, 4896214, 3177413, 3275009, 2555547, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 170456466, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 123213798, 119726616, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2229391, 2195111, 2195111, 2229391, 3680656, 3680656, 3680656, 3680656, 5272709, 3177413, 3275009, 2573642, 2355825]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 181806204, 181806204, 181806204, 170456466, 112442785, 112442785, 112442785, 112442785, 78324229, 124993269, 121455724, 150238693, 164490164],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2407498, 3497343, 2092367, 2092367, 2092367, 2229391, 3497343, 3497343, 3497343, 3497343, 5107647, 3127611, 3226617, 2565935, 2328706]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 170456466, 170456466, 107168383, 107168383, 107168382, 107168382, 77749586, 123213798, 119726616, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2117100, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 3177413, 3275009, 2567790, 2355825]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 171432456, 140934856, 140934856, 166169974, 125781098, 189104604, 170456466, 170456466, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 150635777, 165007039],[2780376, 2780376, 2780376, 2780376, 2780376, 2752689, 2752689, 2217608, 2752689, 2752689, 2300744, 3105562, 2004255, 2229391, 2229391, 2229391, 3105562, 3105562, 3105562, 3105562, 4966090, 3096963, 3104237, 2559325, 2320102]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 123213798, 119726616, 149331996, 162860960],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 2660980, 3680656, 2317870, 2317870, 2317870, 2317870, 3680656, 3680656, 3680656, 3680656, 5442471, 3177413, 3275009, 2581028, 2355825]⟩]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 109323721283584004 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 109323721283584004 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 109323721283584004 ≤ 111669963545178946 := by decide +kernel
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
  | none => ![1314289966588,100512438671,17812151757,513893518]
  | some i => match i.val with
    | 1 => ![440467756696,125571931608,17842158719,406356315]
    | 3 => ![440467756696,125571931608,17842158719,406356315]
    | 4 => ![440467756696,125571931608,17842158719,406356315]
    | 5 => ![1417946507888,100512438671,17812151757,474409022]
    | 7 => ![1486924514188,101130310930,18318507057,456414927]
    | 9 => ![1438031918088,100516355454,17828763057,467661868]
    | 10 => ![1529516376368,100693597509,18607084291,446623836]
    | 12 => ![1385864285197,100782681709,19289867655,486629696]
    | 13 => ![1821052116148,100512438671,17812151757,468126572]
    | 15 => ![1461173343148,100512438671,17812151757,468126572]
    | 16 => ![1614461075408,102301646510,19278435357,431108999]
    | 17 => ![1577562120988,100512438671,17812151757,468126572]
    | 18 => ![1745919885197,103402706819,22986154647,407398659]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213799, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 123213799, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170896000, 170896000, 107168382, 107168383, 107168383, 107168383, 75263826, 123213798, 119726616, 155950528, 169722927],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 2567083, 3680656, 2224085, 2224085, 2224085, 2224085, 3680656, 3680656, 3680656, 3680656, 5319257, 3177413, 3275009, 2470856, 2241602]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 153534821, 108989807, 170456466, 174725559, 174725559, 174725559, 108989807, 108989807, 108989807, 108989807, 76338049, 123828308, 120323733, 156158883, 170285544],[3296635, 3296635, 3296635, 3296635, 3296635, 3083880, 3083880, 2831168, 3083880, 3083880, 2511068, 3617352, 2229391, 2177851, 2177851, 2177851, 3617352, 3617352, 3617352, 3617352, 5244980, 3160215, 3258298, 2467388, 2232236]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 170456466, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 123217694, 119746205, 156011198, 169741384],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 2550772, 3678579, 2210622, 2229391, 2210622, 2229391, 3678579, 3678579, 3678579, 3678579, 5297628, 3177304, 3274461, 2469846, 2241294]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 170456466, 177090198, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 123393971, 120632647, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2229391, 2149303, 2149303, 2149303, 3584602, 3584602, 3584602, 3584602, 5199117, 3172371, 3249652, 2465246, 2227941]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 144452262, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 123482571, 121469597, 155853620, 170968867],[3552037, 3552037, 3552037, 3552037, 3552037, 3240907, 3240907, 2675480, 3240907, 3240907, 2593136, 3495872, 2251724, 2251724, 2251724, 2251724, 3495872, 3495872, 3495872, 3495872, 5353804, 3169891, 3226228, 2472469, 2223205]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 193275851, 193275851, 193275851, 193275851, 107168382, 107168382, 107168382, 107168382, 81541560, 123213798, 119726616, 157168149, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 1953896, 1953896, 1953896, 1953896, 3680656, 3680656, 3680656, 3680656, 4896214, 3177413, 3275009, 2450588, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 173295900, 170456466, 170456466, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 123213798, 119726616, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2195111, 2229391, 2229391, 2195111, 3680656, 3680656, 3680656, 3680656, 5272709, 3177413, 3275009, 2468682, 2241602]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 181806204, 181806204, 181806204, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 124993269, 121455724, 156544120, 171352131],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2407498, 3497343, 2092367, 2092367, 2092367, 2092367, 3497343, 3497343, 3497343, 3497343, 5107647, 3127611, 3226617, 2460975, 2218578]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 179757626, 179757626, 170456466, 170456466, 107168382, 107168383, 107168383, 107168382, 77749586, 123213798, 119726616, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2117100, 2117100, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 3177413, 3275009, 2462830, 2241602]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 170456466, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 126088337, 125828426, 156941204, 171869006],[2780376, 2780376, 2780376, 2780376, 2780376, 2752689, 2752689, 2229391, 2752689, 2752689, 2300744, 3105562, 2004255, 2004255, 2004255, 2004255, 3105562, 3105562, 3105562, 3105562, 4966090, 3096963, 3104237, 2454365, 2212338]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 123213798, 119726616, 155637423, 169722927],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 2660980, 3680656, 2317870, 2317870, 2317870, 2317870, 3680656, 3680656, 3680656, 3680656, 5442471, 3177413, 3275009, 2476068, 2241602]⟩]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 111329950040647051 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 111329950040647051 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 111329950040647051 ≤ 113676192302241993 := by decide +kernel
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
  | none => ![1459688673382,100555205037,18183065845,459994673]
  | some i => match i.val with
    | 1 => ![440467522995,125530280470,17851558635,406356315]
    | 3 => ![440467522995,125530280470,17851558635,406356315]
    | 4 => ![440467522995,125530280470,17851558635,406356315]
    | 5 => ![1397627503662,100512438671,17821551145,482148837]
    | 7 => ![1470924518722,100971442460,18353385445,456548033]
    | 9 => ![1417712913862,100512438671,17838162445,474497935]
    | 10 => ![1529516179642,100651123272,18616484206,446624202]
    | 12 => ![1385115753082,100781276645,20956721844,486914793]
    | 13 => ![1821040994442,100512438671,17821551145,468126938]
    | 15 => ![1461173477482,100512438671,17821551145,468126938]
    | 16 => ![1605003156602,101854946904,19377076945,429150071]
    | 17 => ![1577561924262,100512438671,17821551145,468126938]
    | 18 => ![1745920051496,103402706819,22995568244,403733883]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,125529500467,17850482923,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168383, 169767924, 169767924, 169767924, 169767924, 107168383, 107168382, 107168383, 107168383, 74947391, 127199362, 123599381, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 3065869, 3166622, 2384581, 2169350]⟩,
⟨49888,100970662457,12822358504,0,0,0,0,[117673911, 117673911, 117673911, 117673911, 117673911, 126795589, 126795589, 137545591, 126795589, 126795589, 152754256, 109081456, 170456466, 170456466, 173837261, 173837261, 109081456, 109081456, 109081456, 109081456, 76088874, 127844793, 124226544, 161354886, 176020637],[3332458, 3332458, 3332458, 3332458, 3332458, 3077169, 3077169, 2827086, 3077169, 3077169, 2524061, 3614167, 2229391, 2229391, 2188575, 2188575, 3614167, 3614167, 3614167, 3614167, 5262209, 3047805, 3149069, 2380895, 2162216]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841373, 123841372, 150158328, 107168382, 170883044, 170883044, 170883044, 170883044, 107168383, 107168383, 107168383, 107168383, 75260192, 127199363, 123618970, 161194155, 175448167],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2567272, 3680656, 2224241, 2224241, 2224241, 2224241, 3680656, 3680656, 3680656, 3680656, 5319508, 3065869, 3166074, 2383571, 2169127]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 155612677, 109896842, 170456466, 177090198, 177090198, 177090198, 109896842, 109896842, 109896842, 109896842, 77001350, 127394374, 124505412, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3585828, 2229391, 2149303, 2149303, 2149303, 3585828, 3585828, 3585828, 3585828, 5199117, 3060411, 3141265, 2377949, 2159044]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213, 110809213, 110809213, 110809213, 110809213, 122031613, 122031613, 156550368, 122031613, 122031613, 148568056, 112457460, 169073285, 169073285, 169073285, 169073285, 112457460, 112457460, 112457460, 112457460, 74752539, 127577390, 127296891, 161095692, 176673779],[3554118, 3554118, 3554118, 3554118, 3554118, 3210499, 3210499, 2460871, 3210499, 3210499, 2593744, 3496833, 2252416, 2252416, 2252416, 2252416, 3496833, 3496833, 3496833, 3496833, 5354704, 3055289, 3063139, 2385210, 2154331]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 169834784, 107168382, 170456466, 193275227, 193275227, 170456466, 107168382, 107168382, 107168382, 107168382, 81541385, 127199363, 123599381, 162412448, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2239740, 3680656, 2229391, 1953903, 1953903, 2229391, 3680656, 3680656, 3680656, 3680656, 4896225, 3065869, 3166622, 2363291, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 173295900, 173295900, 173295900, 173295900, 107168383, 107168382, 107168383, 107168383, 75937018, 127199363, 123599381, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2195111, 2195111, 2195111, 2195111, 3680656, 3680656, 3680656, 3680656, 5272709, 3065869, 3166622, 2381386, 2169350]⟩,
⟨48940,101854166901,13016188099,0,0,0,0,[128400200, 128400200, 128400200, 128400200, 128400200, 134239438, 134239438, 145017787, 134239438, 134239438, 159295314, 112763797, 181281110, 181281110, 170456466, 170456466, 112763797, 112763797, 112763797, 112763797, 78176936, 129087136, 125433726, 161759884, 177158072],[3032261, 3032261, 3032261, 3032261, 3032261, 2899658, 2899658, 2663066, 2899658, 2899658, 2415179, 3486186, 2098707, 2098707, 2229391, 2229391, 3486186, 3486186, 3486186, 3486186, 5117831, 3013035, 3115284, 2374154, 2148484]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 179757626, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 127199363, 123599381, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2117100, 2117100, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 3065869, 3166622, 2375534, 2169350]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 171432456, 142062932, 142062932, 166169974, 125781098, 170456466, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 129701191, 162185537, 177575790],[2780376, 2780376, 2780376, 2780376, 2780376, 2727927, 2727927, 2217608, 2727927, 2727927, 2300744, 3105562, 2229391, 2004255, 2004255, 2229391, 3105562, 3105562, 3105562, 3105562, 4966090, 2984137, 2999276, 2367069, 2143441]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 152206122, 108009761, 170456466, 170456466, 173213473, 170456466, 108009761, 108009761, 108009761, 108009761, 75913897, 127259499, 124025695, 161320947, 175831393],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 2533185, 3651414, 2229391, 2229391, 2196106, 2229391, 3651414, 3651414, 3651414, 3651414, 5274308, 3064186, 3154690, 2381460, 2164501]⟩]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 113810108673072779 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 113810108673072779 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 113810108673072779 ≤ 116184951943684191 := by decide +kernel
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
  | none => ![1314290100921,100512438671,17812151231,513893518]
  | some i => match i.val with
    | 1 => ![440467522994,125571931608,17842158719,406356315]
    | 3 => ![440467522994,125571931608,17842158719,406356315]
    | 4 => ![440467522994,125571931608,17842158719,406356315]
    | 5 => ![1417946311161,100512438671,17812151231,474409022]
    | 7 => ![1485681849281,100977158090,18350608631,456700715]
    | 9 => ![1438032052421,100516355454,17828762531,467662234]
    | 10 => ![1529516179641,100693597509,18607084291,446624202]
    | 12 => ![1385864451495,100782681709,20940439561,486629696]
    | 13 => ![1821052250481,100512438671,17812151231,468126938]
    | 15 => ![1461173477481,100512438671,17812151231,468126938]
    | 16 => ![1614460878681,101777926462,19278434831,431108999]
    | 17 => ![1577561924261,100512438671,17812151231,468126938]
    | 18 => ![1745920051495,103402706819,23359684345,407398659]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168382, 170896000, 170896000, 170456466, 170896000, 107168383, 107168383, 107168383, 107168383, 75263826, 127199362, 123599381, 161194860, 175429710],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 2567083, 3680656, 2224085, 2224085, 2229391, 2224085, 3680656, 3680656, 3680656, 3680656, 5319257, 3065869, 3166622, 2383559, 2169350]⟩,
⟨49888,100976378087,12821120223,0,0,0,0,[118854514, 118854514, 118854514, 118854514, 118854514, 126486829, 126486829, 137593930, 126486829, 126486829, 153474206, 109105278, 174656577, 174656577, 170456466, 174656577, 109105278, 109105278, 109105278, 109105278, 76318699, 127852830, 124234353, 161399462, 176027996],[3299417, 3299417, 3299417, 3299417, 3299417, 3085811, 3085811, 2826025, 3085811, 3085811, 2512077, 3613339, 2178684, 2178684, 2229391, 2178684, 3613339, 3613339, 3613339, 3613339, 5246318, 3047580, 3148851, 2380153, 2162127]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 172011120, 172011120, 170456466, 107228136, 107228136, 107228136, 107228136, 75576627, 127204870, 123618970, 161255531, 175448167],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 2550772, 3678579, 2210622, 2210622, 2210622, 2229391, 3678579, 3678579, 3678579, 3678579, 5297628, 3065715, 3166074, 2382549, 2169127]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 155612677, 109932106, 170456466, 177090198, 170456466, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 127454100, 124505412, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2229391, 2149303, 2229391, 2229391, 3584602, 3584602, 3584602, 3584602, 5199117, 3058739, 3141265, 2377949, 2159044]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 127579366, 127288775, 161097953, 176675651],[3552037, 3552037, 3552037, 3552037, 3552037, 3240907, 3240907, 2461707, 3240907, 3240907, 2593136, 3495872, 2251724, 2251724, 2251724, 2251724, 3495872, 3495872, 3495872, 3495872, 5353804, 3055234, 3063366, 2385172, 2154308]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729133, 133663588, 123729133, 123729133, 169835332, 107168382, 193275851, 193275851, 193275851, 170456466, 107168382, 107168382, 107168382, 107168383, 81541560, 127199363, 123599381, 162412482, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2239731, 3680656, 1953896, 1953896, 1953896, 2229391, 3680656, 3680656, 3680656, 3680656, 4896214, 3065869, 3166622, 2363291, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729132, 133663588, 123729133, 123729133, 152278552, 107168382, 170456466, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168382, 75937018, 127199362, 123599381, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2229391, 2195111, 2195111, 2195111, 3680656, 3680656, 3680656, 3680656, 5272709, 3065869, 3166622, 2381386, 2169350]⟩,
⟨48940,101777146459,13032209199,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 170456466, 170456466, 170456466, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 128978833, 125328489, 161788452, 177058914],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2407498, 3497343, 2229391, 2229391, 2229391, 2092367, 3497343, 3497343, 3497343, 3497343, 5107647, 3016067, 3118229, 2373678, 2149681]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 127199362, 123599381, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2117100, 2117100, 2117100, 3680656, 3680656, 3680656, 3680656, 5147380, 3065869, 3166622, 2375534, 2169350]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 174158851, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 130390842, 130141658, 162185537, 177575790],[2780376, 2780376, 2780376, 2780376, 2780376, 2752689, 2752689, 2184693, 2752689, 2752689, 2300744, 3105562, 2004255, 2004255, 2004255, 2229391, 3105562, 3105562, 3105562, 3105562, 4966090, 2984137, 2989607, 2367069, 2143441]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 127199362, 123599381, 160881756, 175429710],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 2660980, 3680656, 2317870, 2317870, 2317870, 2317870, 3680656, 3680656, 3680656, 3680656, 5442471, 3065869, 3166622, 2388771, 2169350]⟩]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 113359746632861356 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 113359746632861356 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 113359746632861356 ≤ 115705988894456298 := by decide +kernel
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
  | none => ![1452973885198,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467512574,123355710055,18342320235,406356291]
    | 3 => ![436928027543,123355710055,18342320235,409865369]
    | 4 => ![436928027543,123355710055,18342320235,409865369]
    | 5 => ![1397627369329,100512438671,18312313272,482148837]
    | 7 => ![1410164611529,100512438671,18312313272,477373154]
    | 9 => ![1293567928009,100516355454,18328924572,522250655]
    | 10 => ![1529516376369,100693597509,19080627972,446623510]
    | 12 => ![1359988285198,101863292561,21638029395,496486298]
    | 13 => ![1820454221789,100512438671,18312313272,473327030]
    | 15 => ![1461173343149,100512438671,18312313272,473327030]
    | 16 => ![1614171728969,102018395286,19546467972,436204343]
    | 17 => ![1577562120989,100512438671,18312313272,473327030]
    | 18 => ![1731391885198,103970784172,23852058179,384407283]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 115463910, 112196064, 154358917, 169722927],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 4084810, 4479164, 3567569, 3567569, 3567569, 3567569, 4479164, 4479164, 4479164, 4479164, 6246387, 3394310, 3505918, 2497350, 2241602]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 3218527, 3884618, 2805085, 2805085, 2805085, 2805085, 3884618, 3884618, 3884618, 3884618, 5545427, 3394310, 3505918, 2471878, 2241602]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 115463910, 112196064, 155927022, 169722927],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 3201409, 3884618, 2789806, 2789806, 2789806, 2789806, 3884618, 3884618, 3884618, 3884618, 5529891, 3394310, 3505918, 2471247, 2241602]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 115467806, 112215653, 155574830, 169741384],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3360605, 3882093, 2931899, 2931899, 2931899, 2931899, 3882093, 3882093, 3882093, 3882093, 5674377, 3394201, 3505237, 2477110, 2241294]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3779742, 2644356, 2644356, 2644356, 2644356, 3779742, 3779742, 3779742, 3779742, 5381991, 3389267, 3474428, 2465246, 2227941]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116118291, 155775459, 170904177],[3623983, 3623983, 3623983, 3623983, 3623983, 3008069, 3008069, 2437717, 3008069, 3008069, 3269918, 3589686, 2850955, 2850955, 2850955, 2850955, 3589686, 3589686, 3589686, 3589686, 5592069, 3356709, 3375996, 2473770, 2223986]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 133663588, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 115463910, 112196064, 157166343, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2912298, 3884618, 2369781, 2369781, 2369781, 2369781, 3884618, 3884618, 3884618, 3884618, 5065034, 3394310, 3505918, 2450618, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3394310, 3505918, 2468682, 2241602]⟩,
⟨48940,102017615283,12982189035,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 132308937, 106207297, 150570097, 150570097, 150570097, 150570097, 106207297, 106207297, 106207297, 106207297, 75727992, 116961671, 113651436, 156543246, 171094210],[3011732, 3011732, 3011732, 3011732, 3011732, 2947322, 2947322, 2714557, 2947322, 2947322, 2942034, 3714059, 2560418, 2560418, 2560418, 2560418, 3714059, 3714059, 3714059, 3714059, 5287162, 3352392, 3455336, 2460990, 2221692]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463910, 112196064, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3394310, 3505918, 2462830, 2241602]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 174102110, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 118903435, 118729174, 156897321, 171832686],[2805888, 2805888, 2805888, 2805888, 2805888, 2571234, 2571234, 2185378, 2571234, 2571234, 2816507, 3329294, 2452088, 2452088, 2452088, 2452088, 3329294, 3329294, 3329294, 3329294, 5160938, 3298048, 3302925, 2455096, 2212776]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 117391836, 114069425, 156056331, 171136641],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 3142960, 3669745, 2737636, 2737636, 2737636, 2737636, 3669745, 3669745, 3669745, 3669745, 5476842, 3340353, 3440809, 2469095, 2221180]⟩]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 111928268046441160 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 111928268046441160 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 111928268046441160 ≤ 114374942047893936 := by decide +kernel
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
  | none => ![1452973896239,111476029485,19927630687,462054272]
  | some i => match i.val with
    | 1 => ![440467528550,123923746437,18342320235,406356291]
    | 3 => ![436928038584,124232308729,18342320235,409865369]
    | 4 => ![436928038584,124232308729,18342320235,409865369]
    | 5 => ![1397627385305,100512438671,18312313297,482148837]
    | 7 => ![1410164627505,100512438671,18312313297,477373154]
    | 9 => ![1293567943985,100516355454,18328924597,522250655]
    | 10 => ![1529516392345,100693597509,19080627997,446623508]
    | 12 => ![1359988296239,101863292561,21638013261,496486298]
    | 13 => ![1820454237765,100512438671,18312313297,473327028]
    | 15 => ![1461173359125,100512438671,18312313297,473327028]
    | 16 => ![1581183933365,102416997598,19873128397,429033891]
    | 17 => ![1577562136965,100512438671,18312313297,473327028]
    | 18 => ![1731391896239,103970784172,22765275773,384407327]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 115463910, 112196064, 148053490, 162860960],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 4084810, 4479164, 3567569, 3567569, 3567569, 3567569, 4479164, 4479164, 4479164, 4479164, 6246387, 3394310, 3505918, 2602309, 2355825]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 3218527, 3884618, 2805085, 2805085, 2805085, 2805085, 3884618, 3884618, 3884618, 3884618, 5545427, 3394310, 3505918, 2576837, 2355825]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 115463910, 112196064, 149621595, 162860960],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 3201409, 3884618, 2789806, 2789806, 2789806, 2789806, 3884618, 3884618, 3884618, 3884618, 5529891, 3394310, 3505918, 2576207, 2355825]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 115467806, 112215653, 149269403, 162879417],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3360605, 3882093, 2931899, 2931899, 2931899, 2931899, 3882093, 3882093, 3882093, 3882093, 5674377, 3394201, 3505237, 2582069, 2355518]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3779742, 2644356, 2644356, 2644356, 2644356, 3779742, 3779742, 3779742, 3779742, 5381991, 3389267, 3474428, 2570206, 2341615]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116118291, 149470032, 164042210],[3623983, 3623983, 3623983, 3623983, 3623983, 3008069, 3008069, 2437717, 3008069, 3008069, 3269918, 3589686, 2850955, 2850955, 2850955, 2850955, 3589686, 3589686, 3589686, 3589686, 5592069, 3356709, 3375996, 2578730, 2336162]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729133, 123729133, 133663588, 123729133, 123729133, 142372483, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 115463910, 112196064, 150860916, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2721132, 3884618, 2369781, 2369781, 2369781, 2369781, 3884618, 3884618, 3884618, 3884618, 5065034, 3394310, 3505918, 2555577, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3394310, 3505918, 2573642, 2355825]⟩,
⟨48940,102416217595,12899275363,0,0,0,0,[126494678, 126494678, 126494678, 126494678, 126494678, 134275186, 134275186, 145056405, 134275186, 134275186, 130699623, 107382336, 148738667, 148738667, 148738667, 148738667, 107382336, 107382336, 107382336, 107382336, 75214260, 117358105, 114036649, 150138176, 164595199],[3085591, 3085591, 3085591, 3085591, 3085591, 2898873, 2898873, 2662218, 2898873, 2898873, 2977359, 3673220, 2590904, 2590904, 2590904, 2590904, 3673220, 3673220, 3673220, 3673220, 5322684, 3341297, 3441948, 2567608, 2326957]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463910, 112196064, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3394310, 3505918, 2567790, 2355825]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 166169509, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 118903435, 117447610, 150591894, 164970719],[2805888, 2805888, 2805888, 2805888, 2805888, 2571234, 2571234, 2300752, 2571234, 2571234, 2816507, 3329294, 2452088, 2452088, 2452088, 2452088, 3329294, 3329294, 3329294, 3329294, 5160938, 3298048, 3338792, 2560055, 2320707]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 117391836, 114069425, 149750904, 164274674],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 3142960, 3669745, 2737636, 2737636, 2737636, 2737636, 3669745, 3669745, 3669745, 3669745, 5476842, 3340353, 3440809, 2574054, 2332293]⟩]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 109982652700873335 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 109982652700873335 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 109982652700873335 ≤ 112429326702326111 := by decide +kernel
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
  | none => ![1452973896239,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467528550,123355710055,18342320235,406356291]
    | 3 => ![436928038584,123355710055,18342320235,409865369]
    | 4 => ![436928038584,123355710055,18342320235,409865369]
    | 5 => ![1397627385305,100512438671,18312313298,482148837]
    | 7 => ![1410164627505,100512438671,18312313298,477373154]
    | 9 => ![1293567943985,100516355454,18328924598,522250655]
    | 10 => ![1529516392345,100693597509,19080627998,460435723]
    | 12 => ![1356982696239,101988814862,21674364253,497631207]
    | 13 => ![1820454237765,100512438671,18312313298,468126737]
    | 15 => ![1461173359125,100512438671,18312313298,468126737]
    | 16 => ![1658027263145,101679419315,19112188298,445737023]
    | 17 => ![1577562136965,100512438671,18312313298,468126737]
    | 18 => ![1731391896239,103970784172,23852061105,384407283]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 103358206, 100432974, 148053490, 162860960],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 4383151, 4150265, 3821376, 3821376, 3821376, 3821376, 4150265, 4150265, 4150265, 4150265, 6679821, 3817419, 3941025, 2602309, 2355825]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729133, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 3394553, 4150265, 2962200, 2962200, 2962200, 2962200, 4150265, 4150265, 4150265, 4150265, 5885710, 3817419, 3941025, 2576837, 2355825]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481128, 95481128, 95481128, 95481128, 68493359, 103358207, 100432974, 149621595, 162860960],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 3377436, 4150265, 2946921, 2946921, 2946921, 2946921, 4150265, 4150265, 4150265, 4150265, 5867995, 3817419, 3941025, 2576207, 2355825]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 103378366, 100452563, 149269403, 162879417],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3569082, 4149667, 3110266, 3110266, 3110266, 3110266, 4149667, 4149667, 4149667, 4149667, 6032742, 3816567, 3940197, 2582069, 2355518]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 104290628, 101339006, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3214478, 4122610, 2801471, 2801471, 2801471, 2801471, 4122610, 4122610, 4122610, 4122610, 5704855, 3780673, 3902741, 2570206, 2341615]⟩,
⟨51784,101988034859,13129712534,0,0,0,0,[108558562, 108558562, 108558562, 108558562, 108558562, 129133696, 129133696, 158206649, 129133696, 129133696, 113472345, 100815020, 129133696, 129133696, 129133696, 129133696, 100815020, 100815020, 100815020, 100815020, 67665132, 106771602, 104398068, 149460953, 164034696],[3632340, 3632340, 3632340, 3632340, 3632340, 3011732, 3011732, 2433301, 3011732, 3011732, 3461560, 3924882, 3011732, 3011732, 3011732, 3011732, 3924882, 3924882, 3924882, 3924882, 5943140, 3694446, 3776939, 2578881, 2336288]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 133663588, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 103358207, 100432974, 150860916, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2912298, 4150265, 2488926, 2488926, 2488926, 2488926, 4150265, 4150265, 4150265, 4150265, 5345591, 3817419, 3941025, 2555577, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729133, 133663588, 123729133, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3307790, 4150265, 2884758, 2884758, 2884758, 2884758, 4150265, 4150265, 4150265, 4150265, 5795921, 3817419, 3941025, 2573642, 2355825]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 104328929, 101376224, 150370289, 163749710],[2934720, 2934720, 2934720, 2934720, 2934720, 3011732, 3011732, 2784139, 3011732, 3011732, 3039014, 4028687, 2644859, 2644859, 2644859, 2644859, 4028687, 4028687, 4028687, 4028687, 5545605, 3779342, 3901168, 2563744, 2341031]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3148878, 4150265, 2742919, 2742919, 2742919, 2742919, 4150265, 4150265, 4150265, 4150265, 5645317, 3817419, 3941025, 2567790, 2355825]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 174102110, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 110081601, 106966084, 150591894, 164970719],[2805888, 2805888, 2805888, 2805888, 2805888, 2571234, 2571234, 2185378, 2571234, 2571234, 2954566, 3696737, 2571234, 2571234, 2571234, 2571234, 3696737, 3696737, 3696737, 3696737, 5454692, 3579406, 3687687, 2560055, 2320707]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 105286132, 102306335, 149750904, 164274674],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 3908802, 2894751, 2894751, 2894751, 2894751, 3908802, 3908802, 3908802, 3908802, 5807507, 3746074, 3861866, 2574054, 2332293]⟩]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 107778524136976760 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 107778524136976760 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 107778524136976760 ≤ 110225198138429536 := by decide +kernel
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
  | none => ![1452973885197,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467512573,123355710055,18342320235,406356291]
    | 3 => ![436928027542,123355710055,18342320235,409865369]
    | 4 => ![436928027542,123355710055,18342320235,409865369]
    | 5 => ![1397627369328,100512438671,18312313272,482148837]
    | 7 => ![1410164611528,100512438671,18312313272,477373154]
    | 9 => ![1293567928008,100516355454,18328924572,522250655]
    | 10 => ![1529516376368,100693597509,19080627972,460435723]
    | 12 => ![1336291085197,102852919855,21924618981,505512954]
    | 13 => ![1820454221788,100512438671,18312313272,468126454]
    | 15 => ![1461173343148,100512438671,18312313272,468126454]
    | 16 => ![1658027247168,102603938465,19112188272,445737023]
    | 17 => ![1577562120988,100512438671,18312313272,468126454]
    | 18 => ![1680248325428,105970597075,24414746091,396711390]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 103407876, 103936882, 154358917, 169722927],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 4383151, 4150265, 3821376, 3821376, 3821376, 3821376, 4150265, 4150265, 4150265, 4150265, 6679821, 3815321, 3792967, 2497350, 2241602]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481128, 95481128, 95481128, 68298113, 103936882, 103936882, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 3394553, 4150265, 2962200, 2962200, 2962200, 2962200, 4150265, 4150265, 4150265, 4150265, 5885710, 3792967, 3792967, 2471878, 2241602]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481128, 95481128, 95481128, 95481128, 68493359, 103936882, 103936882, 155927022, 169722927],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 3377436, 4150265, 2946921, 2946921, 2946921, 2946921, 4150265, 4150265, 4150265, 4150265, 5867995, 3792967, 3792967, 2471247, 2241602]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 103944369, 103956471, 155574830, 169741384],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3569082, 4149667, 3110266, 3110266, 3110266, 3110266, 4149667, 4149667, 4149667, 4149667, 6032742, 3792707, 3792287, 2477110, 2241294]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 104283176, 104842913, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3214478, 4122610, 2801471, 2801471, 2801471, 2801471, 4122610, 4122610, 4122610, 4122610, 5704855, 3780932, 3761478, 2465246, 2227941]⟩,
⟨51784,102852139852,12936912303,0,0,0,0,[106903234, 106903234, 106903234, 106903234, 106903234, 127984928, 127984928, 160033207, 127984928, 127984928, 112462900, 103936882, 127984928, 127984928, 127984928, 127984928, 103936882, 103936882, 103936882, 103936882, 67342894, 108410833, 108197068, 155703879, 170844934],[3689871, 3689871, 3689871, 3689871, 3689871, 3043883, 3043883, 2402896, 3043883, 3043883, 3496644, 3792967, 3043883, 3043883, 3043883, 3043883, 3792967, 3792967, 3792967, 3792967, 5972376, 3637474, 3644904, 2474962, 2224701]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 103936882, 103936882, 157166343, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2859192, 4150265, 2488926, 2488926, 2488926, 2488926, 4150265, 4150265, 4150265, 4150265, 5345591, 3792967, 3792967, 2450618, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729132, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3307790, 4150265, 2884758, 2884758, 2884758, 2884758, 4150265, 4150265, 4150265, 4150265, 5795921, 3792967, 3792967, 2468682, 2241602]⟩,
⟨48940,102603158462,12860389603,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 107934892, 104880131, 156675716, 170611677],[2934720, 2934720, 2934720, 2934720, 2934720, 3011732, 3011732, 2784139, 3011732, 3011732, 3039014, 4028687, 2644859, 2644859, 2644859, 2644859, 4028687, 4028687, 4028687, 4028687, 5545605, 3654016, 3760185, 2458785, 2227517]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3148878, 4150265, 2742919, 2742919, 2742919, 2742919, 4150265, 4150265, 4150265, 4150265, 5645317, 3792967, 3792967, 2462830, 2241602]⟩,
⟨50132,105969817072,11725709437,0,0,0,0,[134419814, 134419814, 134419814, 134419814, 134419814, 147080934, 147080934, 178209299, 147080934, 147080934, 129242940, 111659002, 147080934, 147080934, 147080934, 147080934, 111659002, 111659002, 111659002, 111659002, 72699482, 114370434, 111133535, 156742837, 171704827],[2895699, 2895699, 2895699, 2895699, 2895699, 2618499, 2618499, 2135792, 2618499, 2618499, 3009334, 3524583, 2618499, 2618499, 2618499, 2618499, 3524583, 3524583, 3524583, 3524583, 5518068, 3430347, 3542846, 2457667, 2214320]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 108892094, 105810243, 156056331, 171136641],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 3908802, 2894751, 2894751, 2894751, 2894751, 3908802, 3908802, 3908802, 3908802, 5807507, 3620748, 3727858, 2469095, 2221180]⟩]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 109866097015904715 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 109866097015904715 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 109866097015904715 ≤ 112312771017357491 := by decide +kernel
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
  | none => ![1459688870109,100561634767,18181643418,460762214]
  | some i => match i.val with
    | 1 => ![440467756697,126413184275,17850135680,406356315]
    | 3 => ![440467756697,126413184275,17850135680,406356315]
    | 4 => ![440467756697,126413184275,17850135680,406356315]
    | 5 => ![1397627369329,100512438671,17820128718,482148837]
    | 7 => ![1472057602769,101124598498,18321803118,456199804]
    | 9 => ![1417713110589,100512438671,17836740018,474498626]
    | 10 => ![1529516376369,100657553002,18615061252,446623510]
    | 12 => ![1359448285198,101858131224,20042075320,496692072]
    | 13 => ![1821042846469,100512438671,17820128718,473327030]
    | 15 => ![1461173343149,100512438671,17820128718,473327030]
    | 16 => ![1605039769929,102410911682,19375956918,429143411]
    | 17 => ![1577562120989,100512438671,17820128718,473327030]
    | 18 => ![1749596787869,103258931590,23324520504,403070695]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125535805597,17849059968,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,125535805597,17849059968,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,125535805597,17849059968,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 115463910, 112196064, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 3218527, 3884618, 2805085, 2805085, 2805085, 2805085, 3884618, 3884618, 3884618, 3884618, 5545427, 3394310, 3505918, 2471878, 2241602]⟩,
⟨49888,101123818495,12789177533,0,0,0,0,[117764572, 117764572, 117764572, 117764572, 117764572, 126858505, 126858505, 137325447, 126858505, 126858505, 125375868, 103572475, 142680132, 142680132, 142680132, 142680132, 103572475, 103572475, 103572475, 103572475, 73514791, 116072739, 112787661, 156113976, 170280343],[3329921, 3329921, 3329921, 3329921, 3329921, 3075408, 3075408, 2831918, 3075408, 3075408, 3116903, 3808365, 2714379, 2714379, 2714379, 2714379, 3808365, 3808365, 3808365, 3808365, 5453193, 3377271, 3485357, 2468135, 2232323]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 122724653, 101767890, 139662999, 139662999, 139662999, 139662999, 101767891, 101767891, 101767891, 101767891, 72668460, 115463910, 112215653, 155949823, 169741384],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 3191103, 3884618, 2780607, 2780607, 2780607, 2780607, 3884618, 3884618, 3884618, 3884618, 5520537, 3394310, 3505237, 2470868, 2241294]⟩,
⟨58946,100656772999,18614014896,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 128179003, 104148907, 145870153, 145870153, 145870153, 145870153, 104148907, 104148907, 104148907, 104148907, 74409618, 115608235, 113102096, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3785598, 2644356, 2644356, 2644356, 2644356, 3785598, 3785598, 3785598, 3785598, 5381991, 3390271, 3474428, 2465246, 2227941]⟩,
⟨51784,101857351221,13158870838,0,0,0,0,[108755803, 108755803, 108755803, 108755803, 108755803, 120606584, 120606584, 149884602, 120606584, 120606584, 119882180, 109761699, 136428210, 136428210, 136428210, 136428210, 109761699, 109761699, 109761699, 109761699, 71761075, 116802280, 114816676, 155773827, 170902827],[3625485, 3625485, 3625485, 3625485, 3625485, 3250381, 3250381, 2571829, 3250381, 3250381, 3270655, 3590525, 2851613, 2851613, 2851613, 2851613, 3590525, 3590525, 3590525, 3590525, 5592739, 3356853, 3414838, 2473797, 2224002]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142401192, 101767890, 162055276, 162055276, 162055276, 162055276, 101767890, 101767890, 101767890, 101767890, 78949680, 115463910, 112196064, 157168121, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2720502, 3884618, 2369237, 2369237, 2369237, 2369237, 3884618, 3884618, 3884618, 3884618, 5064400, 3394310, 3505918, 2450588, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3394310, 3505918, 2468682, 2241602]⟩,
⟨48940,102410131679,12900541300,0,0,0,0,[128403152, 128403152, 128403152, 128403152, 128403152, 134241487, 134241487, 145020000, 134241487, 134241487, 131863440, 107364396, 150063113, 150063113, 150063113, 150063113, 107364396, 107364396, 107364396, 107364396, 75585778, 117352052, 114030767, 156515662, 171451625],[3032178, 3032178, 3032178, 3032178, 3032178, 2899613, 2899613, 2663018, 2899613, 2899613, 2951813, 3673843, 2568857, 2568857, 2568857, 2568857, 3673843, 3673843, 3673843, 3673843, 5296996, 3341466, 3442152, 2461449, 2217377]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 115463911, 112196064, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3394310, 3505918, 2462830, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 173844055, 142267070, 142267070, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 118687484, 156952311, 171878198],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2188493, 2723446, 2723446, 2797011, 3383813, 2435264, 2435264, 2435264, 2435264, 3383813, 3383813, 3383813, 3383813, 5141335, 3317862, 3304092, 2454180, 2212227]⟩,
⟨51867,100560854764,17554741609,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 124772447, 102837495, 141993428, 141993428, 141993428, 141993428, 102837495, 102837495, 102837495, 102837495, 73322165, 115512839, 112622379, 156076615, 170124610],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 3133791, 3839422, 2729453, 2729453, 2729453, 2729453, 3839422, 3839422, 3839422, 3839422, 5468521, 3392941, 3491101, 2468757, 2234915]⟩]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 110044771926223593 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 110044771926223593 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 110044771926223593 ≤ 112419615196835005 := by decide +kernel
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
  | none => ![1314289982565,100512438671,17812151782,513893518]
  | some i => match i.val with
    | 1 => ![440467767738,125571931608,17842158719,406356315]
    | 3 => ![440467767738,125571931608,17842158719,406356315]
    | 4 => ![440467767738,125571931608,17842158719,406356315]
    | 5 => ![1417946523865,100512438671,17812151782,474409784]
    | 7 => ![1486924530165,101130310930,18318507082,456414927]
    | 9 => ![1438031934065,100516355454,17828763082,472749541]
    | 10 => ![1529516392345,100693597509,18607084291,446623509]
    | 12 => ![1359988296239,101863292561,21253346801,496486298]
    | 13 => ![1821052132125,100512438671,17812151782,473327029]
    | 15 => ![1461173359125,100512438671,17812151782,473327029]
    | 16 => ![1614461091385,102301646510,19278435382,431108999]
    | 17 => ![1577562136965,100512438671,17812151782,473327029]
    | 18 => ![1749596803845,103258931590,21723567041,406735471]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463910, 112196064, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,125571151605,17841083007,135946601,2862185,100334165,3945200,[70999002, 70999001, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 115463911, 112196064, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767890, 139675955, 139675955, 139675955, 139675955, 101767890, 101767891, 101767891, 101767891, 72672094, 115463910, 112196064, 149645101, 162860960],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 3190784, 3884618, 2780323, 2780323, 2780323, 2780323, 3884618, 3884618, 3884618, 3884618, 5520248, 3394310, 3505918, 2575816, 2355825]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 126101147, 103589315, 143505513, 143505513, 143505513, 143505513, 103589315, 103589315, 103589315, 103589315, 73746317, 116078420, 112793182, 149853456, 163423577],[3296635, 3296635, 3296635, 3296635, 3296635, 3083880, 3083880, 2831168, 3083880, 3083880, 3096605, 3807654, 2696262, 2696262, 2696262, 2696262, 3807654, 3807654, 3807654, 3807654, 5434771, 3377112, 3485165, 2572347, 2346460]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 115467806, 112215653, 149705771, 162879417],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 3163360, 3882093, 2755845, 2755845, 2755845, 2755845, 3882093, 3882093, 3882093, 3882093, 5495358, 3394201, 3505237, 2574806, 2355518]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3779742, 2644356, 2644356, 2644356, 2644356, 3779742, 3779742, 3779742, 3779742, 5381991, 3389267, 3474428, 2570206, 2341615]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 158784344, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 116254488, 149470032, 164042210],[3623983, 3623983, 3623983, 3623983, 3623983, 3281114, 3281114, 2423684, 3281114, 3281114, 3269918, 3589686, 2850955, 2850955, 2850955, 2850955, 3589686, 3589686, 3589686, 3589686, 5592069, 3356709, 3372184, 2578730, 2336162]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767891, 162055806, 162055806, 162055806, 162055806, 101767891, 101767891, 101767891, 101767891, 78949828, 115463910, 112196064, 150862722, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2720492, 3884618, 2369228, 2369228, 2369228, 2369228, 3884618, 3884618, 3884618, 3884618, 5064390, 3394310, 3505918, 2555547, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767891, 101767891, 101767891, 73345286, 115463910, 112196064, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3394310, 3505918, 2573642, 2355825]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 117243381, 113925172, 150238693, 164490164],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2941724, 3685038, 2560151, 2560151, 2560151, 2560151, 3685038, 3685038, 3685038, 3685038, 5286851, 3344508, 3445822, 2565935, 2328706]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767891, 101767891, 75157854, 115463910, 112196064, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3394310, 3505918, 2567790, 2355825]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 162216607, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 116808993, 150646884, 165016231],[2773919, 2773919, 2773919, 2773919, 2773919, 2748208, 2748208, 2366551, 2748208, 2748208, 2797011, 3383813, 2435264, 2435264, 2435264, 2435264, 3383813, 3383813, 3383813, 3383813, 5141335, 3317862, 3356665, 2559140, 2319949]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767891, 133921104, 133921104, 133921104, 133921104, 101767891, 101767891, 101767891, 101767891, 71057811, 115463910, 112196064, 149331996, 162860960],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 3332312, 3884618, 2906646, 2906646, 2906646, 2906646, 3884618, 3884618, 3884618, 3884618, 5648698, 3394310, 3505918, 2581028, 2355825]⟩]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 107431917733391515 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 107431917733391515 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 107431917733391515 ≤ 109778159994986457 := by decide +kernel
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
  | none => ![1314289966587,100512438671,17812151757,513893518]
  | some i => match i.val with
    | 1 => ![440467756696,126448530283,17842158719,406356315]
    | 3 => ![440467756696,126448530283,17842158719,406356315]
    | 4 => ![440467756696,126448530283,17842158719,406356315]
    | 5 => ![1417946507887,100512438671,17812151757,474409784]
    | 7 => ![1486924514187,101130310930,18318507057,456414927]
    | 9 => ![1438031918087,100516355454,17828763057,472749541]
    | 10 => ![1529516376367,100693597509,18607084291,446623509]
    | 12 => ![1359988285196,101863292561,20040806039,496486298]
    | 13 => ![1821052116147,100512438671,17812151757,473327029]
    | 15 => ![1461173343147,100512438671,17812151757,473327029]
    | 16 => ![1614461075407,102301646510,19278435357,431108999]
    | 17 => ![1577562120987,100512438671,17812151757,473327029]
    | 18 => ![1749596787867,103258931590,23319216439,406735471]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,125571151605,17841083007,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 115463911, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,125571151605,17841083007,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767891, 139675955, 139675955, 139675955, 139675955, 101767891, 101767891, 101767891, 101767891, 72672094, 115463910, 112196064, 155950528, 169722927],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 3190784, 3884618, 2780323, 2780323, 2780323, 2780323, 3884618, 3884618, 3884618, 3884618, 5520248, 3394310, 3505918, 2470856, 2241602]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913, 118953913, 118953913, 118953913, 118953913, 126555811, 126555811, 137359618, 126555811, 126555811, 126101147, 103589315, 143505513, 143505513, 143505513, 143505513, 103589315, 103589315, 103589315, 103589315, 73746317, 116078420, 112793182, 156158883, 170285544],[3296635, 3296635, 3296635, 3296635, 3296635, 3083880, 3083880, 2831168, 3083880, 3083880, 3096605, 3807654, 2696262, 2696262, 2696262, 2696262, 3807654, 3807654, 3807654, 3807654, 5434771, 3377112, 3485165, 2467388, 2232236]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 115467806, 112215653, 156011198, 169741384],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 3163360, 3882093, 2755845, 2755845, 2755845, 2755845, 3882093, 3882093, 3882093, 3882093, 5495358, 3394201, 3505237, 2469846, 2241294]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 115644083, 113102096, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3779742, 2644356, 2644356, 2644356, 2644356, 3779742, 3779742, 3779742, 3779742, 5381991, 3389267, 3474428, 2465246, 2227941]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 149933566, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 116807413, 114824586, 155775459, 170904177],[3623983, 3623983, 3623983, 3623983, 3623983, 3281114, 3281114, 2571014, 3281114, 3281114, 3269918, 3589686, 2850955, 2850955, 2850955, 2850955, 3589686, 3589686, 3589686, 3589686, 5592069, 3356709, 3414563, 2473770, 2223986]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767890, 162055806, 162055806, 162055806, 162055806, 101767890, 101767890, 101767890, 101767890, 78949828, 115463910, 112196064, 157168149, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2720492, 3884618, 2369228, 2369228, 2369228, 2369228, 3884618, 3884618, 3884618, 3884618, 5064390, 3394310, 3505918, 2450588, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 115463910, 112196064, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3394310, 3505918, 2468682, 2241602]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 117243381, 113925172, 156544120, 171352131],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2941724, 3685038, 2560151, 2560151, 2560151, 2560151, 3685038, 3685038, 3685038, 3685038, 5286851, 3344508, 3445822, 2460975, 2218578]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767891, 101767890, 101767890, 75157854, 115463910, 112196064, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3394310, 3505918, 2462830, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173863568, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 118195457, 118690636, 156952311, 171878198],[2773919, 2773919, 2773919, 2773919, 2773919, 2748208, 2748208, 2188258, 2748208, 2748208, 2797011, 3383813, 2435264, 2435264, 2435264, 2435264, 3383813, 3383813, 3383813, 3383813, 5141335, 3317862, 3304003, 2454180, 2212227]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767890, 101767890, 101767890, 101767890, 71057811, 115463910, 112196064, 155637423, 169722927],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 3332312, 3884618, 2906646, 2906646, 2906646, 2906646, 3884618, 3884618, 3884618, 3884618, 5648698, 3394310, 3505918, 2476068, 2241602]⟩]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 109594345435637703 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 109594345435637703 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 109594345435637703 ≤ 111940587697232645 := by decide +kernel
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
  | none => ![1459688886086,100597679274,18101627605,464506477]
  | some i => match i.val with
    | 1 => ![440467767739,125891136711,17770119844,406356315]
    | 3 => ![440467767739,125891136711,17770119844,406356315]
    | 4 => ![440467767739,125891136711,17770119844,406356315]
    | 5 => ![1397627385306,100512438671,17740112905,482149659]
    | 7 => ![1467253607086,101086169240,18316347805,457673376]
    | 9 => ![1417713126566,100516355454,17756724205,474497935]
    | 10 => ![1529516392346,101019110665,18535045415,446621069]
    | 12 => ![1398330296240,100512438671,20734246340,481881139]
    | 13 => ![1821138538786,100512438671,17740112905,468126736]
    | 15 => ![1461173359126,100512438671,17740112905,468126736]
    | 16 => ![1614171744946,102008900455,19243107505,430303139]
    | 17 => ![1577562136966,100512438671,17740112905,468126736]
    | 18 => ![1749596803846,103258931590,22780388932,403070695]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 103358207, 100432974, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5885710, 3817419, 3941025, 2576837, 2355825]⟩,
⟨49888,101085389237,12797503161,0,0,0,0,[117380254, 117380254, 117380254, 117380254, 117380254, 126591796, 126591796, 137869686, 126591796, 126591796, 111238727, 97553918, 126591796, 126591796, 126591796, 126591796, 97553918, 97553918, 97553918, 97553918, 69382431, 104057521, 101112497, 149794038, 163501221],[3340677, 3340677, 3340677, 3340677, 3340677, 3082873, 3082873, 2819972, 3082873, 3082873, 3539190, 4062680, 3082873, 3082873, 3082873, 3082873, 4062680, 4062680, 4062680, 4062680, 5787330, 3788775, 3912312, 2573336, 2345168]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 103378366, 100452563, 149644396, 162879417],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4149667, 3159849, 3159849, 3159849, 3159849, 4149667, 4149667, 4149667, 4149667, 5857329, 3816567, 3940197, 2575827, 2355518]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 104290628, 101339006, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3433621, 4072917, 2991651, 2991651, 2991651, 2991651, 4072917, 4072917, 4072917, 4072917, 5704855, 3780673, 3902741, 2570206, 2341615]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111866371, 111866371, 111866371, 111866371, 111866371, 122765261, 122765261, 155521121, 122765261, 122765261, 107876275, 95481128, 122765261, 122765261, 122765261, 122765261, 95481128, 95481128, 95481128, 95481128, 68309056, 103949432, 103964203, 149585848, 164138065],[3517376, 3517376, 3517376, 3517376, 3517376, 3189966, 3189966, 2478004, 3189966, 3189966, 3656053, 4150265, 3189966, 3189966, 3189966, 3189966, 4150265, 4150265, 4150265, 4150265, 5884717, 3792531, 3792018, 2576802, 2334567]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 103358207, 100432974, 150862983, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3029381, 4150265, 2636261, 2636261, 2636261, 2636261, 4150265, 4150265, 4150265, 4150265, 5344854, 3817419, 3941025, 2555543, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3549500, 4150265, 3092320, 3092320, 3092320, 3092320, 4150265, 4150265, 4150265, 4150265, 5795921, 3817419, 3941025, 2573642, 2355825]⟩,
⟨48940,102008120452,12984164064,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 133884505, 133884505, 144634356, 133884505, 133884505, 118406159, 100887586, 134748471, 134748471, 134748471, 134748471, 100887586, 100887586, 100887586, 100887586, 71670446, 105182230, 102205374, 150237819, 164530954],[3011732, 3011732, 3011732, 3011732, 3011732, 2907449, 2907449, 2671483, 2907449, 2907449, 3311965, 3921815, 2888484, 2888484, 2888484, 2888484, 3921815, 3921815, 3921815, 3921815, 5599950, 3749685, 3866132, 2565949, 2328027]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3361950, 4150265, 2933099, 2933099, 2933099, 2933099, 4150265, 4150265, 4150265, 4150265, 5645317, 3817419, 3941025, 2567790, 2355825]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 109199496, 106377107, 150646884, 165016231],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2229391, 2723446, 2723446, 3127061, 3758016, 2723446, 2723446, 2723446, 2723446, 3758016, 3758016, 3758016, 3758016, 5432132, 3610064, 3708157, 2559140, 2319949]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 103796938, 100859289, 149771188, 163262643],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 3552017, 4137253, 3094627, 3094627, 3094627, 3094627, 4137253, 4137253, 4137253, 4137253, 5798019, 3798881, 3923011, 2573717, 2349139]⟩]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 105680479713181187 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 105680479713181187 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 105680479713181187 ≤ 108055322983792599 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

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

section Prof_p_24_16_0_0_0
def p_24_16_0_0_0 : Profile := ⟨HS44, ML98, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_24_16_0_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 0) i k = p_24_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = 1701524920 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
theorem p_24_16_0_0_0_valid : p_24_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0

section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS45, ML101, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = 1701680010 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
theorem p_24_16_16_0_0_valid : p_24_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_16_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0

section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS46, ML104, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = 1668146162 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0

section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS47, ML107, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = 1667991072 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
theorem p_24_24_8_0_0_valid : p_24_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0

section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS48, ML110, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = 1667676494 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
theorem p_24_8_8_0_0_valid : p_24_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_8_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0

section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS49, ML113, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = 1681642142 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
theorem p_25_16_0_0_0_valid : p_25_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0

section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS50, ML114, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = 1669145624 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
theorem p_25_17_16_0_0_valid : p_25_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_16_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0

section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS51, ML115, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = 1660465984 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
theorem p_25_17_1_0_0_valid : p_25_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_1_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0

section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS52, ML116, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = 1668675956 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
theorem p_25_1_0_0_0_valid : p_25_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_1_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0

section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS53, ML119, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = (104847802546 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
theorem p_25_24_16_0_0_valid : p_25_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_16_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0

section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS54, ML120, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = 1648263384 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
theorem p_25_24_24_0_0_valid : p_25_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_24_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0

section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS55, ML121, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = 1648108294 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
theorem p_25_24_8_0_0_valid : p_25_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0

section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS56, ML122, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = (104040980572 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
theorem p_25_25_0_0_0_valid : p_25_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_0_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0

section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS57, ML123, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = 1635611776 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
theorem p_25_25_24_0_0_valid : p_25_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0

section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS58, ML124, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = 1635456686 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
theorem p_25_25_8_0_0_valid : p_25_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0

section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS59, ML125, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = (104818213462 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
theorem p_25_8_0_0_0_valid : p_25_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_0_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0

section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS60, ML126, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = 1647793716 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
theorem p_25_8_8_0_0_valid : p_25_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0

section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS61, ML127, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = (104021162158 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
theorem p_25_9_0_0_0_valid : p_25_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_0_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0

section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS62, ML128, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = 1635142108 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0

section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS63, ML129, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = 1626617558 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
theorem p_25_9_9_0_0_valid : p_25_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_9_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0

section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS64, ML130, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = 1430219150 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
theorem p_26_0_0_0_0_valid : p_26_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_0_0_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0

section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS65, ML133, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = 1396915270 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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
def p_26_2_0_0_0 : Profile := ⟨HS66, ML136, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_26_2_0_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 0) i k = p_26_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = 1332319947 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
theorem p_26_2_0_0_0_valid : p_26_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_2_0_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0

section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS67, ML139, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = 1410336372 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
theorem p_27_0_0_0_0_valid : p_27_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_0_0_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0

section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS68, ML140, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = 1163038231 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
theorem p_27_10_10_0_0_valid : p_27_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_10_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0

section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS69, ML143, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = 1278663621 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
theorem p_27_10_8_0_0_valid : p_27_10_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_8_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0

section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS70, ML146, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = 1266012013 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
theorem p_27_11_8_0_0_valid : p_27_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_8_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_8_0_0

section Prof_p_27_11_9_0_0
def p_27_11_9_0_0 : Profile := ⟨HS71, ML147, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = 1257487463 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
theorem p_27_11_9_0_0_valid : p_27_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_9_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0

section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS72, ML148, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = 1410650950 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
theorem p_27_16_0_0_0_valid : p_27_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_0_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_0_0_0

section Prof_p_27_16_16_0_0
def p_27_16_16_0_0 : Profile := ⟨HS73, ML151, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = 1410806040 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
theorem p_27_16_16_0_0_valid : p_27_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_16_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_16_0_0

section Prof_p_27_17_0_0_0
def p_27_17_0_0_0 : Profile := ⟨HS74, ML154, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = 1397999342 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
theorem p_27_17_0_0_0_valid : p_27_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_0_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_0_0_0

section Prof_p_27_17_16_0_0
def p_27_17_16_0_0 : Profile := ⟨HS75, ML155, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = 1398154432 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
theorem p_27_17_16_0_0_valid : p_27_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_16_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_16_0_0

section Prof_p_27_17_17_0_0
def p_27_17_17_0_0 : Profile := ⟨HS76, ML156, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = 1389629882 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
theorem p_27_17_17_0_0_valid : p_27_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_17_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_17_0_0

section Prof_p_27_17_1_0_0
def p_27_17_1_0_0 : Profile := ⟨HS77, ML157, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = 1389474792 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
theorem p_27_17_1_0_0_valid : p_27_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_1_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_1_0_0

section Prof_p_27_1_0_0_0
def p_27_1_0_0_0 : Profile := ⟨HS78, ML158, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = 1397684764 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
theorem p_27_1_0_0_0_valid : p_27_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_0_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0

section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS79, ML159, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = 1389160214 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ML132.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
theorem p_27_1_1_0_0_valid : p_27_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_1_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0

section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS80, ML160, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = (87750308020 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
theorem p_27_24_0_0_0_valid : p_27_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_0_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0

section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS81, ML163, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = (87760078690 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
theorem p_27_24_16_0_0_valid : p_27_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_16_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0

section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS82, ML164, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = 1377032492 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
theorem p_27_24_24_0_0_valid : p_27_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_24_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0

section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS83, ML165, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = 1376877402 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
theorem p_27_24_8_0_0_valid : p_27_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_8_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0

section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS84, ML166, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = (86953256716 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
theorem p_27_25_0_0_0_valid : p_27_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_0_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0

section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS85, ML167, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = (86425980736 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
theorem p_27_25_17_0_0_valid : p_27_25_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_17_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0

section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS86, ML168, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = (86416210066 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
theorem p_27_25_1_0_0_valid : p_27_25_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_1_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0

section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS87, ML169, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = 1364380884 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
theorem p_27_25_24_0_0_valid : p_27_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_24_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![1023401594641,52743908790,5042928470,238468906]
private def vx3:Vec:=![136230175122,26071585324,0,174097107]
private def vx4:Vec:=![0,58184302085,0,474460520]
private def vx5:Vec:=![588141858073,42300503528,3521843132,272713145]
private def vx6:Vec:=![1807852646606,105928267619,18080706583,417306555]
private def vx7:Vec:=![1338519965039,95737736321,16617081510,456013973]
private def vx8:Vec:=![1338519965038,95737736321,16617081510,456013509]
private def vx9:Vec:=![1032521344332,87647904617,15551151903,488401234]
private def vx10:Vec:=![1338519965037,95737736321,16617081793,456013298]
private def vx11:Vec:=![1338519965038,95737736321,16617081510,456013973]
private def vx12:Vec:=![1807852646607,105928267619,18080706259,417306867]
private def vx13:Vec:=![1807852646606,105928267619,18080706183,417306539]
private def vx14:Vec:=![0,0,0,1061435466]
private def vx15:Vec:=![1807852646606,105928267619,18080706590,417307406]
private def vx16:Vec:=![585363815999,51513487354,11046669220,249721334]
private def vx17:Vec:=![1338519965037,95737736321,16617081510,456013817]
private def vx18:Vec:=![24615451164691,0,0,0]
private def vx19:Vec:=![0,0,7911203616,0]
private def vx20:Vec:=![16907999857001,270653930373,0,0]
private def vx21:Vec:=![24369135476202,234056979856,0,0]
private def vx22:Vec:=![635935335965,51513252455,12004901818,249721334]
private def vx23:Vec:=![585363818747,51513496085,11046669264,249721289]
private def vx24:Vec:=![1032521344332,87647904617,15551151903,488401235]
private def vx25:Vec:=![0,0,0,504537026]
private def vx26:Vec:=![1338519965039,95737736321,16617081619,456013812]
private def vx27:Vec:=![1338519965038,95737736321,16617081793,456013298]
private def vx28:Vec:=![1338519965038,95737736321,16617081618,456013812]
private def vx29:Vec:=![1338519965039,95737736321,16617081618,456013812]
private def vx30:Vec:=![1338519965037,95737736321,16617081529,456013298]
private def vx31:Vec:=![1338519965039,95737736321,16617081530,456013298]
private def vx32:Vec:=![1338519965037,95737736321,16617081511,456013510]
private def vx33:Vec:=![0,0,0,839144678]
private def vx34:Vec:=![15021219562310,0,0,0]
private def vx35:Vec:=![16895575865799,361068772691,0,0]
private def vx36:Vec:=![1807852646606,105928267619,18080706584,417306554]
private def vx37:Vec:=![24732343923641,0,0,0]
private def vx38:Vec:=![1807852646607,105928267619,18080706260,417306867]
private def vx39:Vec:=![1807852646608,105928267619,18080706589,417306645]
private def vx40:Vec:=![1807852646606,105928267619,18080706583,417306554]
private def vx41:Vec:=![1807852646605,105928267619,18080706590,417306539]
private def vx42:Vec:=![1807852646606,105928267619,18080706590,417307405]
private def vx43:Vec:=![1807852646606,105928267619,18080706583,417307288]
private def vx44:Vec:=![1807852646605,105928267619,18080706584,417306836]
private def vx45:Vec:=![1807852646605,105928267619,18080706583,417306836]
private def vx46:Vec:=![1807852646606,105928267619,18080706583,417306808]
private def vx47:Vec:=![1597428174834,0,19831289414,0]
private def vx48:Vec:=![718212128287,77543387789,14326504868,532028408]
private def vx49:Vec:=![0,74852169264,0,0]
private def vx50:Vec:=![0,0,0,598276714]
private def vx51:Vec:=![585363808968,51513481148,11046669301,249721271]
private def vx52:Vec:=![0,0,6101317019,0]
private def vx53:Vec:=![0,67053815980,0,0]
private def vx54:Vec:=![585363815999,51513487353,11046669165,249721334]
private def vx55:Vec:=![0,67053815980,6101317019,0]
private def vx56:Vec:=![17700784218660,0,0,0]
private def vx57:Vec:=![0,361068772691,0,0]
private def vx58:Vec:=![150034209739,0,0,0]
private def vx59:Vec:=![0,97634971793,0,504537026]
private def vx60:Vec:=![1963380459039,95737736321,16617081510,456013973]
private def vx61:Vec:=![1472091219039,95737736321,16617081510,456013973]
private def vx62:Vec:=![0,0,0,726827814]
private def vx63:Vec:=![585363818747,51513487354,11046669504,249721334]
private def vx64:Vec:=![1338519965037,95737736321,16617081515,456013817]
private def vx65:Vec:=![585363818747,51513468655,11046669248,249721289]
private def vx66:Vec:=![1338519965038,95737736321,16617081507,456014154]
private def vx67:Vec:=![1338519965038,95737736321,16617081509,456013817]
private def vx68:Vec:=![1473665351388,663315651046,25420042688,2171196618]
private def vx69:Vec:=![17780971077000,0,57035203137,0]
private def vx70:Vec:=![635935335965,51513252455,12004901825,249721334]
private def vx71:Vec:=![1807852646606,107291996163,20353630655,417306554]
private def vx72:Vec:=![3248055916558,152948780204,42031532291,304362829]
private def vx73:Vec:=![0,0,6459167945,0]
private def vx74:Vec:=![2105468493516,105928267619,18080706583,417306555]
private def vx75:Vec:=![1807852646606,105928267619,18319255390,417306555]
private def vx76:Vec:=![2462647867608,105928267619,18080706583,417306555]
private def vx77:Vec:=![1866603067607,105928267619,18080706583,417306555]
private def vx78:Vec:=![15955587327360,0,0,0]
private def vx79:Vec:=![0,0,0,932884366]
private def vx80:Vec:=![1807852646605,105928267619,18080706119,417306807]
private def vx81:Vec:=![16624797967360,0,0,0]
private def vx82:Vec:=![24615451164690,0,0,0]
private def vx83:Vec:=![308363763001,33952894410,2414065640,317616893]
private def vx84:Vec:=![1032521267967,87647904617,15551151492,488401361]
private def vx85:Vec:=![0,35427440206,0,0]
private def vx86:Vec:=![0,97634971793,0,0]
private def vx87:Vec:=![588141858072,42300503528,3521843132,272713145]
private def vx88:Vec:=![0,0,586826782,0]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(146945252,1797921)
private def rt2:Nat×Nat:=(202924386,1260521)
private def rt3:Nat×Nat:=(108267600,2498837)
private def rt4:Nat×Nat:=(99503400,2730614)
private def rt5:Nat×Nat:=(129133709,2066143)
private def rt6:Nat×Nat:=(73947473,3717442)
private def rt7:Nat×Nat:=(83739881,3269299)
private def rt8:Nat×Nat:=(87689786,3112646)
private def rt9:Nat×Nat:=(250671290,990891)
private def rt10:Nat×Nat:=(96344795,2822176)
private def rt11:Nat×Nat:=(87236519,3128345)
private def rt12:Nat×Nat:=(83849937,3264811)
private def rt13:Nat×Nat:=(79435903,3451273)
private def rt14:Nat×Nat:=(69359666,3971707)
private def rt15:Nat×Nat:=(60375270,4585204)
private def rt16:Nat×Nat:=(74079871,3710215)
private def rt17:Nat×Nat:=(115173309,2334183)
private def rt18:Nat×Nat:=(79262130,3459516)
private def rt19:Nat×Nat:=(79303505,3457554)
private def rt20:Nat×Nat:=(93120600,2924548)
private def rt21:Nat×Nat:=(83982335,3259411)
private def rt22:Nat×Nat:=(139196306,1914612)
private def rt23:Nat×Nat:=(107838685,2509063)
private def rt24:Nat×Nat:=(73088256,3764346)
private def rt25:Nat×Nat:=(113815575,2366555)
private def rt26:Nat×Nat:=(123840401,2167774)
private def rt27:Nat×Nat:=(78709768,3485718)
private def rt28:Nat×Nat:=(116426073,2310129)
private def rt29:Nat×Nat:=(113520056,2373601)
private def rt30:Nat×Nat:=(114007340,2361983)
private def rt31:Nat×Nat:=(107940120,2506645)
private def rt32:Nat×Nat:=(119202770,2256817)
private def rt33:Nat×Nat:=(74715698,3675506)
private def rt34:Nat×Nat:=(94698056,2869912)
private def rt35:Nat×Nat:=(80634411,3395954)
private def rt36:Nat×Nat:=(123909458,2166448)
private def rt37:Nat×Nat:=(109874741,2460517)
private def rt38:Nat×Nat:=(140733199,1891468)
private def rt39:Nat×Nat:=(103936890,2602094)
private def rt40:Nat×Nat:=(127294618,2101453)
private def rt41:Nat×Nat:=(131753181,2026696)
private def rt42:Nat×Nat:=(95916719,2834585)
private def rt43:Nat×Nat:=(78729970,3484759)
private def rt44:Nat×Nat:=(128367718,2080850)
private def rt45:Nat×Nat:=(95161493,2856478)
private def rt46:Nat×Nat:=(84455813,3240101)
private def rt47:Nat×Nat:=(191000869,1359276)
private def rt48:Nat×Nat:=(123978853,2165116)
private def rt49:Nat×Nat:=(52932145,5246811)
private def rt50:Nat×Nat:=(111411634,2423873)
private def rt51:Nat×Nat:=(80603135,3397230)
private def rt52:Nat×Nat:=(80990837,3381417)
private def rt53:Nat×Nat:=(90339788,3020862)
private def rt54:Nat×Nat:=(44628313,6249728)
private def rt55:Nat×Nat:=(85632847,3192096)
private def rt56:Nat×Nat:=(74497125,3687438)
private def rt57:Nat×Nat:=(78057938,3516638)
private def rt58:Nat×Nat:=(120298066,2235787)
private def rt59:Nat×Nat:=(47006674,5926893)
private def rt60:Nat×Nat:=(123728629,2169920)
private def rt61:Nat×Nat:=(114108775,2359564)
private def rt62:Nat×Nat:=(113520232,2373597)
private def rt63:Nat×Nat:=(74816299,3670406)
private def rt64:Nat×Nat:=(121992675,2203251)
private def rt65:Nat×Nat:=(68271628,4039430)
private def rt66:Nat×Nat:=(76429002,3593907)
private def rt67:Nat×Nat:=(163740922,1606121)
private def rt68:Nat×Nat:=(109504687,2469340)
private def rt69:Nat×Nat:=(107347440,2520776)
private def rt70:Nat×Nat:=(123573380,2172901)
private def rt71:Nat×Nat:=(132122528,2021134)
private def rt72:Nat×Nat:=(53838460,5158098)
private def rt73:Nat×Nat:=(218253636,1173956)
private def rt74:Nat×Nat:=(102431616,2645730)
private def rt75:Nat×Nat:=(85787400,3185793)
private def rt76:Nat×Nat:=(113599186,2371715)
private def rt77:Nat×Nat:=(95337492,2851376)
private def rt78:Nat×Nat:=(82036337,3338777)
private def rt79:Nat×Nat:=(161345349,1633478)
private def rt80:Nat×Nat:=(129753452,2056810)
private def rt81:Nat×Nat:=(198284762,1298948)
private def rt82:Nat×Nat:=(138440770,1925989)
private def rt83:Nat×Nat:=(90083138,3029751)
private def rt84:Nat×Nat:=(81940337,3342693)
private def rt85:Nat×Nat:=(134034250,1992346)
private def rt86:Nat×Nat:=(95765507,2838969)
private def rt87:Nat×Nat:=(128437113,2079517)
private def rt88:Nat×Nat:=(111933515,2411429)
private def rt89:Nat×Nat:=(126889145,2109238)
private def rt90:Nat×Nat:=(113520248,2373597)
private def rt91:Nat×Nat:=(113599362,2371710)
private def rt92:Nat×Nat:=(90724198,3007548)
private def rt93:Nat×Nat:=(327800896,719879)
private def rt94:Nat×Nat:=(147921663,1786771)
private def rt95:Nat×Nat:=(181082592,1441423)
private def rt96:Nat×Nat:=(84399589,3242394)
private def rt97:Nat×Nat:=(85225005,3208730)
private def rt98:Nat×Nat:=(129879513,2054912)
private def rt99:Nat×Nat:=(180757050,1444119)
private def rt100:Nat×Nat:=(127171820,2103811)
private def rt101:Nat×Nat:=(184937837,1409492)
private def rt102:Nat×Nat:=(110202672,2452698)
private def rt103:Nat×Nat:=(113516095,2373696)
private def rt104:Nat×Nat:=(128031640,2087302)
private def rt105:Nat×Nat:=(104503268,2588590)
private def rt106:Nat×Nat:=(118711525,2266249)
private def rt107:Nat×Nat:=(55213214,5023534)
private def rt108:Nat×Nat:=(99784279,2722471)
private def rt109:Nat×Nat:=(71368050,3858249)
private def rt110:Nat×Nat:=(87458206,3120667)
private def rt111:Nat×Nat:=(66400143,4155917)
private def rt112:Nat×Nat:=(47357941,5881270)
private def rt113:Nat×Nat:=(124653217,2152168)
private def rt114:Nat×Nat:=(42575870,6556766)
private def rt115:Nat×Nat:=(84830077,3224837)
private def rt116:Nat×Nat:=(132191923,2020089)
private def rt117:Nat×Nat:=(169421889,1541247)
private def rt118:Nat×Nat:=(84607026,3233934)
private def rt119:Nat×Nat:=(88599929,3081123)
private def rt120:Nat×Nat:=(142287388,1868063)
private def rt121:Nat×Nat:=(66860568,4127259)
private def rt122:Nat×Nat:=(45518182,6123764)
private def rt123:Nat×Nat:=(87384708,3123212)
private def rt124:Nat×Nat:=(80144864,3417643)
private def rt125:Nat×Nat:=(45305498,6153870)
private def rt126:Nat×Nat:=(119250878,2255893)
private def rt127:Nat×Nat:=(186852020,1393638)
private def rt128:Nat×Nat:=(90525748,3014421)
private def rt129:Nat×Nat:=(81990551,3340645)
private def rt130:Nat×Nat:=(111933691,2411425)
private def rt131:Nat×Nat:=(131786450,2026195)
private def rt132:Nat×Nat:=(90572986,3012785)
private def rt133:Nat×Nat:=(145267610,1823185)
private def rt134:Nat×Nat:=(101114057,2683923)
private def rt135:Nat×Nat:=(117224989,2294790)
private def rt136:Nat×Nat:=(119124712,2258316)
private def rt137:Nat×Nat:=(152816647,1730872)
private def rt138:Nat×Nat:=(145221179,1823884)
private def rt139:Nat×Nat:=(107497990,2517186)
private def rt140:Nat×Nat:=(123676377,2170923)
private def rt141:Nat×Nat:=(79216054,3461702)
private def rt142:Nat×Nat:=(119304205,2254869)
private def rt143:Nat×Nat:=(79853157,3431481)
private def rt144:Nat×Nat:=(81945542,3342480)
private def rt145:Nat×Nat:=(131267613,2034008)
private def rt146:Nat×Nat:=(44277046,6299450)
private def rt147:Nat×Nat:=(85495456,3197699)
private def rt148:Nat×Nat:=(75643782,3631154)
private def rt149:Nat×Nat:=(67083048,4113411)
private def rt150:Nat×Nat:=(122456099,2194353)
private def rt151:Nat×Nat:=(86967603,3137659)
private def rt152:Nat×Nat:=(104712685,2583597)
private def rt153:Nat×Nat:=(167381269,1564550)
private def rt154:Nat×Nat:=(135502361,1970238)
private def rt155:Nat×Nat:=(116597520,2306838)
private def rt156:Nat×Nat:=(205986755,1243228)
private def rt157:Nat×Nat:=(202781871,1261701)
private def rt158:Nat×Nat:=(162037648,1625572)
private def rt159:Nat×Nat:=(167454098,1563718)
private def rt160:Nat×Nat:=(153270167,1725693)
private def rt161:Nat×Nat:=(89417759,3052797)
private def rt162:Nat×Nat:=(134593536,1983924)
private def rt163:Nat×Nat:=(90220529,3024993)
private def rt164:Nat×Nat:=(208055886,1231543)
private def rt165:Nat×Nat:=(153414335,1724047)
private def rt166:Nat×Nat:=(112697047,2393224)
private def rt167:Nat×Nat:=(126992142,2107261)
private def rt168:Nat×Nat:=(159090413,1659228)
private def rt169:Nat×Nat:=(45869449,6074599)
private def rt170:Nat×Nat:=(87522099,3118454)
private def rt171:Nat×Nat:=(199281608,1290692)
private def rt172:Nat×Nat:=(150189087,1760878)
private def rt173:Nat×Nat:=(71286845,3862682)
private def rt174:Nat×Nat:=(83474497,3280123)
private def rt175:Nat×Nat:=(195103137,1325300)
private def rt176:Nat×Nat:=(174929215,1492387)
private def rt177:Nat×Nat:=(153582205,1722130)
private def rt178:Nat×Nat:=(185961045,1401018)
private def rt179:Nat×Nat:=(161457816,1632193)
private def rt180:Nat×Nat:=(146388651,1806303)
private def rt181:Nat×Nat:=(162085644,1625024)
private def rt182:Nat×Nat:=(44006732,6337714)
private def rt183:Nat×Nat:=(85389729,3202011)
private def rt184:Nat×Nat:=(74001107,3714515)
private def rt185:Nat×Nat:=(73646398,3733878)
private def rt186:Nat×Nat:=(95363435,2850624)
private def rt187:Nat×Nat:=(116765907,2303605)
private def rt188:Nat×Nat:=(113666645,2370106)
private def rt189:Nat×Nat:=(128134637,2085325)
private def rt190:Nat×Nat:=(125474297,2136403)
private def rt191:Nat×Nat:=(88621535,3080374)
private def rt192:Nat×Nat:=(80404011,3405351)
private def rt193:Nat×Nat:=(107531852,2516379)
private def rt194:Nat×Nat:=(119944491,2242576)
private def rt195:Nat×Nat:=(168815711,1548169)
private def rt196:Nat×Nat:=(113565841,2372510)
private def rt197:Nat×Nat:=(106347514,2544617)
private def rt198:Nat×Nat:=(121522427,2212279)
private def rt199:Nat×Nat:=(164034089,1602773)
private def rt200:Nat×Nat:=(136205021,1959657)
private def rt201:Nat×Nat:=(143383201,1851562)
private def rt202:Nat×Nat:=(43097224,6476620)
private def rt203:Nat×Nat:=(85033994,3216520)
private def rt204:Nat×Nat:=(134249530,1989104)
private def rt205:Nat×Nat:=(194517654,1330149)
private def rt206:Nat×Nat:=(85333227,3204316)
private def rt207:Nat×Nat:=(43817006,6365971)
private def rt208:Nat×Nat:=(86719329,3147785)
private def rt209:Nat×Nat:=(123960834,2165462)
private def rt210:Nat×Nat:=(72982039,3770144)
private def rt211:Nat×Nat:=(113637495,2370801)
private def rt212:Nat×Nat:=(113637672,2370797)
private def rt213:Nat×Nat:=(70168575,3923726)
private def rt214:Nat×Nat:=(94571100,2874309)
private def rt215:Nat×Nat:=(125926295,2127725)
private def rt216:Nat×Nat:=(113566033,2372505)
private def rt217:Nat×Nat:=(45826852,6080131)
private def rt218:Nat×Nat:=(120623159,2229545)
private def rt219:Nat×Nat:=(161838369,1627848)
private def rt220:Nat×Nat:=(93047412,2927083)
private def rt221:Nat×Nat:=(141664948,1877437)
private def rt222:Nat×Nat:=(116532446,2308087)
private def rt223:Nat×Nat:=(111933707,2411425)
private def rt224:Nat×Nat:=(112697223,2393220)
private def rt225:Nat×Nat:=(131889447,2024644)
private def rt226:Nat×Nat:=(135998858,1962761)
private def rt227:Nat×Nat:=(139838443,1904942)
private def rt228:Nat×Nat:=(88305218,3091330)
private def rt229:Nat×Nat:=(224130916,1140766)
private def rt230:Nat×Nat:=(117570444,2288158)
private def rt231:Nat×Nat:=(117486571,2289768)
private def rt232:Nat×Nat:=(108564206,2491764)
private def rt233:Nat×Nat:=(124405812,2156918)
private def rt234:Nat×Nat:=(125182086,2142014)
private def rt235:Nat×Nat:=(124181497,2161225)
private def rt236:Nat×Nat:=(47578034,5852684)
private def rt237:Nat×Nat:=(152651599,1732757)
private def rt238:Nat×Nat:=(68718308,4011627)
private def rt239:Nat×Nat:=(120867522,2224854)
private def rt240:Nat×Nat:=(175893913,1484397)
private def rt241:Nat×Nat:=(115899614,2320237)
private def rt242:Nat×Nat:=(210566081,1217368)
private def rt243:Nat×Nat:=(81737718,3350956)
private def rt244:Nat×Nat:=(189982729,1367709)
private def rt245:Nat×Nat:=(127900760,2089815)
private def rt246:Nat×Nat:=(128628213,2075848)
private def rt247:Nat×Nat:=(127414272,2099156)
private def rt248:Nat×Nat:=(170978623,1525107)
private def rt249:Nat×Nat:=(108979766,2481856)
private def rt250:Nat×Nat:=(119981408,2241867)
private def rt251:Nat×Nat:=(78174092,3511128)
private def rt252:Nat×Nat:=(178748801,1460752)
private def rt253:Nat×Nat:=(82990720,3299853)
private def rt254:Nat×Nat:=(132069125,2021939)
private def rt255:Nat×Nat:=(62155640,4447879)
private def rt256:Nat×Nat:=(108236325,2499582)
private def rt257:Nat×Nat:=(127225223,2102786)
private def rt258:Nat×Nat:=(190370438,1364497)
private def rt259:Nat×Nat:=(232559578,1093169)
private def rt260:Nat×Nat:=(188487385,1380094)
private def rt261:Nat×Nat:=(138059704,1931727)
private def rt262:Nat×Nat:=(89621676,3045734)
private def rt263:Nat×Nat:=(93111515,2924862)
private def rt264:Nat×Nat:=(162848325,1616314)
private def rt265:Nat×Nat:=(215891738,1187294)
private def rt266:Nat×Nat:=(108826119,2485520)
private def rt267:Nat×Nat:=(124584995,2153478)
private def rt268:Nat×Nat:=(95500826,2846641)
private def rt269:Nat×Nat:=(125312448,2139511)
private def rt270:Nat×Nat:=(108115019,2502475)
private def rt271:Nat×Nat:=(124098507,2162819)
private def rt272:Nat×Nat:=(247532228,1008618)
private def rt273:Nat×Nat:=(106353579,2544473)
private def rt274:Nat×Nat:=(155640077,1698630)
private def rt275:Nat×Nat:=(160175614,1646836)
private def rt276:Nat×Nat:=(118862075,2263358)
private def rt277:Nat×Nat:=(124835906,2148660)
private def rt278:Nat×Nat:=(112343383,2401657)
private def rt279:Nat×Nat:=(140946837,1888251)
private def rt280:Nat×Nat:=(114061636,2360688)
private def rt281:Nat×Nat:=(73567914,3738162)
private def rt282:Nat×Nat:=(106206359,2547983)
private def rt283:Nat×Nat:=(89722751,3042233)
private def rt284:Nat×Nat:=(106914932,2531088)
private def rt285:Nat×Nat:=(189815066,1369097)
private def rt286:Nat×Nat:=(84754843,3227905)
private def rt287:Nat×Nat:=(140299182,1898004)
private def rt288:Nat×Nat:=(183605220,1420529)
private def rt289:Nat×Nat:=(93705166,2904301)
private def rt290:Nat×Nat:=(114732861,2344684)
private def rt291:Nat×Nat:=(128864072,2071320)
private def rt292:Nat×Nat:=(115148421,2334776)
private def rt293:Nat×Nat:=(129640346,2058513)
private def rt294:Nat×Nat:=(128639757,2075626)
private def rt295:Nat×Nat:=(201808884,1269760)
private def rt296:Nat×Nat:=(112375014,2400903)
private def rt297:Nat×Nat:=(167881402,1558839)
private def rt298:Nat×Nat:=(177957800,1467303)
private def rt299:Nat×Nat:=(175509162,1487584)
private def rt300:Nat×Nat:=(154157471,1715561)
private def rt301:Nat×Nat:=(179961563,1450708)
private def rt302:Nat×Nat:=(211724673,1210825)
private def rt303:Nat×Nat:=(137176936,1945021)
private def rt304:Nat×Nat:=(170268402,1531580)
private def rt305:Nat×Nat:=(81167542,3374211)
private def rt306:Nat×Nat:=(114277510,2355541)
private def rt307:Nat×Nat:=(108933981,2482948)
private def rt308:Nat×Nat:=(47696520,5837294)
private def rt309:Nat×Nat:=(86832912,3143152)
private def rt310:Nat×Nat:=(85083574,3214498)
private def rt311:Nat×Nat:=(90437194,3017488)
private def rt312:Nat×Nat:=(51378782,5411373)
private def rt313:Nat×Nat:=(88273151,3092441)
private def rt314:Nat×Nat:=(45233989,6163992)
private def rt315:Nat×Nat:=(85869745,3182434)
private def rt316:Nat×Nat:=(165442029,1586695)
private def rt317:Nat×Nat:=(181245478,1440074)
private def rt318:Nat×Nat:=(49519148,5618862)
private def rt319:Nat×Nat:=(130341838,2047950)
private def rt320:Nat×Nat:=(98877773,2748749)
private def rt321:Nat×Nat:=(53448536,5196265)
private def rt322:Nat×Nat:=(48383699,5753656)
private def rt323:Nat×Nat:=(127353166,2100329)
private def rt324:Nat×Nat:=(127107488,2105046)
private def rt325:Nat×Nat:=(48869693,5695962)
private def rt326:Nat×Nat:=(174335675,1497303)
private def rt327:Nat×Nat:=(114404980,2352502)
private def rt328:Nat×Nat:=(172575100,1511885)
private def rt329:Nat×Nat:=(185667878,1403446)
private def rt330:Nat×Nat:=(87854891,3106927)
private def rt331:Nat×Nat:=(44338360,6290771)
private def rt332:Nat×Nat:=(86923246,3139468)
private def rt333:Nat×Nat:=(139328528,1912620)
private def rt334:Nat×Nat:=(61539581,4493155)
private def rt335:Nat×Nat:=(161981423,1626214)
private def rt336:Nat×Nat:=(76615918,3585040)
private def rt337:Nat×Nat:=(161512265,1631572)
private def rt338:Nat×Nat:=(72449645,3799206)
private def rt339:Nat×Nat:=(85800063,3185276)
private def rt340:Nat×Nat:=(196432991,1314285)
private def rt341:Nat×Nat:=(103147460,2624979)
private def rt342:Nat×Nat:=(84513797,3237736)
private def rt343:Nat×Nat:=(161410423,1632735)
private def rt344:Nat×Nat:=(114994774,2338439)
private def rt345:Nat×Nat:=(129043255,2067879)
private def rt346:Nat×Nat:=(114170270,2358098)
private def rt347:Nat×Nat:=(128479184,2078709)
private def rt348:Nat×Nat:=(115102636,2335868)
private def rt349:Nat×Nat:=(129770708,2056550)
private def rt350:Nat×Nat:=(114283674,2355394)
private def rt351:Nat×Nat:=(128556767,2077220)
private def rt352:Nat×Nat:=(164958008,1592223)
private def rt353:Nat×Nat:=(195952001,1318269)
private def rt354:Nat×Nat:=(112697239,2393220)
private def rt355:Nat×Nat:=(113710311,2369065)
private def rt356:Nat×Nat:=(115331327,2331149)
private def rt357:Nat×Nat:=(117123488,2296739)
private def rt358:Nat×Nat:=(129759849,2056714)
private def rt359:Nat×Nat:=(135823093,1965408)
private def rt360:Nat×Nat:=(169566058,1539600)
private def rt361:Nat×Nat:=(139027443,1917154)
private def rt362:Nat×Nat:=(141502302,1879886)
private def rt363:Nat×Nat:=(125507425,2135767)
private def rt364:Nat×Nat:=(156239714,1691782)
private def rt365:Nat×Nat:=(151440082,1746592)
private def rt366:Nat×Nat:=(162181817,1623926)
private def rt367:Nat×Nat:=(119475057,2251589)
private def rt368:Nat×Nat:=(118333976,2273498)
private def rt369:Nat×Nat:=(167101879,1567740)
private def rt370:Nat×Nat:=(119928291,2242887)
private def rt371:Nat×Nat:=(132618882,2013660)
private def rt372:Nat×Nat:=(120099344,2239603)
private def rt373:Nat×Nat:=(120343851,2234908)
private def rt374:Nat×Nat:=(133395156,2001970)
private def rt375:Nat×Nat:=(123399406,2176241)
private def rt376:Nat×Nat:=(134993591,1977900)
private def rt377:Nat×Nat:=(132347381,2017748)
private def rt378:Nat×Nat:=(119600410,2249182)
private def rt379:Nat×Nat:=(132394567,2017038)
private def rt380:Nat×Nat:=(121245961,2217588)
private def rt381:Nat×Nat:=(139682938,1907283)
private def rt382:Nat×Nat:=(49859103,5578505)
private def rt383:Nat×Nat:=(143238054,1853748)
private def rt384:Nat×Nat:=(94784190,2867415)
private def rt385:Nat×Nat:=(169310946,1542514)
private def rt386:Nat×Nat:=(63209522,4373686)
private def rt387:Nat×Nat:=(61923256,4464239)
private def rt388:Nat×Nat:=(118381930,2272577)
private def rt389:Nat×Nat:=(188089107,1383392)
private def rt390:Nat×Nat:=(158471145,1666300)
private def rt391:Nat×Nat:=(202294872,1265735)
private def rt392:Nat×Nat:=(139408377,1911418)
private def rt393:Nat×Nat:=(158113947,1670379)
private def rt394:Nat×Nat:=(57106961,4855214)
private def rt395:Nat×Nat:=(90513609,3014842)
private def rt396:Nat×Nat:=(161615506,1630393)
private def rt397:Nat×Nat:=(175600746,1486825)
private def rt398:Nat×Nat:=(149158750,1772644)
private def rt399:Nat×Nat:=(91065840,2995715)
private def rt400:Nat×Nat:=(92602738,2942484)
private def rt401:Nat×Nat:=(226805215,1125664)
private def rt402:Nat×Nat:=(95767380,2838914)
private def rt403:Nat×Nat:=(90621733,3011097)
private def rt404:Nat×Nat:=(147870457,1787356)
private def rt405:Nat×Nat:=(79546373,3446033)
private def rt406:Nat×Nat:=(154721023,1709125)
private def rt407:Nat×Nat:=(46736360,5962002)
private def rt408:Nat×Nat:=(89977411,3033413)
private def rt409:Nat×Nat:=(123017123,2183581)
private def rt410:Nat×Nat:=(83531593,3277794)
private def rt411:Nat×Nat:=(115548120,2326986)
private def rt412:Nat×Nat:=(64363548,4292442)
private def rt413:Nat×Nat:=(68563381,4021270)
private def rt414:Nat×Nat:=(103147969,2624964)
private def rt415:Nat×Nat:=(187336659,1389624)
private def rt416:Nat×Nat:=(111259389,2427503)
private def rt417:Nat×Nat:=(121084215,2220693)
private def rt418:Nat×Nat:=(249820348,995696)
private def rt419:Nat×Nat:=(118802299,2264506)
private def rt420:Nat×Nat:=(191012077,1359183)
private def rt421:Nat×Nat:=(124750727,2150296)
private def rt422:Nat×Nat:=(93875047,2898417)
private def rt423:Nat×Nat:=(132338600,2017881)
private def rt424:Nat×Nat:=(50426148,5514302)
private def rt425:Nat×Nat:=(132729200,2011999)
private def rt426:Nat×Nat:=(96393267,2820771)
private def rt427:Nat×Nat:=(94888135,2864402)
private def rt428:Nat×Nat:=(100889544,2690432)
private def rt429:Nat×Nat:=(47570899,5853610)
private def rt430:Nat×Nat:=(125213753,2141406)
private def rt431:Nat×Nat:=(96249557,2824937)
private def rt432:Nat×Nat:=(54108410,5131675)
private def rt433:Nat×Nat:=(142421464,1866044)
private def rt434:Nat×Nat:=(148336127,1782038)
private def rt435:Nat×Nat:=(64535929,4280307)
private def rt436:Nat×Nat:=(119069225,2259381)
private def rt437:Nat×Nat:=(131830727,2025529)
private def rt438:Nat×Nat:=(169868261,1536149)
private def rt439:Nat×Nat:=(110615853,2442847)
private def rt440:Nat×Nat:=(47963617,5803525)
private def rt441:Nat×Nat:=(126247447,2121559)
private def rt442:Nat×Nat:=(108001615,2505178)
private def rt443:Nat×Nat:=(124020924,2164308)
private def rt444:Nat×Nat:=(107117111,2526268)
private def rt445:Nat×Nat:=(151159399,1749797)
private def rt446:Nat×Nat:=(108130198,2502113)
private def rt447:Nat×Nat:=(109751215,2463462)
private def rt448:Nat×Nat:=(111543552,2420727)
private def rt449:Nat×Nat:=(126444084,2117783)
private def rt450:Nat×Nat:=(130242981,2049438)
private def rt451:Nat×Nat:=(113710327,2369065)
private def rt452:Nat×Nat:=(163919442,1604083)
private def rt453:Nat×Nat:=(115331343,2331148)
private def rt454:Nat×Nat:=(117807524,2283606)
private def rt455:Nat×Nat:=(130227822,2049667)
private def rt456:Nat×Nat:=(202676126,1262577)
private def rt457:Nat×Nat:=(132604571,2013875)
private def rt458:Nat×Nat:=(132798065,2010962)
private def rt459:Nat×Nat:=(132233994,2019456)
private def rt460:Nat×Nat:=(133525518,2000007)
private def rt461:Nat×Nat:=(132311577,2018288)
private def rt462:Nat×Nat:=(106969891,2529778)
private def rt463:Nat×Nat:=(150950157,1752187)
private def rt464:Nat×Nat:=(232975960,1090818)
private def rt465:Nat×Nat:=(108735259,2487686)
private def rt466:Nat×Nat:=(133528009,1999970)
private def rt467:Nat×Nat:=(129944594,2053932)
private def rt468:Nat×Nat:=(94526221,2875864)
private def rt469:Nat×Nat:=(177730849,1469183)
private def rt470:Nat×Nat:=(63882653,4326297)
private def rt471:Nat×Nat:=(148541124,1779697)
private def rt472:Nat×Nat:=(88226231,3094066)
private def rt473:Nat×Nat:=(144860086,1829322)
private def rt474:Nat×Nat:=(77973401,3520648)
private def rt475:Nat×Nat:=(127594950,2095687)
private def rt476:Nat×Nat:=(113915041,2364184)
private def rt477:Nat×Nat:=(113792200,2367113)
private def rt478:Nat×Nat:=(128378232,2080648)
private def rt479:Nat×Nat:=(80556919,3399115)
private def rt480:Nat×Nat:=(113792377,2367108)
private def rt481:Nat×Nat:=(121683556,2209186)
private def rt482:Nat×Nat:=(127536871,2096802)
private def rt483:Nat×Nat:=(192319832,1348352)
private def rt484:Nat×Nat:=(94468698,2877856)
private def rt485:Nat×Nat:=(133182350,2005175)
private def rt486:Nat×Nat:=(96234066,2825386)
private def rt487:Nat×Nat:=(140684578,1892200)
private def rt488:Nat×Nat:=(118203976,2275994)
private def rt489:Nat×Nat:=(131238781,2034443)
private def rt490:Nat×Nat:=(108482104,2493722)
private def rt491:Nat×Nat:=(82932911,3302211)
private def rt492:Nat×Nat:=(113138546,2382698)
private def rt493:Nat×Nat:=(159717638,1652066)
private def rt494:Nat×Nat:=(114903914,2340606)
private def rt495:Nat×Nat:=(181062026,1441593)
private def rt496:Nat×Nat:=(198639278,1296012)
private def rt497:Nat×Nat:=(94901972,2864001)
private def rt498:Nat×Nat:=(115362711,2330546)
private def rt499:Nat×Nat:=(188915522,1376548)
private def rt500:Nat×Nat:=(170330969,1530865)
private def rt501:Nat×Nat:=(43681091,6386865)
private def rt502:Nat×Nat:=(85262361,3207206)
private def rt503:Nat×Nat:=(168981863,1546272)
private def rt504:Nat×Nat:=(234043354,1084790)
private def rt505:Nat×Nat:=(48030656,5795567)
private def rt506:Nat×Nat:=(88367410,3089176)
private def rt507:Nat×Nat:=(93685252,2904991)
private def rt508:Nat×Nat:=(51960044,5348569)
private def rt509:Nat×Nat:=(89904308,3035945)
private def rt510:Nat×Nat:=(46895207,5941371)
private def rt511:Nat×Nat:=(87923303,3104558)
private def rt512:Nat×Nat:=(91420594,2983428)
private def rt513:Nat×Nat:=(90303823,3022108)
private def rt514:Nat×Nat:=(92860833,2933545)
private def rt515:Nat×Nat:=(96939339,2804941)
private def rt516:Nat×Nat:=(90457427,3016788)
private def rt517:Nat×Nat:=(82180630,3332892)
private def rt518:Nat×Nat:=(83542053,3277368)
private def rt519:Nat×Nat:=(112900570,2388372)
private def rt520:Nat×Nat:=(127372467,2099958)
private def rt521:Nat×Nat:=(97908349,2776851)
private def rt522:Nat×Nat:=(207824141,1232852)
private def rt523:Nat×Nat:=(286546632,864835)
private def rt524:Nat×Nat:=(193044206,1342352)
private def rt525:Nat×Nat:=(243104331,1033622)
private def rt526:Nat×Nat:=(180398102,1447092)
private def rt527:Nat×Nat:=(117717664,2285331)
private def rt528:Nat×Nat:=(86718677,3147811)
private def rt529:Nat×Nat:=(48937656,5687893)
private def rt530:Nat×Nat:=(88722164,3076889)
private def rt531:Nat×Nat:=(165745121,1583234)
private def rt532:Nat×Nat:=(91200746,2991043)
private def rt533:Nat×Nat:=(95697023,2840954)
private def rt534:Nat×Nat:=(46082407,6046939)
private def rt535:Nat×Nat:=(87605393,3115569)
private def rt536:Nat×Nat:=(52619918,5277372)
private def rt537:Nat×Nat:=(90162403,3027006)
private def rt538:Nat×Nat:=(149921467,1763934)
private def rt539:Nat×Nat:=(61536995,4493359)
private def rt540:Nat×Nat:=(93650131,2906207)
private def rt541:Nat×Nat:=(46475125,5995932)
private def rt542:Nat×Nat:=(87758997,3110249)
private def rt543:Nat×Nat:=(112522234,2397393)
private def rt544:Nat×Nat:=(249403966,998048)
private def rt545:Nat×Nat:=(168723687,1549220)
private def rt546:Nat×Nat:=(120488144,2232138)
private def rt547:Nat×Nat:=(120359561,2234606)
private def rt548:Nat×Nat:=(121849567,2205998)
private def rt549:Nat×Nat:=(124822349,2148921)
private def rt550:Nat×Nat:=(135287140,1973479)
private def rt551:Nat×Nat:=(138268124,1928589)
private def rt552:Nat×Nat:=(183464881,1421692)
private def rt553:Nat×Nat:=(168187080,1555348)
private def rt554:Nat×Nat:=(264881988,940959)
private def rt555:Nat×Nat:=(188104208,1383267)
private def rt556:Nat×Nat:=(46789520,5955098)
private def rt557:Nat×Nat:=(86478158,3157621)
private def rt558:Nat×Nat:=(87568080,3116861)
private def rt559:Nat×Nat:=(50718908,5482670)
private def rt560:Nat×Nat:=(88015056,3101380)
private def rt561:Nat×Nat:=(111455346,2422831)
private def rt562:Nat×Nat:=(126383740,2118942)
private def rt563:Nat×Nat:=(220065119,1163726)
private def rt564:Nat×Nat:=(123712204,2170236)
private def rt565:Nat×Nat:=(45654071,6104528)
private def rt566:Nat×Nat:=(86034051,3175733)
private def rt567:Nat×Nat:=(150105423,1761833)
private def rt568:Nat×Nat:=(305925739,796742)
private def rt569:Nat×Nat:=(117459041,2290296)
private def rt570:Nat×Nat:=(44034038,6333849)
private def rt571:Nat×Nat:=(161530314,1631366)
private def rt572:Nat×Nat:=(125561559,2134728)
private def rt573:Nat×Nat:=(151172978,1749642)
private def rt574:Nat×Nat:=(116585978,2307059)
private def rt575:Nat×Nat:=(129215188,2064916)
private def rt576:Nat×Nat:=(99093015,2742510)
private def rt577:Nat×Nat:=(128153077,2084971)
private def rt578:Nat×Nat:=(112035321,2409002)
private def rt579:Nat×Nat:=(126780521,2111324)
private def rt580:Nat×Nat:=(95180948,2855914)
private def rt581:Nat×Nat:=(122450749,2194456)
private def rt582:Nat×Nat:=(153285967,1725513)
private def rt583:Nat×Nat:=(87731135,3111214)
private def rt584:Nat×Nat:=(123606285,2172269)
private def rt585:Nat×Nat:=(89496503,3050070)
private def rt586:Nat×Nat:=(241697525,1041567)
private def rt587:Nat×Nat:=(139857790,1904650)
private def rt588:Nat×Nat:=(58775993,4711641)
private def rt589:Nat×Nat:=(92570223,2943610)
private def rt590:Nat×Nat:=(111667114,2417781)
private def rt591:Nat×Nat:=(126528618,2116160)
private def rt592:Nat×Nat:=(103477032,2615425)
private def rt593:Nat×Nat:=(117835769,2283063)
private def rt594:Nat×Nat:=(130986878,2038236)
private def rt595:Nat×Nat:=(128884443,2070929)

namespace p_24_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1175972472882,119304283292,15807683287,0],
vx0,
![0,0,2502520790,0],
vx33,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx68,
vx69,
vx0,
![15955587327360,390113521440,25607988860,0],
![24732343923641,239681717254,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335966,51513250086,12004901784,249721133]
    | 3 => vx51
    | 4 => vx51
    | 5 => ![2105468515860,105928267619,18080706259,417306867]
    | 7 => vx12
    | 9 => ![1807852646607,105928267619,18319255380,417306539]
    | 10 => vx12
    | 12 => ![1828509507607,106169319304,20027840464,412380540]
    | 13 => vx12
    | 15 => ![2462647867608,105928267619,18080706583,417306867]
    | 16 => ![3474117301908,143941446005,38057541968,230867788]
    | 17 => ![1866603067608,105928267619,18080706259,417306867]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt0,rt2,rt5,rt5,rt187,rt0,rt0,rt5,rt2,rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt220,rt217,rt262,(133423801,2001539),rt188,rt189] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt298,rt298,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt422,rt422,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt2,rt1,rt2,rt101,rt0,rt102,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt0,rt0,rt1,rt0,rt128,rt125,rt161,rt423,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt263,rt263,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt0,rt2,rt2,rt101,rt0,rt102,rt5,rt0,rt299,rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt128,rt125,rt161,rt423,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt263,rt263,rt103,rt104],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt5,rt1,rt0,rt0,rt2,rt2,rt0,rt26,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt2,rt2,rt1,rt9,rt86,rt424,rt512,rt162,rt344,rt345] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt2,rt300,rt12,rt12,rt12,rt300,rt12,rt12,rt12,rt5,rt12,rt425,rt34,rt34,rt344,rt345],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt26,rt1,rt1,rt329,rt9,rt5,rt5,rt0,rt2,rt9,rt1,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt2,rt1,rt0,rt0,rt242,rt2,rt190,rt0,rt9,rt1,rt9,rt0,rt2,rt0,rt1,rt0,rt2,rt1,rt426,rt112,rt163,(134863693,1979856),rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt96,rt96,rt96,rt38,rt96,rt96,rt96,rt38,rt96,rt113,rt427,rt427,rt61,rt87],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt0,rt1,rt1,rt2,rt2,rt0,rt26,rt2,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt5,rt2,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt2,rt5,rt0,rt2,rt0,rt0,rt2,rt303,rt1,rt5,(195602236,1321166),rt2,rt1,rt2,rt0,rt2,rt1,rt0,rt2,rt428,rt429,rt513,(136798671,1950717),rt346,rt347] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt389,rt389,rt221,rt97,rt97,rt97,rt221,rt97,rt97,rt97,rt221,rt97,rt430,rt431,rt431,rt346,rt347],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt0,rt5,rt2,rt2,rt2,rt1,rt26,rt17,rt39,rt1,rt39,rt2,rt34,rt1,rt0,rt151,rt0,rt1,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt0,rt2,rt1,rt2,rt5,rt1,rt26,rt5,rt9,rt0,rt2,rt0,rt1,rt9,rt5,rt1,rt2,rt1,rt86,rt432,rt514,rt162,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt0,rt1,rt12,rt12,rt12,rt304,rt12,rt12,rt12,rt1,rt12,rt433,rt34,rt34,rt348,rt349],
quote90 0 143940659853 0 202924386 1260521 0 0 [rt0,rt0,rt5,rt1,rt0,rt0,rt1,rt9,rt0,rt0,rt5,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt434,rt435,rt515,(157217359,1680618),rt436,rt437] [rt164,rt2,rt164,rt2,rt164,rt2,rt264,rt264,rt0,rt2,rt2,rt98,rt98,rt98,rt265,rt98,rt98,rt98,rt265,rt98,rt438,rt439,rt439,rt436,rt437],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt26,rt1,rt5,rt1,rt1,rt1,rt0,rt5,rt2,rt2,rt2,rt0,rt86,rt440,rt516,rt162,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt258,rt258,rt201,rt12,rt12,rt12,rt201,rt12,rt12,rt12,rt201,rt12,rt441,rt34,rt34,rt350,rt351],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt0,rt2,rt1,rt2,rt2,rt0,rt26,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt2,rt5,rt2,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt0,rt39,rt0,rt1,rt0,rt5,rt26,rt0,rt0,rt0,rt0,rt34,rt2,rt2,rt1,rt0,rt0,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt0,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87]]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 105447831007648667 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 vx1 105447831007648667 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 105447831007648667 ≤ 108590575797099411 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1175972472882,3674203998,13711173993,0],
vx0,
![0,13041977964,4599030084,0],
![0,102588101331,0,839144678],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,25420042688,2772288479],
![19090484699017,236287566018,41087260743,0],
vx0,
![12573960804294,665947117408,33814269229,0],
vx18] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![635935335965,51513250086,12004901708,249721133]
    | 3 => ![585363842950,51513339611,11046669530,249722045]
    | 4 => ![585363842950,51513339611,11046669530,249722045]
    | 5 => ![2105468517591,105928267619,18080706183,417306539]
    | 7 => vx13
    | 9 => ![1807852646606,105928267619,18319254953,417306539]
    | 10 => vx13
    | 12 => ![1828509507606,106169319304,20027840710,412380540]
    | 13 => vx13
    | 15 => ![2462647867608,105928267619,18080706583,417306539]
    | 16 => ![3474117301907,143941446005,38057542190,205668441]
    | 17 => ![1866602954304,105928267619,18080706183,417306539]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt187,rt1,rt5,rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt220,rt217,rt497,rt498,rt139,rt140] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt298,rt0,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt305,rt305,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt9,rt0,rt2,rt101,rt2,rt102,rt2,rt5,rt299,rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt0,rt128,rt125,rt34,rt306,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt5,rt2,rt5,rt101,rt0,rt102,rt2,rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt128,rt125,rt34,rt306,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt26,rt2,rt0,rt1,rt5,rt1,rt1,rt2,rt9,rt0,rt5,rt9,rt86,rt424,(96700891,2811853),rt222,rt266,rt267] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt0,rt1,rt12,rt12,rt12,rt300,rt12,rt12,rt12,rt300,rt12,rt425,rt129,rt129,rt266,rt267],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt1,rt0,rt0,rt0,rt1,rt5,rt2,rt26,rt0,rt1,rt329,rt1,rt0,rt1,rt1,rt1,rt2,rt1,rt2,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt127,rt5,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt1,rt2,rt1,rt242,rt1,rt190,rt2,rt9,rt0,rt9,rt2,rt9,rt0,rt1,rt0,rt0,rt2,rt426,rt112,rt268,(116802603,2302900),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt96,rt96,rt96,rt38,rt96,rt96,rt96,rt38,rt96,rt113,rt517,rt517,rt31,rt48],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt2,rt2,rt1,rt2,rt2,rt5,rt0,rt26,rt0,rt0,rt329,rt0,rt1,rt5,rt2,rt2,rt1,rt2,rt0,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt1,rt1,rt1,rt0,rt2,rt1,rt0,rt303,rt0,rt34,rt17,rt2,rt5,rt0,rt5,rt0,rt39,rt39,rt34,rt428,rt429,(95584120,2844227),(118737581,2265748),rt442,rt443] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt0,rt0,rt221,rt97,rt97,rt97,rt221,rt97,rt97,rt97,rt221,rt97,rt430,rt518,rt518,rt442,rt443],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt2,rt0,rt2,rt0,rt2,rt26,rt2,rt5,rt1,rt0,rt5,rt2,rt0,rt5,rt0,rt1,rt0,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt26,rt0,rt9,rt1,rt9,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt86,rt432,(98141130,2770103),rt222,rt307,rt269] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt1,rt304,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt304,rt12,rt433,rt129,rt129,rt307,rt269],
quote90 0 143940659853 0 327800896 719879 0 0 [rt2,rt5,rt39,rt0,rt9,rt1,rt1,rt9,rt1,rt1,rt2,rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt434,rt435,(102219636,2651875),(139156269,1915214),rt519,rt520] [rt164,rt164,rt164,rt164,rt164,rt164,rt264,rt264,rt0,rt0,rt2,rt98,rt98,rt98,rt2,rt98,rt98,rt98,rt265,rt98,rt438,rt521,rt521,rt519,rt520],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt2,rt1,rt5,rt1,rt0,rt0,rt26,rt0,rt0,rt329,rt1,rt1,rt5,rt0,rt0,rt2,rt0,rt9,rt86,rt440,(95737723,2839774),rt222,rt270,rt271] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt258,rt258,rt201,rt12,rt12,rt12,rt201,rt12,rt12,rt12,rt201,rt12,rt441,rt129,rt129,rt270,rt271],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt5,rt5,rt0,rt0,rt0,rt2,rt26,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt0,rt2,rt2,rt0,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt0,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt17,rt1,rt39,rt1,rt5,rt1,rt0,rt26,rt0,rt9,rt329,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt2,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48]]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 104357932710613207 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 vx1 104357932710613207 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 104357932710613207 ≤ 107500677500063951 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx19,
vx52,
vx53,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,479581674134,103371695078,1493005206],
vx20,
vx34,
![0,595125752547,1247561024,0],
vx18] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => vx70
    | 3 => vx54
    | 4 => vx54
    | 5 => ![2105468493516,105928267619,18080706590,417307406]
    | 7 => vx15
    | 9 => ![1807852646606,105928267619,18319255055,417307406]
    | 10 => vx15
    | 12 => ![1807852646606,107291996163,20353630967,417307406]
    | 13 => vx15
    | 15 => ![2462647867608,105928267619,18080706590,417307406]
    | 16 => ![3018281385527,164097412161,46070797145,309480316]
    | 17 => ![1866603067607,105928267619,18080706590,417307406]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt187,rt0,rt0,rt390,rt2,rt9,rt2,rt0,rt2,rt0,rt1,rt2,rt243,rt202,rt203,(152244600,1737405),rt139,rt140] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt444,rt444,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt9,rt9,rt0,rt272,rt101,rt1,rt102,rt2,rt0,rt177,rt1,rt9,rt0,rt0,rt0,rt0,rt391,rt0,rt141,rt114,rt115,rt445,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt5,rt273,rt273,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt1,rt0,rt0,rt101,rt0,rt102,rt0,rt1,rt177,rt0,rt0,rt0,rt2,rt0,rt1,rt391,rt1,rt141,rt114,rt115,rt445,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt0,rt273,rt273,rt69,rt70],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt1,rt0,rt0,rt1,rt522,rt0,rt26,rt2,rt1,rt67,rt2,rt1,rt0,rt0,rt2,rt2,rt2,rt9,rt46,rt308,rt309,rt165,rt266,rt267] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt1,rt31,rt31,rt266,rt267],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt0,rt2,rt2,rt2,rt2,rt26,rt0,rt0,rt67,rt0,rt0,rt1,rt5,rt0,rt259,rt2,rt1,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt0,rt0,rt0,rt0,rt242,rt1,rt190,rt1,rt9,rt352,rt2,rt0,rt9,rt0,rt0,rt0,rt2,rt1,rt310,rt54,rt55,(153684492,1720962),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt0,rt446,rt446,rt31,rt48],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt26,rt0,rt1,rt67,rt1,rt1,rt0,rt1,rt1,rt2,rt1,rt0,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt31,rt31,rt31,rt48],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt17,rt1,rt0,rt2,rt0,rt5,rt1,rt392,rt0,rt0,rt0,rt0,rt34,rt1,rt17,rt2,rt5,rt17,rt5,rt311,rt54,rt55,(155988429,1694652),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt5,rt447,rt447,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt26,rt0,rt1,rt67,rt0,rt1,rt2,rt1,rt1,rt1,rt0,rt1,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt5,rt0,rt0,rt1,rt0,rt1,rt0,rt26,rt1,rt2,rt67,rt9,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt46,rt312,rt313,rt165,rt31,rt269] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt274,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt1,rt31,rt31,rt31,rt269],
quote90 0 164096621165 0 202924386 1260521 0 0 [rt2,rt1,rt34,rt2,rt5,rt0,rt5,rt2,rt0,rt2,rt9,rt1,rt0,rt5,rt2,rt2,rt2,rt2,rt2,rt393,rt394,rt395,(185113192,1408040),rt448,rt449] [rt99,rt99,rt99,rt99,rt99,rt99,rt120,rt120,rt499,rt0,rt120,rt82,rt82,rt82,rt120,rt82,rt82,rt82,rt120,rt82,rt2,rt450,rt450,rt448,rt449],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt1,rt2,rt1,rt26,rt0,rt0,rt67,rt0,rt1,rt0,rt0,rt0,rt2,rt2,rt0,rt46,rt314,rt315,rt165,rt270,rt271] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,(192561090,1346354),rt31,rt31,rt270,rt271],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt2,rt2,rt0,rt2,rt5,rt0,rt26,rt9,rt2,rt1,rt1,rt1,rt5,rt0,rt5,rt0,rt0,rt1,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt5,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt5,rt17,rt0,rt17,rt1,rt9,rt26,rt0,rt0,rt67,rt2,rt5,rt0,rt1,rt0,rt0,rt0,rt0,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt31,rt31,rt31,rt48]]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 101502564454212009 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 vx1 101502564454212009 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 101502564454212009 ≤ 104645309243662753 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx19,
vx0,
vx55,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,110374780226,72832333],
![16907999857001,0,0,1253203505],
vx0,
vx35,
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx36
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901819,249721334]
    | 3 => ![585363815999,51513487354,11046669221,249721334]
    | 4 => ![585363815999,51513487354,11046669221,249721334]
    | 5 => ![2105468493516,105928267619,18080706584,417306554]
    | 7 => vx36
    | 9 => ![1807852646606,105928267619,18319255381,417306554]
    | 10 => vx36
    | 12 => vx71
    | 13 => vx36
    | 15 => ![2462647867608,105928267619,18080706584,417306554]
    | 16 => vx72
    | 17 => ![1866603067607,105928267619,18080706584,417306554]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt1,rt5,rt2,rt353,rt2,rt187,rt1,rt2,rt1,rt2,rt1,rt1,rt5,rt0,rt1,rt1,rt1,rt243,rt202,rt203,rt275,rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt354,rt354,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt9,rt9,rt5,rt272,rt101,rt0,rt102,rt0,rt0,rt5,rt1,rt1,rt0,rt0,rt5,rt2,rt391,rt0,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt0,rt223,rt223,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt0,rt5,rt2,rt101,rt5,rt102,rt2,rt0,rt177,rt0,rt1,rt2,rt2,rt0,rt2,rt1,rt9,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt1,rt223,rt223,rt88,rt89],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt26,rt1,rt2,rt67,rt5,rt0,rt2,rt1,rt2,rt2,rt0,rt2,rt46,rt308,rt309,rt79,rt29,rt245] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt2,rt90,rt90,rt29,rt245],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt2,rt0,rt5,rt5,rt2,rt2,rt26,rt0,rt0,rt67,rt0,rt5,rt5,rt0,rt0,rt259,rt2,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt5,rt0,rt1,rt2,rt2,rt190,rt0,rt0,rt352,rt2,rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt310,rt54,rt55,rt396,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt1,rt451,rt451,rt29,rt40],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt1,rt0,rt1,rt1,rt522,(254657786,976884),rt26,rt2,rt0,rt67,rt1,rt0,rt9,rt9,rt0,rt0,rt2,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt5,rt1,rt5,rt1,rt0,rt1,rt0,rt392,rt2,rt39,rt17,rt1,rt1,rt0,rt17,rt0,rt39,rt17,rt5,rt311,rt54,rt55,rt452,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt5,rt453,rt453,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt2,rt1,rt0,rt1,rt0,rt0,rt26,rt1,rt0,rt67,rt0,rt1,rt0,rt0,rt5,rt5,rt0,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt5,rt0,rt0,rt0,rt0,rt26,rt5,rt9,rt1,rt2,rt2,rt9,rt523,rt0,rt5,rt17,rt2,rt46,rt312,rt313,rt79,rt29,rt246] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt1,rt90,rt90,rt29,rt246],
quote90 0 152947978302 0 250671290 990891 0 0 [rt5,rt0,rt9,rt2,rt2,rt2,rt5,rt9,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt1,rt5,rt0,rt0,(147484303,1791766),(59475771,4656317),(91440119,2982752),(188469727,1380240),rt454,rt455] [rt205,rt205,rt205,rt205,rt205,rt205,rt237,rt237,rt456,rt456,rt237,rt5,rt5,rt5,rt237,rt5,rt5,rt5,rt237,rt5,rt0,rt457,rt457,rt454,rt455],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt5,rt0,rt0,rt1,rt1,rt0,rt2,rt26,rt1,rt1,rt67,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt46,rt314,rt315,rt79,rt29,rt247] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt5,rt90,rt90,rt29,rt247],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt2,rt0,rt2,rt2,rt0,rt0,rt26,rt2,rt0,rt67,rt0,rt2,rt1,rt0,rt2,rt5,rt0,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt17,rt1,rt2,rt17,rt0,rt1,rt26,rt2,rt2,rt67,rt2,rt34,rt0,rt2,rt9,rt2,rt1,rt1,rt46,rt54,rt55,rt5,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt90,rt90,rt29,rt40]]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 102234843708290411 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 vx1 102234843708290411 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 102234843708290411 ≤ 105377588497741155 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx73,
![0,0,1452035671,0],
vx55,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,110374780227,1326035837],
![16907999857001,0,0,0],
vx0,
vx35,
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx16
    | 4 => vx16
    | 5 => vx74
    | 7 => vx6
    | 9 => vx75
    | 10 => vx6
    | 12 => ![1807852646606,107291996163,20353630655,440884924]
    | 13 => vx6
    | 15 => vx76
    | 16 => ![3018281383798,228669247496,46070796909,320844745]
    | 17 => vx77
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt5,rt2,rt2,rt0,rt0,rt0,rt187,rt0,rt1,rt1,rt1,rt0,rt2,rt5,rt0,rt2,rt2,rt0,rt243,rt202,rt203,rt275,rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt9,rt2,rt0,rt272,rt101,rt2,rt102,rt2,rt1,rt177,rt0,rt0,rt0,rt0,rt5,rt2,rt5,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt5,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt1,rt1,rt0,rt272,rt101,rt2,rt102,rt0,rt5,rt177,rt0,rt1,rt1,rt0,rt0,rt5,rt1,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt0,rt130,rt130,rt88,rt89],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt2,rt0,rt2,rt0,rt2,rt1,rt26,rt0,rt0,rt67,rt2,rt2,rt0,rt1,rt2,rt259,rt1,rt2,rt46,rt308,rt309,rt79,rt29,rt245] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt5,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt2,rt62,rt62,rt29,rt245],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt1,rt1,rt2,rt2,rt1,rt26,rt5,rt0,rt67,rt1,rt1,rt1,rt2,rt1,rt259,rt0,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt0,rt2,rt2,rt1,rt242,rt0,rt190,rt2,rt9,rt5,rt0,rt2,rt9,rt5,rt0,rt0,rt0,rt0,rt310,rt54,rt55,rt396,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt0,rt355,rt355,rt29,rt40],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt2,rt2,rt2,rt1,rt1,rt0,rt26,rt2,rt1,rt67,rt0,rt0,rt0,rt5,rt0,rt0,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt1,rt5,rt17,rt2,rt0,rt0,rt2,rt5,rt2,rt39,rt151,rt1,rt5,rt1,rt5,rt0,rt5,rt17,rt17,rt311,rt54,rt55,rt452,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt0,rt356,rt356,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt26,rt0,rt0,rt67,rt0,rt2,rt2,rt1,rt0,rt2,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt26,rt0,rt9,rt5,rt2,rt2,rt0,rt523,rt2,rt2,rt0,rt5,rt46,rt312,rt313,rt79,rt29,rt246] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt0,rt62,rt62,rt29,rt246],
quote90 0 228668466677 0 250671290 990891 0 0 [rt1,rt0,rt34,rt0,rt0,rt0,rt0,rt9,rt0,rt5,rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt1,rt1,rt393,rt394,rt395,rt524,rt357,rt358] [rt99,rt99,rt99,rt99,rt99,rt99,rt120,rt120,rt499,rt0,rt120,rt82,rt82,rt82,rt120,rt82,rt82,rt82,rt120,rt82,rt525,rt359,rt359,rt357,rt358],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt5,rt2,rt0,rt2,rt0,rt0,rt0,rt26,rt0,rt5,rt1,rt1,rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt46,rt314,rt315,rt79,rt29,rt247] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt0,rt62,rt62,rt29,rt247],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt26,rt2,rt5,rt67,rt0,rt1,rt1,rt0,rt2,rt2,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt34,rt5,rt0,rt17,rt1,rt1,rt26,rt2,rt0,rt67,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40]]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 102176683424364851 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 vx1 102176683424364851 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 102176683424364851 ≤ 105319428213815595 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1175972472882,119304283292,15807683287,0],
vx0,
![0,0,2502520790,0],
vx33,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx68,
vx69,
vx0,
![15955587327360,390113521440,25607988860,0],
![24732343923641,239681717254,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335966,51513250086,12004901784,249721133]
    | 3 => vx51
    | 4 => vx51
    | 5 => ![2105468515860,105928267619,18080706259,417306867]
    | 7 => vx12
    | 9 => ![1807852646607,105928267619,18319255380,417306539]
    | 10 => vx12
    | 12 => ![1828509507607,106169319304,20027840464,412380540]
    | 13 => vx12
    | 15 => ![2462647867608,105928267619,18080706583,417306867]
    | 16 => ![3474117301908,143941446005,38057541968,230867788]
    | 17 => ![1866603067608,105928267619,18080706259,417306867]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt0,rt2,rt5,rt5,rt187,rt0,rt0,rt5,rt2,rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt220,rt217,rt262,(133423801,2001539),rt188,rt189] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt298,rt298,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt422,rt422,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt2,rt1,rt2,rt101,rt0,rt102,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt0,rt0,rt1,rt0,rt128,rt125,rt161,rt423,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt263,rt263,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt0,rt2,rt2,rt101,rt0,rt102,rt5,rt0,rt299,rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt128,rt125,rt161,rt423,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt263,rt263,rt103,rt104],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt5,rt1,rt0,rt0,rt2,rt2,rt0,rt26,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt2,rt2,rt1,rt9,rt86,rt424,rt512,rt162,rt344,rt345] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt2,rt300,rt12,rt12,rt12,rt300,rt12,rt12,rt12,rt5,rt12,rt425,rt34,rt34,rt344,rt345],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt26,rt1,rt1,rt329,rt9,rt5,rt5,rt0,rt2,rt9,rt1,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt2,rt1,rt0,rt0,rt242,rt2,rt190,rt0,rt9,rt1,rt9,rt0,rt2,rt0,rt1,rt0,rt2,rt1,rt426,rt112,rt163,(134863693,1979856),rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt96,rt96,rt96,rt38,rt96,rt96,rt96,rt38,rt96,rt113,rt427,rt427,rt61,rt87],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt0,rt1,rt1,rt2,rt2,rt0,rt26,rt2,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt5,rt2,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt2,rt5,rt0,rt2,rt0,rt0,rt2,rt303,rt1,rt5,(195602236,1321166),rt2,rt1,rt2,rt0,rt2,rt1,rt0,rt2,rt428,rt429,rt513,(136798671,1950717),rt346,rt347] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt389,rt389,rt221,rt97,rt97,rt97,rt221,rt97,rt97,rt97,rt221,rt97,rt430,rt431,rt431,rt346,rt347],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt0,rt5,rt2,rt2,rt2,rt1,rt26,rt17,rt39,rt1,rt39,rt2,rt34,rt1,rt0,rt151,rt0,rt1,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt1,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt0,rt2,rt1,rt2,rt5,rt1,rt26,rt5,rt9,rt0,rt2,rt0,rt1,rt9,rt5,rt1,rt2,rt1,rt86,rt432,rt514,rt162,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt0,rt1,rt12,rt12,rt12,rt304,rt12,rt12,rt12,rt1,rt12,rt433,rt34,rt34,rt348,rt349],
quote90 0 143940659853 0 202924386 1260521 0 0 [rt0,rt0,rt5,rt1,rt0,rt0,rt1,rt9,rt0,rt0,rt5,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt434,rt435,rt515,(157217359,1680618),rt436,rt437] [rt164,rt2,rt164,rt2,rt164,rt2,rt264,rt264,rt0,rt2,rt2,rt98,rt98,rt98,rt265,rt98,rt98,rt98,rt265,rt98,rt438,rt439,rt439,rt436,rt437],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt26,rt1,rt5,rt1,rt1,rt1,rt0,rt5,rt2,rt2,rt2,rt0,rt86,rt440,rt516,rt162,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt258,rt258,rt201,rt12,rt12,rt12,rt201,rt12,rt12,rt12,rt201,rt12,rt441,rt34,rt34,rt350,rt351],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt0,rt2,rt1,rt2,rt2,rt0,rt26,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt2,rt5,rt2,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt0,rt39,rt17,rt1,rt0,rt5,rt26,rt0,rt0,rt0,rt0,rt34,rt2,rt2,rt1,rt0,rt0,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt0,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87]]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 102394808509213965 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 vx1 102394808509213965 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 102394808509213965 ≤ 105386177605491165 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1175972472882,119304283292,13711173993,0],
vx0,
![0,0,4599030084,0],
vx33,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,25420042688,2772288479],
![19090484699017,236287566018,41087260743,0],
vx0,
![12573960804294,448189766995,33814269229,0],
![24615451164691,217757350414,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![635935335965,51513250086,12004901708,249721133]
    | 3 => ![585363842950,51513399081,11046669530,249722045]
    | 4 => ![585363842950,51513399081,11046669530,249722045]
    | 5 => ![2105468517591,105928267619,18080706183,417306539]
    | 7 => vx13
    | 9 => ![1807852646606,105928267619,18319254953,417306539]
    | 10 => vx13
    | 12 => ![1828509507606,106169319304,20027840710,412380540]
    | 13 => vx13
    | 15 => ![2462647867608,105928267619,18080706583,417306539]
    | 16 => ![3474117301907,143941446005,38057542190,210507767]
    | 17 => ![1866602954304,105928267619,18080706183,417306539]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt5,rt2,rt0,rt353,rt0,rt187,rt2,rt2,rt526,rt0,rt2,rt1,rt0,rt2,rt2,rt1,rt0,rt220,rt217,rt497,rt498,rt139,rt140] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt298,rt298,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt305,rt305,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt0,rt1,rt2,rt101,rt1,rt102,rt0,rt5,rt1,rt1,rt2,rt1,rt1,rt0,rt0,rt1,rt9,rt128,rt125,rt34,rt306,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt1,rt0,rt2,rt101,rt0,rt102,rt0,rt0,rt5,rt2,rt1,rt0,rt5,rt0,rt0,rt2,rt1,rt128,rt125,rt34,rt306,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt1,rt2,rt2,rt0,rt0,rt0,rt26,rt0,rt0,rt329,rt1,rt2,rt1,rt1,rt2,rt9,rt0,rt2,rt86,rt424,(96700891,2811853),rt222,rt266,rt267] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt0,rt300,rt12,rt12,rt12,rt300,rt12,rt12,rt12,rt300,rt12,rt425,rt129,rt129,rt266,rt267],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt26,rt2,rt5,rt329,rt1,rt1,rt0,rt0,rt2,(263702212,945104),rt0,rt0,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt0,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt1,rt1,rt0,rt0,rt242,rt2,rt190,rt5,rt93,rt0,rt2,rt2,rt9,rt2,rt2,rt1,rt0,rt0,rt426,rt112,rt268,(116802603,2302900),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt0,rt38,rt96,rt96,rt96,rt38,rt96,rt96,rt96,rt38,rt96,rt113,rt517,rt517,rt31,rt48],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt5,rt0,rt5,rt1,rt0,rt0,rt1,rt26,rt2,rt5,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt2,rt1,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt5,rt5,rt17,rt2,rt0,rt5,rt2,rt303,rt2,rt1,rt39,rt0,rt39,rt1,rt39,rt2,rt34,rt1,rt17,rt428,rt429,(95584120,2844227),(118737581,2265748),rt442,rt443] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt0,rt1,rt5,rt97,rt97,rt97,rt221,rt97,rt97,rt97,rt221,rt97,rt430,rt518,rt518,rt442,rt443],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt5,rt1,rt2,rt5,rt1,rt26,rt2,rt1,rt5,rt2,rt1,rt0,rt9,rt1,rt0,rt0,rt0,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt5,rt1,rt2,rt2,rt1,rt1,rt0,rt26,rt0,rt93,rt329,rt9,rt5,rt0,(324918806,730005),rt0,rt0,rt0,rt5,rt86,rt432,(98141130,2770103),rt222,rt307,rt269] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt258,rt1,rt5,rt12,rt12,rt12,rt304,rt12,rt12,rt12,rt304,rt12,rt433,rt129,rt129,rt307,rt269],
quote90 0 143940659853 0 202924386 1260521 0 0 [rt0,rt0,rt151,rt1,rt1,rt1,rt0,rt9,rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt2,rt1,rt2,rt1,rt434,rt435,(102219636,2651875),(139156269,1915214),rt519,rt520] [rt164,rt164,rt164,rt2,rt164,rt164,rt264,rt264,rt0,rt0,rt265,rt98,rt98,rt98,rt265,rt98,rt98,rt98,rt2,rt98,rt438,rt521,rt521,rt519,rt520],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt1,rt0,rt0,rt1,rt5,rt2,rt26,rt5,rt5,rt0,rt0,rt2,rt0,rt1,rt0,rt5,rt1,rt0,rt86,rt440,(95737723,2839774),rt222,rt270,rt271] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt258,rt258,rt201,rt12,rt12,rt12,rt201,rt12,rt12,rt12,rt201,rt12,rt441,rt129,rt129,rt270,rt271],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt2,rt1,rt0,rt0,rt1,rt26,rt2,rt2,rt1,rt1,rt2,rt1,rt2,rt0,rt1,rt0,rt0,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt34,rt5,rt5,rt34,rt1,rt2,rt0,rt26,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt86,rt112,rt268,rt222,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt1,rt0,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt129,rt129,rt31,rt48]]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 99362246334888493 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 vx1 99362246334888493 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 99362246334888493 ≤ 102257293582641309 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1175972472882,9382497949,18310204076,0],
vx0,
![0,109921785344,0,0],
vx33,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx68,
vx69,
vx78,
![0,629795238694,25607988860,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx38
  | some i => match i.val with
    | 1 => ![635935335966,51513250086,12004901785,249721133]
    | 3 => ![585363808968,51513383227,11046669302,249721271]
    | 4 => ![585363808968,51513383227,11046669302,249721271]
    | 5 => ![2105468515860,105928267619,18080706260,417306867]
    | 7 => vx38
    | 9 => ![1807852646607,105928267619,18319255381,417306539]
    | 10 => vx38
    | 12 => ![1828509507607,106169319304,20027840465,412380540]
    | 13 => vx38
    | 15 => ![2462647867608,105928267619,18080706584,417306867]
    | 16 => ![3474117301908,143941446005,38057541969,210507767]
    | 17 => ![1866603067608,105928267619,18080706260,417306867]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt0,rt1,rt353,rt2,rt187,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt220,rt217,rt262,(133423801,2001539),rt188,rt189] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt298,rt298,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt422,rt422,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt93,rt1,rt0,rt101,rt0,rt102,rt0,rt2,rt0,rt5,rt0,rt2,rt2,rt2,rt2,rt0,rt1,rt128,rt125,rt161,rt423,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt263,rt263,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt2,rt5,rt2,rt101,rt2,rt102,rt0,rt1,rt0,rt0,rt0,rt5,rt0,rt0,rt0,rt0,rt0,rt128,rt125,rt161,rt423,rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt263,rt263,rt103,rt104],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt26,rt2,rt2,rt0,rt5,rt0,rt0,rt2,rt5,rt2,rt5,rt2,rt86,rt424,rt512,rt162,rt344,rt345] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt2,rt300,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt5,rt12,rt425,rt34,rt34,rt344,rt345],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt2,rt0,rt0,rt0,rt1,rt0,rt26,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt2,rt9,rt0,rt1,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt5,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt5,rt2,rt0,rt0,rt1,rt242,rt1,rt190,rt1,rt2,rt1,rt2,rt1,rt9,rt0,rt5,rt0,rt0,rt1,rt426,rt112,rt163,(134863693,1979856),rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt1,rt0,rt38,rt96,rt96,rt96,rt38,rt96,rt96,rt96,rt38,rt96,rt113,rt427,rt427,rt61,rt87],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt5,rt1,rt0,rt1,rt1,rt2,rt26,rt1,rt1,rt1,rt1,rt1,rt2,rt5,rt0,rt2,rt0,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt0,rt2,rt0,rt0,rt2,rt2,rt5,rt303,rt0,rt5,(195602236,1321166),rt1,rt0,rt2,rt2,rt0,rt1,rt1,rt1,rt428,rt429,rt513,(136798671,1950717),rt346,rt347] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt389,rt389,rt221,rt97,rt97,rt97,rt221,rt97,rt97,rt97,rt221,rt97,rt430,rt431,rt431,rt346,rt347],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt0,rt1,rt1,rt0,rt1,rt151,rt26,rt39,rt39,rt0,rt17,rt9,rt0,rt1,rt0,rt39,rt0,rt1,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt5,rt1,rt38,rt12,rt12,rt12,rt5,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt2,rt1,rt1,rt0,rt0,rt1,rt26,rt0,rt2,rt0,rt2,rt1,rt0,rt2,rt9,rt0,rt1,rt0,rt86,rt432,rt514,rt162,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt5,rt304,rt12,rt12,rt12,rt1,rt12,rt12,rt12,rt5,rt12,rt433,rt34,rt34,rt348,rt349],
quote90 0 143940659853 0 250671290 990891 0 0 [rt1,rt0,rt17,rt0,rt1,rt0,rt2,rt9,rt2,rt5,rt0,rt0,rt5,rt0,rt0,rt0,rt0,rt0,rt1,rt434,rt435,rt515,(157217359,1680618),rt436,rt437] [rt164,rt2,rt164,rt164,rt2,rt164,rt264,rt264,rt5,rt1,rt265,rt98,rt98,rt98,rt2,rt98,rt98,rt98,rt265,rt98,rt438,rt439,rt439,rt436,rt437],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt1,rt2,rt1,rt1,rt2,rt0,rt26,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt86,rt440,rt516,rt162,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt258,rt258,rt201,rt12,rt12,rt12,rt201,rt12,rt12,rt12,rt201,rt12,rt441,rt34,rt34,rt350,rt351],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt26,rt5,rt0,rt0,rt2,rt0,rt9,rt0,rt5,rt2,rt0,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt17,rt1,rt5,rt5,rt39,rt1,rt9,rt26,rt0,rt2,rt0,rt2,rt5,rt0,rt2,rt2,rt1,rt1,rt0,rt86,rt112,rt163,rt162,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt0,rt5,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt34,rt34,rt61,rt87]]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 98229619760016674 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 vx1 98229619760016674 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 98229619760016674 ≤ 101059766133996090 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![1175972472882,3674203998,13711173993,0],
![0,115630079295,0,0],
![0,0,4599030084,0],
vx33,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,25420042688,1399317875],
![17780971077000,272439444732,87915939868,0],
vx56,
![0,377166625382,1247516780,0],
![24830758742340,252628613313,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx39
  | some i => match i.val with
    | 1 => ![635935335967,51513250086,12004901824,249721133]
    | 3 => ![585363808968,51513496084,11046669496,249721271]
    | 4 => ![585363808968,51513496084,11046669496,249721271]
    | 5 => ![2105468515860,105928267619,18080706589,417306645]
    | 7 => vx39
    | 9 => ![1807852646608,105928267619,18319255085,417306645]
    | 10 => vx39
    | 12 => ![1828509507608,106169319304,20027840344,415825745]
    | 13 => vx39
    | 15 => ![2462647867608,105928267619,18080706589,417306645]
    | 16 => ![3474117301908,143941446005,38057542163,297780445]
    | 17 => ![1866603067608,105928267619,18080706589,417306645]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt1,rt2,rt353,rt0,rt187,rt1,rt2,rt526,rt2,rt0,rt0,rt0,rt5,rt2,rt0,rt0,rt220,rt217,rt262,(168396322,1552958),rt276,rt225] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt298,rt298,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,(118481196,2270671),(118481196,2270671),rt276,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt9,rt0,rt272,rt101,rt0,rt102,rt2,rt0,rt0,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt1,rt128,rt125,rt161,(167311122,1565351),rt106,rt131] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt0,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt527,rt527,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt1,rt0,rt5,rt101,rt0,rt102,rt0,rt0,rt299,rt2,rt2,rt0,rt2,rt1,rt0,rt2,rt2,rt128,rt125,rt161,(167311122,1565351),rt106,rt131] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt176,rt176,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt527,rt527,rt106,rt131],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt5,rt0,rt0,rt5,rt1,rt0,rt26,rt1,rt5,rt0,rt5,rt1,rt1,rt2,rt1,rt2,rt0,rt9,rt86,rt424,rt512,rt360,(120190204,2237858),rt458] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt5,rt300,rt12,rt12,rt12,rt1,rt12,rt12,rt12,rt1,rt12,rt425,rt142,rt142,(120190204,2237858),rt458],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt1,rt2,rt2,rt5,rt2,rt0,rt2,rt26,rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt0,rt9,rt0,rt0,rt86,rt112,rt163,rt360,rt142,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt5,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt142,rt142,rt142,rt116],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt2,rt2,rt1,rt0,rt1,rt242,rt2,rt190,rt0,rt9,rt0,rt9,rt0,rt93,rt1,rt2,rt1,rt1,rt2,rt426,rt112,rt163,(169836215,1536515),rt142,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt0,rt5,rt38,rt96,rt96,rt96,rt38,rt96,rt96,rt96,rt38,rt96,rt113,(119494283,2251220),(119494283,2251220),rt142,rt116],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt2,rt1,rt2,rt26,rt0,rt0,rt1,rt2,rt5,rt2,rt1,rt1,rt0,rt0,rt2,rt86,rt112,rt163,rt360,rt142,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt142,rt142,rt142,rt116],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt1,rt5,rt17,rt2,rt2,rt1,rt2,rt303,rt2,rt5,rt39,rt0,rt17,rt1,rt17,rt0,rt17,rt17,rt17,rt428,rt429,rt513,rt1,(119365700,2253689),rt459] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt389,rt0,rt5,rt97,rt97,rt97,rt221,rt97,rt97,rt97,rt221,rt97,rt430,(120855706,2225080),(120855706,2225080),(119365700,2253689),rt459],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt2,rt2,rt1,rt2,rt2,rt26,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt5,rt2,rt2,rt1,rt86,rt112,rt163,rt360,rt142,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt142,rt142,rt142,rt116],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt1,rt2,rt2,rt2,rt0,rt2,rt26,rt0,rt9,rt0,rt2,rt1,rt2,rt9,rt0,rt2,rt0,rt1,rt86,rt432,rt514,rt360,rt58,rt460] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt1,rt304,rt12,rt12,rt12,rt304,rt12,rt12,rt12,rt304,rt12,rt433,rt142,rt142,rt58,rt460],
quote90 0 143940659853 0 250671290 990891 0 0 [rt0,rt0,rt1,rt0,rt2,rt5,rt1,rt9,rt5,rt1,rt2,rt2,rt1,rt5,rt2,rt1,rt0,rt9,rt1,rt434,rt435,rt515,(192189881,1349428),(124264655,2159629),(135585537,1968986)] [rt164,rt0,rt164,rt164,rt2,rt2,rt264,rt264,rt1,rt2,rt265,rt98,rt98,rt98,rt265,rt98,rt98,rt98,rt265,rt98,rt438,(135222002,1974460),(135222002,1974460),(124264655,2159629),(135585537,1968986)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt0,rt2,rt2,rt0,rt0,rt1,rt26,rt1,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt5,rt0,rt86,rt440,rt516,rt360,(119479104,2251511),rt461] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt258,rt258,rt201,rt12,rt12,rt12,rt201,rt12,rt12,rt12,rt201,rt12,rt441,rt142,rt142,(119479104,2251511),rt461],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt2,rt1,rt1,rt2,rt2,rt2,rt26,rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt0,rt2,rt86,rt112,rt163,rt360,rt142,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt127,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt142,rt142,rt142,rt116],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt17,rt1,rt17,rt17,rt0,rt2,rt26,rt2,rt2,rt0,rt1,rt1,rt1,rt2,rt2,rt2,rt0,rt9,rt86,rt112,rt163,rt360,rt142,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt5,rt127,rt38,rt12,rt12,rt12,rt38,rt12,rt12,rt12,rt38,rt12,rt113,rt142,rt142,rt142,rt116]]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 101303582148898336 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 vx1 101303582148898336 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 101303582148898336 ≤ 104198629396651152 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![525913376677,96521480763,10765776713,0],
vx0,
![0,0,5571269418,0],
vx79,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,704952028658,38464864873,2355336580],
![17256144161001,0,37940503232,0],
vx0,
![14552685066310,610941663613,25889362502,0],
vx18] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx80
  | some i => match i.val with
    | 1 => ![635935335964,51513263387,12004901549,249721133]
    | 3 => ![585363808968,51513468655,11046669229,249721556]
    | 4 => ![585363808968,51513468655,11046669229,249721556]
    | 5 => ![2105468506391,105928267619,18080706119,417306807]
    | 7 => vx80
    | 9 => ![1807852646605,105928267619,18319255202,417306539]
    | 10 => ![1807852646605,105928267619,18080706121,417306807]
    | 12 => ![1828509507605,106169319304,20027840215,412380540]
    | 13 => vx80
    | 15 => ![2462647867607,105928267619,18080706582,417306807]
    | 16 => ![3327604444936,243580756475,40633129001,215546324]
    | 17 => ![1866603067606,105928267619,18080706119,417306807]
    | 18 => ![1807852646605,105928267619,18080706121,417306807]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt5,rt1,rt353,rt5,rt187,rt2,rt2,rt1,rt5,rt2,rt1,rt0,rt9,rt1,rt0,rt0,rt330,rt331,rt332,(124337690,2158226),rt139,rt140] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt361,rt361,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,(87482209,3119835),(87482209,3119835),rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt2,rt2,rt272,rt101,rt1,rt102,rt2,rt0,rt316,rt2,rt0,rt5,rt0,rt9,rt0,rt0,rt0,rt206,rt207,rt208,(123252489,2179062),rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt528,rt528,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt2,rt2,rt1,rt101,rt0,rt102,rt0,rt0,rt316,rt2,rt2,rt0,rt0,rt2,rt2,rt0,rt1,rt206,rt207,rt208,(123252489,2179062),rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt528,rt528,rt69,rt70],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt1,rt1,rt0,rt0,rt1,rt5,rt2,rt26,rt5,rt5,rt0,rt0,rt2,rt0,rt1,rt0,rt2,rt1,rt9,rt132,rt529,rt530,rt363,rt266,rt267] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt531,rt1,rt277,rt19,rt19,rt19,rt277,rt19,rt19,rt19,rt277,rt19,rt1,rt228,rt228,rt266,rt267],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt2,rt1,rt0,rt0,rt1,rt26,rt2,rt2,rt1,rt1,rt2,rt1,rt2,rt0,rt2,rt0,rt0,rt132,rt169,rt170,rt363,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt228,rt228,rt31,rt48],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt190,rt1,rt0,rt0,rt0,rt1,rt5,rt1,rt1,rt5,rt0,rt1,rt532,rt169,rt170,(125777582,2130580),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt143,rt143,rt143,rt50,rt143,rt143,rt143,rt50,rt143,rt5,(88495297,3084747),(88495297,3084747),rt31,rt48],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt0,rt1,rt2,rt2,(254657786,976884),rt26,rt9,rt2,rt397,rt1,rt5,rt2,rt9,rt2,rt2,rt0,rt2,rt132,rt169,rt170,rt363,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt228,rt228,rt31,rt48],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt0,rt2,rt1,rt2,rt1,rt0,rt0,rt303,rt1,rt1,rt5,rt2,rt0,rt1,rt1,rt0,rt1,rt1,rt2,rt533,rt534,rt535,(127712560,2093429),rt442,rt443] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt398,rt398,rt278,rt144,rt144,rt144,rt278,rt144,rt144,rt144,rt278,rt144,(147068287,1796516),(89856719,3037593),(89856719,3037593),rt442,rt443],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt17,rt26,rt17,rt1,rt0,rt17,rt2,rt17,rt1,rt5,rt34,rt1,rt1,rt132,rt169,rt170,rt363,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt228,rt228,rt31,rt48],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt2,rt0,rt5,rt0,rt0,rt0,rt26,rt0,rt93,rt1,rt2,rt0,rt0,rt9,rt0,rt0,rt0,rt0,rt132,rt536,rt537,rt363,rt307,rt269] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt0,rt279,rt19,rt19,rt19,rt279,rt19,rt19,rt19,rt279,rt19,(167932226,1558258),rt228,rt228,rt307,rt269],
quote90 0 243579975656 0 250671290 990891 0 0 [rt2,rt1,rt5,rt1,rt2,rt1,rt1,rt9,rt1,rt1,rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt2,rt0,rt538,rt539,rt540,(151048108,1751068),(112464403,2398771),(127074070,2105688)] [rt171,rt171,rt171,rt171,rt171,rt171,rt364,rt364,rt2,rt2,rt301,rt145,rt145,rt145,rt301,rt145,rt145,rt145,rt301,rt145,rt0,(106275276,2546340),(106275276,2546340),(112464403,2398771),(127074070,2105688)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt2,rt0,rt5,rt0,rt1,rt1,rt1,rt26,rt2,rt1,rt0,rt9,rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt132,rt541,rt542,rt363,rt270,rt271] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt365,rt365,rt280,rt19,rt19,rt19,rt280,rt19,rt19,rt19,rt280,rt19,rt5,rt228,rt228,rt270,rt271],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt1,rt0,rt1,rt2,rt0,rt5,rt26,rt2,rt0,rt397,rt2,rt0,rt0,rt2,rt1,rt2,rt1,rt1,rt132,rt169,rt170,rt363,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt228,rt228,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt39,rt17,rt34,rt151,rt0,rt2,rt26,rt0,rt5,rt0,rt2,rt1,rt1,rt2,rt2,rt0,rt0,rt0,rt132,rt169,rt170,rt363,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt228,rt228,rt31,rt48]]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 99958632600421792 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 vx1 99958632600421792 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 99958632600421792 ≤ 102950001696698992 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx19,
vx52,
vx53,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,479581674134,103371695078,1493005206],
vx20,
vx34,
![0,595125752547,1247561024,0],
vx18] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => vx70
    | 3 => vx54
    | 4 => vx54
    | 5 => ![2105468493516,105928267619,18080706590,417307406]
    | 7 => vx15
    | 9 => ![1807852646606,105928267619,18319255055,417307406]
    | 10 => vx15
    | 12 => ![1807852646606,107291996163,20353630967,417307406]
    | 13 => vx15
    | 15 => ![2462647867608,105928267619,18080706590,417307406]
    | 16 => ![3018281385527,164097412161,46070797145,309480316]
    | 17 => ![1866603067607,105928267619,18080706590,417307406]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt187,rt0,rt0,rt390,rt2,rt9,rt2,rt0,rt2,rt0,rt1,rt2,rt243,rt202,rt203,(152244600,1737405),rt139,rt140] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt444,rt444,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt9,rt9,rt0,rt272,rt101,rt1,rt102,rt2,rt0,rt177,rt1,rt9,rt0,rt0,rt0,rt0,rt391,rt0,rt141,rt114,rt115,rt445,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt5,rt273,rt273,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt1,rt0,rt0,rt101,rt0,rt102,rt0,rt1,rt177,rt0,rt0,rt0,rt2,rt0,rt1,rt391,rt1,rt141,rt114,rt115,rt445,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt0,rt273,rt273,rt69,rt70],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt1,rt0,rt0,rt1,rt522,rt0,rt26,rt2,rt1,rt67,rt2,rt1,rt0,rt0,rt2,rt2,rt2,rt9,rt46,rt308,rt309,rt165,rt266,rt267] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt1,rt31,rt31,rt266,rt267],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt0,rt2,rt2,rt2,rt2,rt26,rt0,rt0,rt67,rt0,rt0,rt1,rt5,rt0,rt259,rt2,rt1,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt0,rt0,rt0,rt0,rt242,rt1,rt190,rt1,rt9,rt352,rt2,rt0,rt9,rt0,rt0,rt0,rt2,rt1,rt310,rt54,rt55,(153684492,1720962),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt0,rt446,rt446,rt31,rt48],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt26,rt0,rt1,rt67,rt1,rt1,rt0,rt1,rt1,rt2,rt1,rt0,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt31,rt31,rt31,rt48],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt17,rt1,rt0,rt2,rt0,rt5,rt1,rt392,rt0,rt0,rt0,rt0,rt34,rt1,rt17,rt2,rt5,rt17,rt5,rt311,rt54,rt55,(155988429,1694652),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt5,rt447,rt447,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt26,rt0,rt1,rt67,rt0,rt1,rt2,rt1,rt1,rt1,rt0,rt1,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt5,rt0,rt0,rt1,rt0,rt1,rt0,rt26,rt1,rt2,rt67,rt9,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt46,rt312,rt313,rt165,rt307,rt269] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt274,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt1,rt31,rt31,rt307,rt269],
quote90 0 164096621165 0 202924386 1260521 0 0 [rt2,rt1,rt34,rt2,rt5,rt0,rt5,rt2,rt0,rt2,rt9,rt1,rt0,rt5,rt2,rt2,rt2,rt2,rt2,rt393,rt394,rt395,(185113192,1408040),rt448,rt449] [rt99,rt99,rt99,rt99,rt99,rt99,rt120,rt120,rt499,rt0,rt120,rt82,rt82,rt82,rt120,rt82,rt82,rt82,rt120,rt82,rt2,rt450,rt450,rt448,rt449],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt1,rt2,rt1,rt26,rt0,rt0,rt67,rt0,rt1,rt0,rt0,rt0,rt2,rt2,rt0,rt46,rt314,rt315,rt165,rt270,rt271] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,(192561090,1346354),rt31,rt31,rt270,rt271],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt2,rt2,rt0,rt2,rt5,rt0,rt26,rt9,rt2,rt1,rt1,rt1,rt5,rt0,rt5,rt0,rt0,rt1,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt5,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt5,rt17,rt17,rt5,rt1,rt9,rt26,rt0,rt0,rt67,rt2,rt5,rt0,rt1,rt0,rt0,rt0,rt0,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt31,rt31,rt31,rt48]]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 98449541498419301 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 vx1 98449541498419301 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 98449541498419301 ≤ 101440910594696501 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx19,
vx0,
vx55,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,110374780227,72832333],
![16907999857001,0,0,1253203505],
vx0,
vx35,
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx40
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx16
    | 4 => vx16
    | 5 => ![2105468493516,105928267619,18080706583,417306554]
    | 7 => vx40
    | 9 => ![1807852646606,105928267619,18319255380,417306554]
    | 10 => vx40
    | 12 => vx71
    | 13 => vx40
    | 15 => ![2462647867608,105928267619,18080706583,417306554]
    | 16 => vx72
    | 17 => ![1866603067607,105928267619,18080706583,417306554]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt1,rt5,rt2,rt353,rt2,rt187,rt1,rt2,rt1,rt2,rt1,rt1,rt5,rt0,rt1,rt1,rt1,rt243,rt202,rt203,rt275,rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt354,rt354,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt9,rt9,rt5,rt272,rt101,rt0,rt102,rt0,rt0,rt5,rt1,rt1,rt0,rt0,rt5,rt2,rt391,rt0,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt0,rt223,rt223,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt0,rt5,rt2,rt101,rt5,rt102,rt2,rt0,rt177,rt0,rt1,rt2,rt2,rt0,rt2,rt1,rt9,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt1,rt223,rt223,rt88,rt89],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt26,rt1,rt2,rt67,rt5,rt0,rt2,rt1,rt2,rt2,rt0,rt2,rt46,rt308,rt309,rt79,rt29,rt245] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt2,rt90,rt90,rt29,rt245],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt2,rt0,rt5,rt5,rt2,rt2,rt26,rt0,rt0,rt67,rt0,rt5,rt5,rt0,rt0,rt259,rt2,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt5,rt0,rt1,rt2,rt2,rt190,rt0,rt0,rt352,rt2,rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt310,rt54,rt55,rt396,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt1,rt451,rt451,rt29,rt40],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt1,rt0,rt1,rt1,rt522,(254657786,976884),rt26,rt2,rt0,rt67,rt1,rt0,rt9,rt9,rt0,rt0,rt2,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt5,rt1,rt5,rt1,rt0,rt1,rt0,rt392,rt2,rt39,rt17,rt1,rt1,rt0,rt17,rt0,rt39,rt17,rt5,rt311,rt54,rt55,rt452,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt5,rt453,rt453,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt2,rt1,rt0,rt1,rt0,rt0,rt26,rt1,rt0,rt67,rt0,rt1,rt0,rt0,rt5,rt5,rt0,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt5,rt0,rt0,rt0,rt0,rt26,rt5,rt9,rt1,rt2,rt2,rt9,rt523,rt0,rt5,rt17,rt2,rt46,rt312,rt313,rt79,rt29,rt246] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt1,rt90,rt90,rt29,rt246],
quote90 0 152947978302 0 250671290 990891 0 0 [rt5,rt0,rt9,rt2,rt2,rt2,rt5,rt9,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt1,rt5,rt0,rt0,(147484303,1791766),(59475771,4656317),(91440119,2982752),(188469727,1380240),rt454,rt455] [rt205,rt205,rt205,rt205,rt205,rt205,rt237,rt237,rt456,rt456,rt237,rt5,rt5,rt5,rt237,rt5,rt5,rt5,rt237,rt5,rt0,rt457,rt457,rt454,rt455],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt5,rt0,rt0,rt1,rt1,rt0,rt2,rt26,rt1,rt1,rt67,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt46,rt314,rt315,rt79,rt29,rt247] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt5,rt90,rt90,rt29,rt247],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt2,rt0,rt2,rt2,rt0,rt0,rt26,rt2,rt0,rt67,rt0,rt2,rt1,rt0,rt2,rt5,rt0,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt17,rt1,rt5,rt17,rt0,rt1,rt26,rt2,rt2,rt67,rt2,rt34,rt0,rt2,rt9,rt2,rt1,rt1,rt46,rt54,rt55,rt5,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt90,rt90,rt29,rt40]]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 99181821437409599 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 vx1 99181821437409599 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 99181821437409599 ≤ 102173190533686799 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![525913376677,0,16337046130,0],
![0,96521480763,0,0],
vx0,
vx79,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,432800923445,38464864873,149105761],
![17256144161001,272151105213,70323990889,1287864838],
vx81,
![0,610941663613,1247536870,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx41
  | some i => match i.val with
    | 1 => ![635935335964,51513263387,12004901825,249721133]
    | 3 => ![585363808968,51513468655,11046669434,249721271]
    | 4 => ![585363808968,51513468655,11046669434,249721271]
    | 5 => ![2105468506391,105928267619,18080706590,417306539]
    | 7 => vx41
    | 9 => ![1807852646605,105928267619,18319255023,417306539]
    | 10 => vx41
    | 12 => ![1828509507605,106169319304,20027840597,415466628]
    | 13 => vx41
    | 15 => ![2462647867607,105928267619,18080706590,417306539]
    | 16 => ![3327604444936,141511966239,40633129380,302086163]
    | 17 => ![1866603067606,105928267619,18080706590,417306539]
    | 18 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt0,rt1,rt1,rt0,rt1,rt187,rt0,rt1,rt1,rt0,rt0,rt9,rt2,rt2,rt0,rt1,rt0,rt330,rt331,rt332,(161012081,1637284),rt188,rt189] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt361,rt361,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,(113285766,2379188),(113285766,2379188),rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt93,rt1,rt2,rt101,rt0,rt102,rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt1,(234975644,1079526),rt0,rt1,rt206,rt207,rt208,(159926881,1649676),rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt543,rt543,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt1,rt0,rt0,rt101,rt0,rt102,rt0,rt5,rt5,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt5,rt206,rt207,rt208,(159926881,1649676),rt103,rt104] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt543,rt543,rt103,rt104],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt1,rt1,rt2,rt1,rt1,rt2,rt0,rt26,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt544,rt0,rt9,rt132,rt529,rt530,rt366,rt344,rt345] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt1,rt277,rt19,rt19,rt19,rt277,rt19,rt19,rt19,rt277,rt19,(156180586,1692457),rt61,rt61,rt344,rt345],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt1,rt2,rt2,rt0,rt2,rt0,rt26,rt0,rt1,rt1,rt2,rt0,rt2,rt5,rt2,rt544,rt1,rt0,rt132,rt169,rt170,rt366,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt61,rt61,rt61,rt87],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt0,rt2,rt0,rt5,rt242,rt0,rt190,rt0,rt9,rt5,rt9,rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt532,rt169,rt170,(162451974,1620841),rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt143,rt143,rt143,rt50,rt143,rt143,rt143,rt50,rt143,rt180,(114298853,2355032),(114298853,2355032),rt61,rt87],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt0,rt9,rt2,rt0,rt2,rt26,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt1,rt2,rt1,rt2,rt132,rt169,rt170,rt366,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt61,rt61,rt61,rt87],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt1,rt17,rt5,rt0,rt1,rt1,rt0,rt303,rt0,rt151,rt1,rt0,rt5,rt1,rt5,rt0,rt5,rt5,rt17,rt533,rt534,rt535,(164386952,1598744),rt346,rt347] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt398,rt398,rt278,rt144,rt144,rt144,rt278,rt144,rt144,rt144,rt278,rt144,(147068287,1796516),(115660276,2324833),(115660276,2324833),rt346,rt347],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt2,rt2,rt0,rt1,rt2,rt1,rt26,rt9,rt0,rt0,rt1,rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt132,rt169,rt170,rt366,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt61,rt61,rt61,rt87],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt2,rt0,rt1,rt1,rt1,rt26,rt2,rt0,rt0,rt9,rt2,rt0,(307301324,791908),rt0,rt5,rt0,rt5,rt132,rt536,rt537,rt366,rt348,rt349] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt0,rt279,rt19,rt19,rt19,rt279,rt19,rt19,rt19,rt279,rt19,(167932226,1558258),rt61,rt61,rt348,rt349],
quote90 0 141511184875 0 250671290 990891 0 0 [rt0,rt1,rt39,rt2,rt1,rt5,rt2,rt9,rt2,rt2,rt1,rt2,rt1,rt2,rt1,rt1,rt5,rt1,rt1,rt538,rt539,rt540,(187722499,1386429),(118633058,2267755),(131532330,2030022)] [rt171,rt171,rt171,rt171,rt171,rt171,rt364,rt364,rt0,rt0,rt0,rt145,rt145,rt145,rt301,rt145,rt145,rt145,rt301,rt145,rt1,(132078833,2021792),(132078833,2021792),(118633058,2267755),(131532330,2030022)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt1,rt26,rt0,rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt132,rt541,rt542,rt366,rt350,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt365,rt365,rt280,rt19,rt19,rt19,rt280,rt19,rt19,rt19,rt280,rt19,(148321616,1782204),rt61,rt61,rt350,rt351],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt1,rt2,rt1,rt0,rt0,rt5,rt26,rt2,rt5,rt0,rt2,rt0,rt2,rt0,rt1,rt2,rt2,rt0,rt132,rt169,rt170,rt366,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt61,rt61,rt61,rt87],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt39,rt1,rt1,rt39,rt17,rt5,rt0,rt26,rt1,rt1,rt1,rt2,rt39,rt0,rt0,rt2,rt0,rt0,rt0,rt132,rt169,rt170,rt366,rt61,rt87] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt61,rt61,rt61,rt87]]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 99044902771070450 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 vx1 99044902771070450 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 99044902771070450 ≤ 101939950018823266 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx19,
vx52,
vx53,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,103371695078,72832333],
![16907999857001,0,0,1420172874],
vx34,
![0,377368402134,1247561024,0],
![24615451164691,217757350414,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx42
  | some i => match i.val with
    | 1 => vx70
    | 3 => ![585363815999,51513487354,11046669165,249721334]
    | 4 => ![585363815999,51513487354,11046669165,249721334]
    | 5 => ![2105468493516,105928267619,18080706590,417307405]
    | 7 => vx42
    | 9 => ![1807852646606,105928267619,18319255055,417307405]
    | 10 => vx42
    | 12 => ![1807852646606,107291996163,20353630815,417307405]
    | 13 => vx42
    | 15 => ![2462647867608,105928267619,18080706590,417307405]
    | 16 => ![3018281385527,229315689636,46070797145,309480315]
    | 17 => ![1866603067607,105928267619,18080706590,417307405]
    | 18 => vx42
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt0,rt2,rt0,rt353,rt2,rt187,rt0,rt5,rt5,rt5,rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt243,rt202,rt203,(152244600,1737405),rt139,rt140] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt444,rt444,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt0,rt1,rt2,rt101,rt5,rt102,rt0,rt1,rt1,rt1,rt1,rt0,rt2,rt1,rt0,rt5,rt1,rt141,rt114,rt115,rt445,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt317,rt273,rt273,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt1,rt1,rt2,rt101,rt1,rt102,rt2,rt1,rt177,rt0,rt2,rt1,rt1,rt2,rt1,rt1,rt2,rt141,rt114,rt115,rt445,rt69,rt70] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt317,rt273,rt273,rt69,rt70],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt0,rt0,rt0,rt5,rt2,rt0,rt26,rt2,rt0,rt1,rt1,rt2,rt0,rt5,rt2,rt259,rt0,rt9,rt46,rt308,rt309,rt165,rt266,rt267] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt0,rt31,rt31,rt266,rt267],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt9,rt0,rt0,rt5,rt5,rt9,rt26,rt0,rt0,rt1,rt1,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt0,rt0,rt1,rt2,rt242,rt0,rt190,rt2,rt9,rt352,rt9,rt0,rt9,rt2,rt1,rt0,rt2,rt0,rt310,rt54,rt55,(153684492,1720962),rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt244,rt446,rt446,rt31,rt48],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt0,rt2,rt1,rt2,rt1,rt0,rt26,rt2,rt1,rt67,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt2,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt31,rt31,rt31,rt48],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt34,rt17,rt17,rt1,rt0,rt0,rt1,rt5,rt1,rt17,rt39,rt0,rt1,rt0,rt17,rt0,rt5,rt17,rt17,rt311,rt54,rt55,rt1,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt1,rt447,rt447,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt0,rt1,rt2,rt1,rt5,rt26,rt0,rt0,rt67,rt2,rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt5,rt1,rt0,rt1,rt2,rt5,rt0,rt26,rt2,rt9,rt1,rt9,rt0,rt2,rt9,rt2,rt1,rt2,rt2,rt46,rt312,rt313,rt165,rt307,rt269] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt274,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt0,rt31,rt31,rt307,rt269],
quote90 0 229314908817 0 250671290 990891 0 0 [rt2,rt2,rt39,rt2,rt5,rt0,rt0,rt9,rt5,rt5,rt0,rt2,rt0,rt5,rt1,rt0,rt0,rt1,rt0,rt393,rt394,rt395,(185113192,1408040),rt448,rt449] [rt99,rt99,rt99,rt99,rt99,rt99,rt120,rt120,rt0,rt1,rt120,rt82,rt82,rt82,rt120,rt82,rt82,rt82,rt120,rt82,rt525,rt450,rt450,rt448,rt449],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt26,rt2,rt1,rt1,rt2,rt1,rt0,rt1,rt0,rt1,rt5,rt0,rt46,rt314,rt315,rt165,rt270,rt271] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt0,rt31,rt31,rt270,rt271],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt1,rt5,rt2,rt2,rt1,rt26,rt0,rt0,rt67,rt0,rt0,rt1,rt2,rt5,rt1,rt0,rt2,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt31,rt31,rt31,rt48],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt39,rt5,rt1,rt34,rt1,rt1,rt0,rt26,rt1,rt1,rt67,rt0,rt5,rt0,rt0,rt0,rt1,rt0,rt0,rt46,rt54,rt55,rt165,rt31,rt48] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt31,rt31,rt31,rt48]]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 96506872837292918 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 vx1 96506872837292918 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 96506872837292918 ≤ 99401920085045734 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx73,
![0,67053815980,7553352690,0],
vx0,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,479581674134,110374780227,1326030084],
vx20,
![16895575865799,0,0,0],
![0,595125752547,0,5754],
![24369135476202,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx43
  | some i => match i.val with
    | 1 => vx22
    | 3 => ![585363815999,51513487353,11046669220,249721334]
    | 4 => ![585363815999,51513487353,11046669220,249721334]
    | 5 => ![2105468493516,105928267619,18080706583,417307288]
    | 7 => vx43
    | 9 => ![1807852646606,105928267619,18319255380,417306554]
    | 10 => vx43
    | 12 => vx71
    | 13 => vx43
    | 15 => ![2462647867608,105928267619,18080706583,417307288]
    | 16 => vx72
    | 17 => ![1866603067607,105928267619,18080706583,417307288]
    | 18 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt5,rt0,rt2,rt1,rt1,rt0,rt0,rt187,rt0,rt0,rt390,rt0,rt0,rt0,rt2,rt9,rt0,rt0,rt0,rt243,rt202,rt203,rt275,rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt1,rt354,rt354,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,(292538085,843783),rt9,rt0,rt2,rt101,rt1,rt102,rt0,rt1,rt177,rt0,rt5,rt0,rt2,rt0,rt1,rt391,rt0,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt1,rt223,rt223,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt0,rt1,rt5,rt101,rt0,rt102,rt5,rt1,rt1,rt2,rt5,rt1,rt0,rt1,rt1,rt1,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt317,rt223,rt223,rt88,rt89],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt2,rt5,rt1,rt0,rt0,rt0,rt26,rt0,rt1,rt67,rt0,rt0,rt2,rt5,rt2,rt259,rt1,rt2,rt46,rt308,rt309,rt79,rt29,rt245] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt1,rt90,rt90,rt29,rt245],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt5,rt0,rt2,rt2,rt1,rt2,rt2,rt26,rt0,rt0,rt67,rt0,rt2,rt1,rt5,rt1,rt2,rt0,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt5,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt190,rt9,rt0,rt352,rt5,rt5,rt9,rt2,rt0,rt0,rt1,rt1,rt310,rt54,rt55,rt396,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt0,rt451,rt451,rt29,rt40],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt2,rt2,rt2,rt2,rt2,rt2,rt9,rt26,rt9,rt1,rt67,rt1,rt0,rt2,rt2,rt0,rt5,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt90,rt90,rt29,rt40],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt39,rt17,rt1,rt0,rt1,rt0,rt2,rt392,rt2,rt17,rt34,rt5,rt39,rt0,rt39,rt2,rt17,rt17,rt5,rt311,rt54,rt55,rt1,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt0,rt453,rt453,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt1,rt0,rt2,rt2,rt5,rt0,rt26,rt5,rt0,rt67,rt2,rt2,rt2,rt2,rt0,rt1,rt2,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt1,rt1,rt2,rt26,rt2,rt9,rt1,rt9,rt5,rt1,rt9,rt2,rt259,rt5,rt2,rt46,rt312,rt313,rt79,rt29,rt246] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt1,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt0,rt90,rt90,rt29,rt246],
quote90 0 152947978302 0 327800896 719879 0 0 [rt2,rt1,rt5,rt0,rt1,rt2,rt0,rt9,rt1,rt0,rt1,rt2,rt5,rt0,rt2,rt2,rt0,rt1,rt2,(147484303,1791766),(59475771,4656317),(91440119,2982752),(188469727,1380240),rt454,rt455] [rt205,rt205,rt205,rt205,rt205,rt205,rt237,rt237,rt456,rt456,rt237,rt5,rt5,rt5,rt237,rt5,rt5,rt5,rt237,rt5,rt2,rt457,rt457,rt454,rt455],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt2,rt0,rt9,rt26,rt2,rt2,rt67,rt2,rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt46,rt314,rt315,rt79,rt29,rt247] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt5,rt90,rt90,rt29,rt247],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt0,rt5,rt1,rt0,rt5,rt0,rt26,rt0,rt0,rt67,rt0,rt1,rt2,rt0,rt0,rt1,rt0,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt5,rt5,rt5,rt17,rt0,rt1,rt26,rt0,rt1,rt5,rt2,rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt46,rt54,rt55,rt5,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt90,rt90,rt29,rt40]]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 97239155735433324 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 vx1 97239155735433324 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 97239155735433324 ≤ 100134202983186140 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![525913376677,96521480763,16337046130,0],
vx0,
vx0,
vx79,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,432800923445,33364653128,149105761],
![17256144161001,272151105213,83191782935,1132524325],
vx0,
![18703842708899,610941663613,221218,0],
![24496910892102,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx44
  | some i => match i.val with
    | 1 => ![635935335964,51513263387,12004901819,249721133]
    | 3 => ![585363808968,51513468655,11046669230,249721271]
    | 4 => ![585363808968,51513468655,11046669230,249721271]
    | 5 => ![2105468506391,105928267619,18080706584,417306836]
    | 7 => vx44
    | 9 => ![1807852646605,105928267619,18319255303,417306836]
    | 10 => vx44
    | 12 => ![1828509507605,106169319304,20027840339,415824681]
    | 13 => vx44
    | 15 => ![2462647867607,105928267619,18080706584,417306836]
    | 16 => ![3327604443207,141511966239,40633129374,308290006]
    | 17 => ![1866603067606,105928267619,18080706584,417306836]
    | 18 => vx44
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt2,rt2,rt1,rt2,rt187,rt5,rt0,rt500,rt0,rt0,rt2,rt0,rt1,rt5,rt2,rt2,rt330,rt331,rt332,(169808888,1536827),rt367,rt225] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt361,rt361,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,rt367,rt367,rt367,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt9,rt2,rt2,rt272,rt101,rt0,rt102,rt1,rt0,rt316,rt0,rt1,rt1,rt2,rt0,rt0,rt2,rt0,rt206,rt207,rt208,rt545,rt106,rt131] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt5,rt106,rt106,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt2,rt0,rt2,rt101,rt1,rt102,rt5,rt1,rt316,rt2,rt1,rt5,rt2,rt1,rt0,rt9,rt1,rt206,rt207,rt208,rt545,rt106,rt131] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt106,rt106,rt106,rt131],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt0,rt0,rt5,rt1,rt2,rt2,rt26,rt1,rt0,rt397,rt0,rt2,rt2,rt0,rt5,rt544,rt9,rt9,rt132,rt529,rt530,rt248,rt58,rt458] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt531,rt531,rt277,rt19,rt19,rt19,rt277,rt19,rt19,rt19,rt277,rt19,(156180586,1692457),rt58,rt58,rt58,rt458],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt1,rt1,rt0,rt0,rt5,rt1,rt26,rt1,rt0,rt397,rt0,rt0,rt0,rt1,rt9,rt544,rt2,rt2,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt5,rt2,rt1,rt1,rt242,rt0,rt190,rt5,rt9,rt1,rt2,rt5,rt9,rt0,rt2,rt0,rt1,rt0,rt532,rt169,rt170,(171248781,1522870),rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt143,rt143,rt143,rt50,rt143,rt143,rt143,rt50,rt143,rt5,rt546,rt546,rt58,rt116],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt2,rt1,rt1,rt2,rt9,rt1,rt1,rt26,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt39,rt1,rt34,rt0,rt2,rt1,rt2,rt303,rt0,rt17,rt39,rt1,rt5,rt0,rt1,rt0,rt1,rt5,rt17,rt533,rt534,rt535,rt0,rt547,rt459] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt1,rt398,rt278,rt144,rt144,rt144,rt278,rt144,rt144,rt144,rt278,rt144,rt1,rt548,rt548,rt547,rt459],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt9,rt5,rt0,rt0,rt0,rt0,rt0,rt26,rt2,rt5,rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt5,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt2,rt2,rt1,rt2,rt5,rt26,rt0,rt93,rt397,rt9,rt2,rt2,rt9,rt5,rt1,rt2,rt1,rt132,rt536,rt537,rt248,rt58,rt460] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt5,rt0,rt279,rt19,rt19,rt19,rt279,rt19,rt19,rt19,rt279,rt19,rt1,rt58,rt58,rt58,rt460],
quote90 0 141511184875 0 327800896 719879 0 0 [rt0,rt0,rt151,rt0,rt2,rt1,rt2,rt9,rt5,rt1,rt0,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt538,rt539,rt540,(196519306,1313570),rt549,rt550] [rt171,rt171,rt171,rt171,rt171,rt171,rt364,rt364,rt0,rt2,rt301,rt145,rt145,rt145,rt301,rt145,rt145,rt145,rt301,rt145,rt0,rt551,rt551,rt549,rt550],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt5,rt0,rt1,rt0,rt1,rt0,rt26,rt2,rt2,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt0,rt5,rt132,rt541,rt542,rt248,rt58,rt461] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt365,rt365,rt280,rt19,rt19,rt19,rt280,rt19,rt19,rt19,rt280,rt19,(148321616,1782204),rt58,rt58,rt58,rt461],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt2,rt2,rt1,rt2,rt1,rt26,rt1,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt2,rt2,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt17,rt17,rt1,rt17,rt5,rt0,rt26,rt1,rt1,rt0,rt2,rt39,rt0,rt9,rt1,rt1,rt2,rt0,rt132,rt169,rt170,rt0,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt1,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116]]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 101792477002366351 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 vx1 101792477002366351 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 101792477002366351 ≤ 104783846098643551 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx73,
![0,0,1452035671,0],
vx55,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,110374780227,1326035837],
![16907999857001,0,0,0],
vx0,
vx35,
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx16
    | 4 => vx16
    | 5 => vx74
    | 7 => vx6
    | 9 => vx75
    | 10 => vx6
    | 12 => ![1807852646606,107291996163,20353630655,440884924]
    | 13 => vx6
    | 15 => vx76
    | 16 => ![3018281383798,228669247496,46070796909,320844745]
    | 17 => vx77
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt5,rt2,rt2,rt0,rt0,rt0,rt187,rt0,rt1,rt1,rt1,rt0,rt2,rt5,rt0,rt2,rt2,rt0,rt243,rt202,rt203,rt275,rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt9,rt2,rt0,rt272,rt101,rt2,rt102,rt2,rt1,rt177,rt0,rt0,rt0,rt0,rt5,rt2,rt5,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt5,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt1,rt1,rt0,rt272,rt101,rt2,rt102,rt0,rt5,rt177,rt0,rt1,rt1,rt0,rt0,rt5,rt1,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt0,rt130,rt130,rt88,rt89],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt2,rt0,rt2,rt0,rt2,rt1,rt26,rt0,rt0,rt67,rt2,rt2,rt0,rt1,rt2,rt259,rt1,rt2,rt46,rt308,rt309,rt79,rt29,rt245] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt5,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt2,rt62,rt62,rt29,rt245],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt1,rt1,rt2,rt2,rt1,rt26,rt5,rt0,rt67,rt1,rt1,rt1,rt2,rt1,rt259,rt0,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt0,rt2,rt2,rt1,rt242,rt0,rt190,rt2,rt9,rt5,rt0,rt2,rt9,rt5,rt0,rt0,rt0,rt0,rt310,rt54,rt55,rt396,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt0,rt355,rt355,rt29,rt40],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt2,rt2,rt2,rt1,rt1,rt0,rt26,rt2,rt1,rt67,rt0,rt0,rt0,rt5,rt0,rt0,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt1,rt5,rt17,rt2,rt0,rt0,rt2,rt5,rt2,rt39,rt151,rt1,rt5,rt1,rt5,rt0,rt5,rt17,rt17,rt311,rt54,rt55,rt452,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt0,rt356,rt356,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt26,rt0,rt0,rt67,rt0,rt2,rt2,rt1,rt0,rt2,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt26,rt0,rt9,rt5,rt2,rt2,rt0,rt523,rt2,rt2,rt0,rt5,rt46,rt312,rt313,rt79,rt29,rt246] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt0,rt62,rt62,rt29,rt246],
quote90 0 228668466677 0 250671290 990891 0 0 [rt1,rt0,rt34,rt0,rt0,rt0,rt0,rt9,rt0,rt5,rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt1,rt1,rt393,rt394,rt395,rt524,rt357,rt358] [rt99,rt99,rt99,rt99,rt99,rt99,rt120,rt120,rt499,rt0,rt120,rt82,rt82,rt82,rt120,rt82,rt82,rt82,rt120,rt82,rt525,rt359,rt359,rt357,rt358],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt5,rt2,rt0,rt2,rt0,rt0,rt0,rt26,rt0,rt5,rt1,rt1,rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt46,rt314,rt315,rt79,rt29,rt247] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt0,rt62,rt62,rt29,rt247],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt26,rt2,rt5,rt67,rt0,rt1,rt1,rt0,rt2,rt2,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt34,rt5,rt5,rt5,rt1,rt1,rt26,rt2,rt0,rt67,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40]]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 99123661154052813 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 vx1 99123661154052813 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 99123661154052813 ≤ 102115030250330013 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![525913376677,0,10385544500,0],
![0,4860836787,141683389,0],
![0,0,5809818242,0],
![0,91660643976,0,932884366],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,704952028658,33364653128,149105761],
![17256144161001,0,83191782935,1132524325],
vx0,
![18703842708899,610941663613,221218,0],
![24496910892102,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx45
  | some i => match i.val with
    | 1 => ![635935335964,51513263387,12004901818,249721133]
    | 3 => ![585363808968,51513468655,11046669229,249721271]
    | 4 => ![585363808968,51513468655,11046669229,249721271]
    | 5 => ![2105468506391,105928267619,18080706583,417306836]
    | 7 => vx45
    | 9 => ![1807852646605,105928267619,18319255302,417306836]
    | 10 => vx45
    | 12 => ![1828509507605,106169319304,20027840338,415824681]
    | 13 => vx45
    | 15 => ![2462647867607,105928271371,18080706583,417306836]
    | 16 => ![3327604443207,243580756475,40633129373,308290006]
    | 17 => ![1866603067606,105928267619,18080706583,417306836]
    | 18 => vx45
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt5,rt0,rt0,rt5,rt0,rt5,rt1,rt187,rt0,rt1,rt500,rt2,rt5,rt0,rt0,rt2,rt0,rt0,rt1,rt330,rt331,rt332,(169808888,1536827),rt367,rt225] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt361,rt361,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt5,rt367,rt367,rt367,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,(292538085,843783),rt2,rt2,rt272,rt101,rt2,rt102,rt5,rt2,rt316,rt2,rt2,rt1,rt0,rt1,rt5,rt1,rt2,rt206,rt207,rt208,rt545,rt106,rt131] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt106,rt106,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt5,rt5,rt2,rt101,rt0,rt102,rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt206,rt207,rt208,rt545,rt106,rt131] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt226,rt226,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt5,rt106,rt106,rt106,rt131],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt2,rt2,rt0,rt0,rt1,rt2,rt26,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt9,rt132,rt529,rt530,rt248,rt58,rt458] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt1,rt531,rt277,rt19,rt19,rt19,rt277,rt19,rt19,rt19,rt277,rt19,(156180586,1692457),rt58,rt58,rt58,rt458],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt1,rt9,rt2,rt0,rt0,rt0,rt2,rt26,rt0,rt1,rt0,rt0,rt1,rt1,rt5,rt1,rt2,rt1,rt0,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt1,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt1,rt0,rt2,rt242,rt0,rt190,rt1,rt93,(176817832,1476745),rt9,rt2,rt9,rt0,rt0,rt1,rt1,rt2,rt532,rt169,rt170,(171248781,1522870),rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt1,rt94,rt50,rt143,rt143,rt143,rt50,rt143,rt143,rt143,rt50,rt143,rt180,rt546,rt546,rt58,rt116],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt2,rt5,rt5,rt0,rt0,rt0,rt26,rt0,rt2,rt1,rt1,rt9,rt0,rt0,rt2,rt0,rt2,rt2,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt17,rt5,rt5,rt0,rt0,rt1,rt0,rt303,rt0,rt17,rt39,rt1,rt34,rt1,rt17,rt0,rt5,rt5,rt0,rt533,rt534,rt535,rt0,rt547,rt459] [rt68,rt68,rt68,rt68,rt68,rt68,rt191,rt191,rt398,rt398,rt278,rt144,rt144,rt144,rt278,rt144,rt144,rt144,rt278,rt144,(147068287,1796516),rt548,rt548,rt547,rt459],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt26,rt2,rt1,rt397,rt2,rt2,rt1,rt5,rt1,rt0,rt2,rt2,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt0,rt2,rt1,rt2,rt1,rt26,rt0,rt2,rt1,rt2,rt5,rt2,rt9,rt1,rt1,rt0,rt1,rt132,rt536,rt537,rt248,rt58,rt460] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt0,rt0,rt279,rt19,rt19,rt19,rt279,rt19,rt19,rt19,rt279,rt19,rt1,rt58,rt58,rt58,rt460],
quote90 0 243579975656 0 250671290 990891 0 0 [rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt9,rt0,rt5,rt0,rt2,rt0,rt0,rt2,rt0,rt2,rt5,rt1,rt538,rt539,rt540,(196519306,1313570),rt549,rt550] [rt171,rt171,rt171,rt171,rt171,rt171,rt364,rt364,rt2,rt2,rt301,rt145,rt145,rt145,rt301,rt145,rt145,rt145,rt301,rt145,rt0,rt551,rt551,rt549,rt550],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt2,rt2,rt2,rt0,rt0,rt0,rt0,rt26,rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt5,rt1,rt2,rt1,rt132,rt541,rt542,rt248,rt58,rt461] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt365,rt365,rt280,rt19,rt19,rt19,rt280,rt19,rt19,rt19,rt280,rt19,(148321616,1782204),rt58,rt58,rt58,rt461],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt1,rt1,rt0,rt1,rt1,rt0,rt26,rt2,rt2,rt397,rt0,rt5,rt2,rt0,rt0,rt1,rt0,rt0,rt132,rt169,rt170,rt248,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt94,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt5,rt5,rt1,rt0,rt1,rt0,rt2,rt26,rt1,rt2,rt1,rt0,rt17,rt5,rt2,rt2,rt5,rt0,rt2,rt132,rt169,rt170,rt1,rt58,rt116] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt94,rt1,rt50,rt19,rt19,rt19,rt50,rt19,rt19,rt19,rt50,rt19,rt180,rt58,rt58,rt58,rt116]]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 99849808657786286 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 vx1 99849808657786286 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 99849808657786286 ≤ 102744855905539102 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx19,
vx52,
vx53,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,55975980109,72832333],
![16907999857001,0,54398800118,1253198231],
![0,0,0,5275],
vx35,
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx46
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx16
    | 4 => vx16
    | 5 => ![2105468493516,105928267619,18080706583,417306808]
    | 7 => vx46
    | 9 => ![1807852646606,105928267619,18319255390,417306553]
    | 10 => vx46
    | 12 => ![1807852646606,107291996163,20353630655,417306553]
    | 13 => vx46
    | 15 => ![2462647867608,105928267619,18080706583,417306808]
    | 16 => ![3018281383798,164097412161,46070796909,320844743]
    | 17 => ![1866603067607,105928267619,18080706583,417306808]
    | 18 => vx46
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt0,rt2,rt353,rt2,rt187,rt2,rt2,rt390,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt243,rt202,rt203,rt275,rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt552,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt9,rt0,rt2,rt101,rt2,rt102,rt0,rt0,rt177,rt0,rt5,rt1,rt2,rt1,rt2,rt0,rt0,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt317,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt5,rt1,rt1,rt101,rt0,rt102,rt2,rt0,rt1,rt0,rt1,rt5,rt0,rt1,rt0,rt0,rt5,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt0,rt130,rt130,rt88,rt89],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt5,rt0,rt1,rt1,rt1,rt0,rt2,rt26,rt0,rt9,rt1,rt1,rt2,rt0,rt1,rt0,rt259,rt0,rt9,rt46,rt308,rt309,rt79,rt29,rt245] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt0,rt62,rt62,rt29,rt245],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt1,rt2,rt0,rt5,rt2,rt2,rt26,rt2,rt2,rt67,rt0,rt2,rt1,rt2,rt1,rt2,rt2,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt5,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt1,rt5,rt0,rt2,rt2,rt0,rt190,rt0,rt9,rt352,rt2,rt2,rt9,rt0,rt0,rt0,rt2,rt0,rt310,rt54,rt55,rt396,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt0,rt355,rt355,rt29,rt40],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt5,rt5,rt1,rt2,rt0,rt0,rt26,rt2,rt0,rt67,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt62,rt62,rt29,rt40],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt39,rt17,rt5,rt1,rt0,rt1,rt2,rt392,rt0,rt1,rt1,rt1,rt5,rt1,rt5,rt0,rt34,rt5,rt1,rt311,rt54,rt55,rt452,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt1,rt356,rt356,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt0,rt1,rt2,rt2,rt5,rt0,rt26,rt0,rt1,rt67,rt1,rt0,rt0,rt2,rt1,rt0,rt1,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt0,rt2,rt0,rt2,rt5,rt5,rt26,rt2,rt9,rt67,rt2,rt0,rt5,rt9,rt1,rt1,rt0,rt0,rt46,rt312,rt313,rt79,rt29,rt246] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt274,rt274,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt2,rt62,rt62,rt29,rt246],
quote90 0 164096621165 0 250671290 990891 0 0 [rt0,rt2,rt5,rt1,rt1,rt1,rt0,rt9,rt0,rt1,rt0,rt1,rt1,rt2,rt2,rt2,rt2,rt1,rt0,rt393,rt394,rt395,rt524,rt357,rt358] [rt99,rt99,rt99,rt99,rt99,rt99,rt120,rt120,rt499,rt1,rt120,rt82,rt82,rt82,rt120,rt82,rt82,rt82,rt120,rt82,rt2,rt359,rt359,rt357,rt358],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt2,rt1,rt1,rt1,rt0,rt5,rt26,rt9,rt2,rt67,rt2,rt5,rt5,rt0,rt0,rt1,rt0,rt1,rt46,rt314,rt315,rt79,rt29,rt247] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt0,rt62,rt62,rt29,rt247],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt5,rt26,rt0,rt1,rt1,rt0,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt39,rt1,rt5,rt17,rt0,rt0,rt26,rt0,rt0,rt67,rt1,rt1,rt5,rt2,rt1,rt0,rt0,rt0,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40]]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 97180993800915289 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 vx1 97180993800915289 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 97180993800915289 ≤ 100076041048668105 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,4338982353,0],
![0,67053815980,9673538282,0],
vx0,
vx14,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,55975980109,1326035837],
![16907999857001,0,54398800118,0],
![16895575865799,0,0,0],
vx57,
vx21] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => vx22
    | 3 => vx16
    | 4 => vx16
    | 5 => vx74
    | 7 => vx6
    | 9 => vx75
    | 10 => vx6
    | 12 => ![1807852646606,107291996163,20353630655,417306555]
    | 13 => vx6
    | 15 => vx76
    | 16 => ![3018281383798,164097412161,46070796909,320844745]
    | 17 => vx77
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt2,rt0,rt5,rt1,rt0,rt187,rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt243,rt202,rt203,rt275,rt166,rt167] [rt10,rt10,rt10,rt10,rt10,rt10,rt52,rt52,rt193,rt193,rt52,rt14,rt14,rt14,rt52,rt14,rt14,rt14,rt52,rt14,rt0,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,(292538085,843783),rt93,rt0,rt2,rt101,rt2,rt102,rt5,rt2,rt177,rt2,rt2,rt1,rt2,rt1,rt2,rt1,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt1,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt1,rt0,rt0,rt101,rt0,rt102,rt1,rt0,rt177,rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt10,rt10,rt10,rt10,rt10,rt10,rt27,rt27,rt105,rt105,rt27,rt14,rt14,rt14,rt27,rt14,rt14,rt14,rt27,rt14,rt317,rt130,rt130,rt88,rt89],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt2,rt0,rt1,rt2,rt1,rt0,rt26,rt5,rt2,rt67,rt5,rt0,rt2,rt0,rt2,rt259,rt1,(317754666,755178),rt46,rt308,rt309,rt79,rt29,rt245] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt204,rt204,rt134,rt6,rt6,rt6,rt134,rt6,rt6,rt6,rt134,rt6,rt0,rt62,rt62,rt29,rt245],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt26,rt0,rt0,rt67,rt0,rt0,rt1,rt2,rt2,rt2,rt0,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt1,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt2,rt0,rt1,rt2,rt2,rt0,rt190,rt1,rt2,rt352,rt0,rt2,rt2,rt0,rt0,rt1,(225374747,1133742),rt0,rt310,rt54,rt55,rt396,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt56,rt56,rt56,rt8,rt56,rt56,rt56,rt8,rt56,rt0,rt355,rt355,rt29,rt40],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt2,rt1,rt2,rt0,rt1,rt26,rt0,rt1,rt67,rt2,rt0,rt0,rt0,rt2,rt2,rt2,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt62,rt62,rt29,rt40],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt17,rt34,rt5,rt2,rt2,rt1,rt1,rt392,rt1,rt34,rt17,rt2,rt1,rt1,rt5,rt2,rt39,rt17,rt1,rt311,rt54,rt55,rt452,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt57,rt57,rt57,rt8,rt57,rt57,rt57,rt8,rt57,rt0,rt356,rt356,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt0,rt1,rt0,rt0,rt5,rt1,rt26,rt2,rt0,rt1,rt0,rt2,rt2,rt2,rt0,rt5,rt5,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt244,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt1,rt1,rt2,rt2,rt2,rt26,rt0,rt2,rt67,rt9,rt2,rt1,rt9,rt2,rt0,rt1,rt0,rt46,rt312,rt313,rt79,rt29,rt246] [rt3,rt3,rt3,rt3,rt3,rt3,rt45,rt45,rt5,rt1,rt135,rt6,rt6,rt6,rt135,rt6,rt6,rt6,rt135,rt6,rt2,rt62,rt62,rt29,rt246],
quote90 0 164096621165 0 250671290 990891 0 0 [rt1,rt0,rt1,rt2,rt0,rt0,rt2,(315553351,762913),rt0,rt2,rt2,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt393,rt394,rt395,rt524,rt357,rt358] [rt99,rt99,rt99,rt99,rt99,rt99,rt120,rt120,rt0,rt0,rt120,rt82,rt82,rt82,rt120,rt82,rt82,rt82,rt120,rt82,rt525,rt359,rt359,rt357,rt358],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt26,rt5,rt0,rt1,rt2,rt0,rt5,rt1,rt0,rt1,rt2,rt5,rt46,rt314,rt315,rt79,rt29,rt247] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt194,rt194,rt53,rt6,rt6,rt6,rt53,rt6,rt6,rt6,rt53,rt6,rt0,rt62,rt62,rt29,rt247],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt1,rt2,rt0,rt0,rt2,rt0,rt26,rt1,rt0,rt67,rt0,rt9,rt0,rt2,rt2,rt0,rt2,rt2,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt17,rt151,rt1,rt5,rt5,rt2,rt2,rt26,rt2,rt2,rt67,rt0,rt17,rt2,rt0,rt0,rt0,rt2,rt1,rt46,rt54,rt55,rt79,rt29,rt40] [rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt28,rt28,rt8,rt6,rt6,rt6,rt8,rt6,rt6,rt6,rt8,rt6,rt0,rt62,rt62,rt29,rt40]]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 94958479381368087 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 vx1 94958479381368087 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 94958479381368087 ≤ 97788625755347503 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
vx47,
vx58,
vx0,
vx59,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,20120023977,1397299526],
![17780971077000,272439444732,93031197396,0],
vx0,
![17700784218660,377166625382,1432277963,0],
![24830758742340,242185208051,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901908,249721230]
    | 3 => vx23
    | 4 => vx23
    | 5 => ![1582229779039,95737736321,16617081587,456013973]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1338519965039,95737736321,17742281896,456013973]
    | 13 => vx7
    | 15 => vx60
    | 16 => ![2748211898039,135056312955,33113568900,354891093]
    | 17 => vx61
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt5,rt2,rt1,rt0,rt0,rt0,rt197,rt1,rt0,rt526,rt1,rt1,rt2,rt1,rt0,rt1,rt0,rt5,rt220,rt217,rt262,rt553,rt276,rt225] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt2,rt302,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt368,rt368,rt276,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt554,rt2,rt5,rt229,rt159,rt2,rt108,rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt2,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt9,rt0,rt2,rt159,rt5,rt108,rt0,rt5,rt299,rt1,rt0,rt1,rt1,rt2,rt2,rt0,rt0,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt2,rt2,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt5,rt1,rt47,rt0,rt25,rt2,rt2,rt178,rt5,rt2,rt0,rt0,rt0,rt9,rt2,rt9,rt42,rt318,rt399,rt117,rt370,rt371] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt5,rt0,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt5,rt21,rt319,rt32,rt32,rt370,rt371],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt5,rt0,rt0,rt47,rt2,rt25,rt0,rt0,rt0,rt0,rt1,rt5,rt1,rt0,rt2,rt5,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt5,rt0,rt0,rt0,rt0,rt0,rt2,rt25,rt0,rt93,rt0,rt9,rt2,rt9,rt5,rt0,rt2,rt0,rt1,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt25,rt0,rt0,rt178,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt39,rt17,rt0,rt0,rt39,rt0,rt198,rt0,rt39,rt39,rt1,rt5,rt2,rt1,rt0,rt1,rt5,rt1,rt320,rt59,rt83,rt1,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt5,rt7,rt60,rt372,rt372,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt0,rt1,rt0,rt47,rt0,rt25,rt9,rt2,rt1,rt2,rt2,rt1,rt2,rt0,rt0,rt2,rt5,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt5,rt0,rt1,rt0,rt0,rt5,rt25,rt0,rt93,rt5,rt9,rt0,rt0,rt9,rt0,rt2,rt1,rt2,rt42,rt321,rt400,rt117,rt373,rt374] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt1,rt0,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt5,rt32,rt32,rt373,rt374],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt0,rt2,rt17,rt5,rt5,rt2,rt2,rt401,rt5,rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt1,rt1,rt1,rt333,rt334,rt402,rt555,rt375,rt376] [rt81,rt81,rt81,rt81,rt81,rt81,rt209,rt209,rt1,rt2,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt377,rt377,rt375,rt376],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt25,rt1,rt0,rt5,rt2,rt0,rt0,rt5,rt0,rt2,rt2,rt1,rt42,rt322,rt403,rt117,rt378,rt379] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt2,rt73,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt32,rt32,rt378,rt379],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt5,rt2,rt2,rt2,rt0,rt0,rt25,rt2,rt0,rt178,rt5,rt5,rt2,rt0,rt0,rt1,rt1,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt17,rt1,rt17,rt1,rt5,rt17,rt0,rt25,rt0,rt5,rt0,rt2,rt1,rt0,rt0,rt2,rt1,rt9,rt0,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71]]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 98045502273592689 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 vx1 98045502273592689 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 98045502273592689 ≤ 101188247063043433 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![406923705223,0,11849165900,0],
![0,45384504481,3684440073,0],
vx0,
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,750235604506,103186933895,72832333],
![16907999857001,0,0,1418745599],
vx34,
![0,584682347285,1432322207,0],
vx82] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901908,249721334]
    | 3 => vx63
    | 4 => vx63
    | 5 => ![1582229779038,95737736321,16617081510,456013509]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1338519965038,95737738081,17742282185,456013509]
    | 13 => vx8
    | 15 => ![1963380459038,95737736321,16617081510,456013509]
    | 16 => ![2553392427038,132405726165,36538348537,347792349]
    | 17 => ![1472091219038,95737736321,16617081510,456013509]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt5,rt0,rt0,rt2,rt5,rt0,rt197,rt2,rt2,rt390,rt2,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt243,rt202,rt203,(152035357,1739794),rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt380,rt380,rt281,rt14,rt14,rt14,rt281,rt14,rt14,rt14,rt281,rt14,rt552,rt462,rt462,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt9,rt9,rt2,rt229,rt1,rt2,rt108,rt0,rt1,rt177,rt2,rt9,rt2,rt2,rt1,(218131256,1174647),rt5,rt5,rt141,rt114,rt115,rt463,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt317,rt282,rt282,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt9,rt2,rt0,rt159,rt2,rt108,rt2,rt0,rt177,rt5,rt5,rt1,rt1,rt1,rt1,rt0,rt2,rt141,rt114,rt115,rt463,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt1,rt282,rt282,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt0,rt47,rt0,rt25,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt464,rt2,rt9,rt118,rt556,rt557,rt160,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt404,rt404,rt283,rt16,rt16,rt16,rt283,rt16,rt16,rt16,rt283,rt16,rt1,rt23,rt23,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt5,rt2,rt1,rt47,rt2,rt25,rt0,rt1,rt199,rt9,rt17,rt9,rt0,rt2,rt2,rt1,rt5,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt1,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt5,rt0,rt47,rt0,rt25,rt2,rt9,rt5,rt2,rt1,rt9,rt2,rt2,rt2,rt1,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt0,rt5,rt2,rt25,rt2,rt0,rt199,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt1,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt17,rt0,rt0,rt0,rt0,rt5,rt198,rt2,rt0,(169774907,1537215),rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt558,rt146,rt147,(154544460,1711141),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt148,rt148,rt148,rt43,rt148,rt148,rt148,rt43,rt148,rt5,rt465,rt465,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt5,rt9,rt0,rt17,rt5,rt25,rt17,rt17,rt1,rt34,rt1,rt17,rt5,rt1,rt17,rt1,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt0,rt1,rt0,rt2,rt47,rt1,rt25,rt5,rt93,rt199,rt2,rt1,rt2,(287059674,863032),rt1,rt2,rt0,rt1,rt118,rt559,rt560,rt160,rt249,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt0,(176204584,1481824),rt284,rt16,rt16,rt16,rt284,rt16,rt16,rt16,rt284,rt16,rt0,rt23,rt23,rt249,rt234],
quote90 0 132404933300 0 250671290 990891 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt2,(137031413,1947212),(56801505,4882161),(90394136,3018980),(175831058,1484918),rt561,rt562] [rt285,rt285,rt285,rt285,rt285,rt285,rt17,rt17,rt563,rt563,rt466,rt250,rt250,rt250,rt466,rt250,rt250,rt250,rt466,rt250,rt2,rt564,rt564,rt561,rt562],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt5,rt0,rt5,rt47,rt2,rt25,rt2,rt0,rt199,rt1,rt5,rt1,rt0,rt0,rt0,rt2,rt2,rt118,rt565,rt566,rt160,rt23,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt381,rt381,rt286,rt16,rt16,rt16,rt286,rt16,rt16,rt16,rt286,rt16,(194349380,1331542),rt23,rt23,rt23,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt2,rt0,rt2,rt25,rt1,rt1,rt5,rt0,rt1,rt5,rt1,rt0,rt0,rt0,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt5,rt17,rt0,rt17,rt5,rt2,rt39,rt0,rt0,rt1,rt2,rt39,rt2,rt1,rt0,rt1,rt0,rt5,rt118,rt146,rt147,rt1,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt5,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36]]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 93204201244512367 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 vx1 93204201244512367 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 93204201244512367 ≤ 96346946033963111 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx83,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,946899874,544672636],
![0,0,7166460168,0],
![1210874620101,88036757346,12353498373,417657594],
![615192019186,0,0,0],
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
![1513761727764,390650887554,24115679711,1383460699],
![17780971077000,272439444732,89367939954,0],
vx56,
![0,377166625382,1572088163,0],
![24830758742341,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1032521267967,87647904617,15551151517,488401361]
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901555,249721277]
    | 3 => ![585363810037,51513496084,11046669505,249721295]
    | 4 => ![585363810037,51513496084,11046669505,249721295]
    | 5 => ![1240277826966,87647904617,15551151494,488401361]
    | 7 => ![1032521267967,87647904617,15551151494,488401361]
    | 9 => vx84
    | 10 => vx84
    | 12 => ![1032521267967,87647904617,15947328715,488401361]
    | 13 => vx84
    | 15 => ![1625121733967,87941629678,15785890480,483893401]
    | 16 => ![2271035278583,121684695154,29681063397,399557401]
    | 17 => ![1211761180967,87647904617,15551151494,488401361]
    | 18 => ![1032521267967,87647904617,15551151494,488401361]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt2,rt0,rt5,(165087215,1590747),rt1,rt567,rt2,rt0,rt0,rt1,rt1,rt1,rt2,rt5,rt5,rt1,rt2,(91804758,2970122),rt217,rt262,(168028744,1557156),rt276,rt225] [rt51,rt51,rt51,rt51,rt51,rt51,rt382,rt382,(208897091,1226793),(208897091,1226793),(132225663,2019581),rt405,rt405,rt405,(132225663,2019581),rt405,rt405,rt405,(132225663,2019581),rt405,rt218,(118222573,2275637),(118222573,2275637),rt276,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt568,rt2,rt9,rt0,rt2,rt406,rt0,rt383,rt1,rt0,rt0,rt2,rt1,rt5,rt0,rt9,rt2,rt0,rt9,(89283094,3057461),rt125,rt161,(166943544,1569548),rt106,rt131] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,(203159173,1259195),rt0,rt467,rt251,rt251,rt251,rt467,rt251,rt251,rt251,rt467,rt251,rt126,rt569,rt569,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt1,rt9,rt0,rt0,rt5,rt2,rt383,rt0,rt1,(173099935,1507538),rt0,rt1,rt0,rt2,rt1,rt0,rt5,rt0,(89283094,3057461),rt125,rt161,(166943544,1569548),rt106,rt131] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,rt2,(203159173,1259195),rt467,rt251,rt251,rt251,rt467,rt251,rt251,rt251,rt467,rt251,rt126,rt569,rt569,rt106,rt131],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt0,rt5,rt252,rt1,rt1,rt2,rt5,rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt9,rt384,(48878179,5694954),(90815138,3004398),rt385,(119743200,2246441),(132492255,2015567)] [rt20,rt20,rt20,rt20,rt20,rt20,rt386,rt386,rt0,rt1,(145576082,1818540),rt253,rt253,rt253,(145576082,1818540),rt253,rt253,rt253,(145576082,1818540),rt253,(128654712,2075339),rt136,rt136,(119743200,2246441),(132492255,2015567)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt5,rt2,rt2,rt252,rt0,rt181,rt9,rt2,rt1,rt1,rt1,rt1,rt0,rt2,rt2,rt1,rt1,rt384,rt407,rt408,rt385,rt136,rt254] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt2,rt0,rt200,rt84,rt84,rt84,rt200,rt84,rt84,rt84,rt5,rt84,rt409,rt136,rt136,rt136,rt254],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt181,rt9,rt2,rt0,rt9,rt0,rt2,rt0,rt1,rt0,rt5,rt2,rt384,rt407,rt408,rt385,rt136,rt254] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt2,rt1,rt200,rt84,rt84,rt84,rt200,rt84,rt84,rt84,rt200,rt84,rt409,rt136,rt136,rt136,rt254],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt181,rt1,rt0,rt5,rt5,rt2,rt1,rt0,rt0,rt5,rt2,rt0,rt384,rt407,rt408,rt385,rt136,rt254] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,(215676638,1188508),rt2,rt200,rt84,rt84,rt84,rt200,rt84,rt84,rt84,rt200,rt84,rt409,rt136,rt136,rt136,rt254],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt17,rt0,rt34,rt1,rt1,rt34,rt1,rt181,rt0,rt5,rt17,rt2,rt34,rt0,rt1,rt2,rt1,rt39,rt5,(95826762,2837193),rt407,rt408,rt1,rt136,rt254] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt0,rt2,rt200,rt84,rt84,rt84,rt200,rt84,rt84,rt84,rt200,rt84,rt409,(119440391,2252255),(119440391,2252255),rt136,rt254],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt2,rt2,rt0,rt5,rt1,rt181,rt2,rt0,rt1,rt1,rt2,rt5,rt0,rt2,rt0,rt5,rt1,rt384,rt407,rt408,rt385,rt136,rt254] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,(215676638,1188508),rt2,rt200,rt84,rt84,rt84,rt200,rt84,rt84,rt84,rt200,rt84,rt409,rt136,rt136,rt136,rt254],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt2,rt2,rt2,rt5,rt0,rt1,rt2,rt1,rt0,rt9,rt1,rt2,rt0,rt0,(323685221,734340),rt0,rt2,rt1,rt0,(95401924,2849508),(52845644,5255278),(92366929,2950651),(169576789,1539478),(120564238,2230677),(133276051,2003764)] [rt468,rt468,rt468,rt468,rt468,rt468,(80568298,3398650),(80568298,3398650),rt2,rt1,(162934858,1615326),rt410,rt410,rt410,rt1,rt410,rt410,rt410,rt5,rt410,(139097675,1916097),(119311755,2254724),(119311755,2254724),(120564238,2230677),(133276051,2003764)],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt1,rt0,rt9,rt0,rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt2,rt2,rt5,rt1,rt9,rt1,rt1,(131968168,2023459),(59504546,4654043),(94971419,2861988),(185313111,1406384),(122811753,2187524),(134591557,1983954)] [rt469,rt469,rt469,rt469,rt469,rt469,(109702873,2464615),(109702873,2464615),(300286888,816555),rt9,(192069434,1350426),rt411,rt411,rt411,(192069434,1350426),rt411,rt411,rt411,(192069434,1350426),rt411,(156624907,1687383),(130383606,2047321),(130383606,2047321),(122811753,2187524),(134591557,1983954)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt0,rt5,rt0,rt252,rt2,rt5,rt2,rt2,rt1,rt2,rt5,rt1,rt1,rt0,rt2,rt2,rt2,rt384,(48584195,5729854),(90700152,3008381),rt385,(119658307,2248071),(132434176,2016441)] [rt20,rt20,rt20,rt20,rt20,rt20,rt387,rt387,rt2,rt2,(144289816,1837909),rt253,rt253,rt253,(144289816,1837909),rt253,rt253,rt253,(144289816,1837909),rt253,(127880900,2090197),rt136,rt136,(119658307,2248071),(132434176,2016441)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt2,rt0,rt2,rt252,rt2,rt181,rt2,rt2,rt5,rt0,rt2,rt5,rt1,rt0,rt0,rt0,rt0,rt384,rt407,rt408,rt385,rt136,rt254] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt2,rt2,rt200,rt84,rt84,rt84,rt200,rt84,rt84,rt84,rt200,rt84,rt409,rt136,rt136,rt136,rt254],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt39,rt39,rt17,rt1,rt17,rt39,rt1,rt1,rt0,rt2,(183765326,1419203),rt0,rt17,rt2,rt5,rt2,rt0,rt0,rt0,rt384,rt407,rt408,rt385,rt136,rt254] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt0,rt5,rt5,rt84,rt84,rt84,rt200,rt84,rt84,rt84,rt200,rt84,rt409,rt136,rt136,rt136,rt254]]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 92396143076372910 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 vx1 92396143076372910 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 92396143076372910 ≤ 95538887865823654 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
vx47,
vx58,
vx0,
vx59,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,20120023977,1397299526],
![17780971077000,272439444732,93031197396,0],
vx0,
![17700784218660,377166625382,1432277963,0],
![24830758742340,242185208051,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901908,249721230]
    | 3 => vx23
    | 4 => vx23
    | 5 => ![1582229779039,95737736321,16617081587,456013973]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1338519965039,95737736321,17742281896,456013973]
    | 13 => vx7
    | 15 => vx60
    | 16 => ![2748211898039,135056312955,33113568900,354891093]
    | 17 => vx61
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt5,rt2,rt1,rt0,rt0,rt0,rt197,rt1,rt0,rt526,rt1,rt1,rt2,rt1,rt0,rt1,rt0,rt5,rt220,rt217,rt262,rt553,rt276,rt225] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt2,rt302,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt368,rt368,rt276,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt554,rt2,rt5,rt229,rt159,rt2,rt108,rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt2,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt9,rt0,rt2,rt159,rt5,rt108,rt0,rt5,rt299,rt1,rt0,rt1,rt1,rt2,rt2,rt0,rt0,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt2,rt2,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt5,rt1,rt47,rt0,rt25,rt2,rt2,rt178,rt5,rt2,rt0,rt0,rt0,rt9,rt2,rt9,rt42,rt318,rt399,rt117,rt370,rt371] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt5,rt0,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt5,rt21,rt319,rt32,rt32,rt370,rt371],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt5,rt0,rt0,rt47,rt2,rt25,rt0,rt0,rt0,rt0,rt1,rt5,rt1,rt0,rt2,rt5,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt5,rt0,rt0,rt0,rt0,rt0,rt2,rt25,rt0,rt93,rt0,rt9,rt2,rt9,rt5,rt0,rt2,rt0,rt1,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt25,rt0,rt0,rt178,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt39,rt17,rt0,rt0,rt39,rt0,rt198,rt0,rt39,rt39,rt1,rt5,rt2,rt1,rt0,rt1,rt5,rt1,rt320,rt59,rt83,rt1,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt5,rt7,rt60,rt372,rt372,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt0,rt1,rt0,rt47,rt0,rt25,rt9,rt2,rt1,rt2,rt2,rt1,rt2,rt0,rt0,rt2,rt5,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt5,rt0,rt1,rt0,rt0,rt5,rt25,rt0,rt93,rt5,rt9,rt0,rt0,rt9,rt0,rt2,rt1,rt2,rt42,rt321,rt400,rt117,rt373,rt374] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt1,rt0,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt5,rt32,rt32,rt373,rt374],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt0,rt2,rt17,rt5,rt5,rt2,rt2,rt401,rt5,rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt1,rt1,rt0,rt333,rt334,rt402,rt555,rt375,rt376] [rt81,rt81,rt81,rt81,rt81,rt81,rt209,rt209,rt1,rt2,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt377,rt377,rt375,rt376],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt25,rt1,rt0,rt5,rt2,rt0,rt0,rt5,rt0,rt2,rt2,rt1,rt42,rt322,rt403,rt117,rt378,rt379] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt2,rt73,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt32,rt32,rt378,rt379],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt5,rt2,rt2,rt2,rt0,rt0,rt25,rt2,rt0,rt178,rt5,rt5,rt2,rt0,rt0,rt1,rt1,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt17,rt1,rt17,rt17,rt5,rt17,rt0,rt25,rt0,rt5,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt9,rt0,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71]]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 95203130870547713 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 vx1 95203130870547713 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 95203130870547713 ≤ 98194499966824913 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨vx1,![25641829913,23328747909,1141339892,379893564],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,14787561928,573817388],
vx0,
![376097152701,0,0,0],
vx0,
![63946638496,0,0,0],
![0,27030842065,0,726949231],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2713581051174,479833020070,113501327511,1142565938],
vx20,
![17026905558652,0,0,0],
vx57,
![24237805783349,204641818975,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![895347175877,77543387789,14326504868,532028408]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901819,249721244]
    | 3 => ![585363812320,51513487353,11046669221,249721278]
    | 4 => ![585363812320,51513487353,11046669221,249721278]
    | 5 => ![888100506877,77543387789,14326504868,532028408]
    | 7 => vx48
    | 9 => vx48
    | 10 => vx48
    | 12 => vx48
    | 13 => ![760936549254,77543387789,14326504868,532028408]
    | 15 => ![1266441862878,78221676128,14968968646,516709878]
    | 16 => ![1545057033877,118627640135,29978680383,463766448]
    | 17 => ![940742580877,77543387789,14326504868,532028408]
    | 18 => vx48
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,(264419241,942585),(215778519,1187933),(202249824,1266108),(115660304,2324832),rt2,(139435896,1911004),rt9,rt2,(142519374,1864570),rt1,rt0,rt2,rt1,rt2,rt5,(170049818,1534076),rt0,(73509962,3741325),rt202,rt203,rt275,rt166,rt167] [rt210,rt210,rt210,rt210,rt210,rt210,(46315107,6016716),(46315107,6016716),(167268232,1565841),(167268232,1565841),(66163722,4170633),rt412,rt412,rt412,(66163722,4170633),rt412,rt412,rt412,(66163722,4170633),rt412,rt1,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,(244206889,1027396),(199284291,1290670),(187507789,1388207),(106819167,2533372),rt9,(132568528,2014418),rt9,rt17,(137630433,1938192),rt0,rt5,rt0,rt2,rt0,rt0,rt1,rt1,(70988298,3878979),rt114,rt115,rt168,rt88,rt89] [rt210,rt210,rt210,rt210,rt210,rt210,rt570,rt570,rt571,rt571,rt470,rt255,rt255,rt255,rt470,rt255,rt255,rt255,rt470,rt255,rt5,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,(244206889,1027396),rt0,(187507789,1388207),(106819167,2533372),rt9,(132568528,2014418),rt93,rt0,rt5,rt1,rt0,rt0,rt1,rt2,rt0,(164187158,1601025),rt0,(70988298,3878979),rt114,rt115,rt168,rt88,rt89] [rt210,rt210,rt210,rt210,rt210,rt210,rt570,rt570,rt571,rt571,rt470,rt255,rt255,rt255,rt470,rt255,rt255,rt255,rt470,rt255,rt1,rt130,rt130,rt88,rt89],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt0,rt0,rt0,rt1,(155262284,1702944),rt5,(170196805,1532397),rt0,rt0,rt471,rt0,rt9,rt0,rt0,rt2,(210971459,1215079),(196310348,1315301),rt9,rt336,(45432516,6135890),(85947394,3179267),rt337,rt211,(127453493,2098403)] [rt75,rt75,rt75,rt75,rt75,rt75,(56532668,4905878),(56532668,4905878),rt0,rt0,(76381283,3596170),rt149,rt149,rt149,(76381283,3596170),rt149,rt149,rt149,(76381283,3596170),rt149,(193406219,1339354),rt212,rt212,rt211,(127453493,2098403)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt0,rt2,rt0,rt0,rt572,rt0,(147126714,1795849),rt0,rt2,rt471,rt0,rt0,rt0,rt2,rt5,(210971459,1215079),rt1,rt1,rt336,rt501,rt502,rt337,rt211,rt324] [rt75,rt75,rt75,rt75,rt75,rt75,rt325,rt325,rt1,rt1,rt238,rt121,rt121,rt121,rt238,rt121,rt121,rt121,rt238,rt121,rt0,rt212,rt212,rt211,rt324],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt2,rt0,rt1,rt5,rt572,rt0,rt1,rt0,rt9,rt471,rt9,rt0,rt2,rt2,rt0,rt1,rt0,rt2,rt336,rt501,rt502,rt337,rt211,rt324] [rt75,rt75,rt75,rt75,rt75,rt75,rt325,rt325,rt0,rt1,rt238,rt121,rt121,rt121,rt238,rt121,rt121,rt121,rt238,rt121,(185950406,1401106),rt212,rt212,rt211,rt324],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt5,rt2,rt0,(234250528,1083620),(220407716,1161792),rt572,rt9,rt5,rt9,rt2,rt471,rt1,rt0,rt0,rt1,rt9,rt2,(176615454,1478421),rt0,rt336,rt501,rt502,rt337,rt211,rt324] [rt75,rt75,rt75,rt75,rt75,rt75,rt325,rt325,rt326,rt326,rt238,rt121,rt121,rt121,rt238,rt121,rt121,rt121,rt238,rt121,rt0,rt212,rt212,rt211,rt324],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt5,rt0,rt1,rt1,rt0,rt17,rt2,rt1,rt0,rt1,rt1,rt0,rt5,rt0,rt17,rt2,rt5,rt0,rt5,rt336,rt501,rt502,rt337,rt211,rt324] [rt75,rt75,rt75,rt75,rt75,rt75,rt325,rt325,rt0,rt326,rt238,rt121,rt121,rt121,rt238,rt121,rt121,rt121,rt238,rt121,rt0,rt212,rt212,rt211,rt324],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt5,rt1,rt9,(242822054,1035216),(220407716,1161792),(133030864,2007456),rt2,(152928510,1729595),rt9,rt1,rt471,rt1,rt0,rt2,rt0,rt9,rt0,(181568437,1437399),rt0,rt336,(44121549,6321462),(85434637,3200180),rt337,rt211,(127194503,2103375)] [rt75,rt75,rt75,rt75,rt75,rt75,(50796821,5474252),(50796821,5474252),rt326,rt326,(70645436,3897695),rt149,rt149,rt149,(70645436,3897695),rt149,rt149,rt149,(70645436,3897695),rt149,rt0,rt212,rt212,rt211,(127194503,2103375)],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt2,rt2,rt0,rt9,rt1,rt1,rt9,rt0,rt0,rt2,(151819002,1742265),rt9,rt1,rt0,rt2,rt2,rt1,rt2,rt1,(78306613,3504842),(49332943,5640967),(87472965,3120156),(162239857,1623263),(114149419,2358595),(128224045,2083608)] [rt472,rt472,rt472,rt472,rt472,rt472,(73598139,3736512),(73598139,3736512),rt0,rt1,(93446753,2913251),rt413,rt413,rt413,(93446753,2913251),rt413,rt413,rt413,(93446753,2913251),rt413,rt0,(114149595,2358591),(114149595,2358591),(114149419,2358595),(128224045,2083608)],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt0,rt2,rt34,rt2,rt0,rt0,rt2,rt0,rt1,rt2,rt2,rt1,rt2,rt0,rt2,rt1,rt5,rt5,rt2,(117805853,2283638),(52205264,5322074),(88596413,3081245),(179238398,1456697),(116099002,2316409),(128791490,2072713)] [(179513002,1454423),(179513002,1454423),rt0,rt0,rt0,(179513002,1454423),(86165351,3170378),(86165351,3170378),rt1,rt2,(106013966,2552570),rt414,rt414,rt414,(106013966,2552570),rt414,rt414,rt414,(106013966,2552570),rt414,(222237807,1151457),(126109525,2124207),(126109525,2124207),(116099002,2316409),(128791490,2072713)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt2,rt2,(242822054,1035216),rt2,rt1,rt9,rt5,rt9,rt1,rt471,rt0,rt1,rt2,rt0,rt9,rt5,rt5,rt1,rt336,(45975218,6060861),(86159661,3170610),rt337,rt211,(127560707,2096344)] [rt75,rt75,rt75,rt75,rt75,rt75,(58907143,4701273),(58907143,4701273),rt326,rt326,(78755758,3483536),rt149,rt149,rt149,(78755758,3483536),rt149,rt149,rt149,(78755758,3483536),rt149,(195716502,1320219),rt212,rt212,rt211,(127560707,2096344)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt2,rt9,(234250528,1083620),rt2,rt572,rt9,(147126714,1795849),rt2,rt1,rt5,rt0,rt0,rt5,rt1,rt9,rt0,(176615454,1478421),rt2,rt336,rt501,rt502,rt337,rt211,rt324] [rt75,rt75,rt75,rt75,rt75,rt75,rt325,rt325,rt326,rt326,rt238,rt121,rt121,rt121,rt238,rt121,rt121,rt121,rt238,rt121,rt0,rt212,rt212,rt211,rt324],
quote90 12055 77542600340 6087537359 120180800 2238039 0 0 [rt17,rt5,rt17,rt5,rt17,rt17,rt1,rt5,rt0,rt2,rt5,rt1,rt17,rt2,rt0,rt1,rt1,rt1,rt0,rt336,(45507224,6125315),(85976615,3178076),rt337,rt211,(127468252,2098119)] [rt75,rt75,rt75,rt75,rt75,rt75,(56859538,4877041),(56859538,4877041),rt326,rt1,(76708153,3580665),rt149,rt149,rt149,(76708153,3580665),rt149,rt149,rt149,(76708153,3580665),rt149,rt0,rt212,rt212,rt211,(127468252,2098119)]]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 80202840927015359 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 vx1 80202840927015359 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 80202840927015359 ≤ 83194210023292559 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨vx1,vx83,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,13833582986,1185776353],
vx0,
![500832302444,0,0,0],
vx85,
![0,0,2335591987,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2574222148606,750369135573,52997750791,62358278],
![16907999857001,0,57849237928,1239972170],
![16982449788805,0,0,0],
vx57,
![24282261553196,215265965476,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335965,51513253241,12004901818,249721349]
    | 3 => ![585363811677,51513487353,11046669337,249721349]
    | 4 => ![585363811677,51513487353,11046669337,249721349]
    | 5 => ![1240277826966,87647904617,15551151903,488401234]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1032521344332,87647904617,15947329085,488401234]
    | 13 => vx9
    | 15 => ![1624869515967,87951001085,15793385390,482625724]
    | 16 => ![2035814700738,124628721605,33816064353,407257954]
    | 17 => ![1211761180968,87647904617,15551151903,488401234]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt9,rt2,rt0,(165087215,1590747),rt1,rt567,rt0,rt2,(156061918,1693813),rt0,rt1,rt5,rt2,rt9,rt1,rt5,rt0,(80495064,3401637),rt202,rt203,rt275,rt166,rt167] [rt51,rt51,rt51,rt51,rt51,rt51,rt382,rt382,rt473,rt473,rt338,rt65,rt65,rt65,rt338,rt65,rt65,rt65,rt338,rt65,rt0,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt568,rt0,rt2,rt5,(207088185,1237008),rt406,rt2,rt383,rt1,rt1,rt573,rt1,rt2,rt0,rt0,rt2,rt2,rt0,rt0,rt474,rt114,rt115,rt168,rt88,rt89] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,rt287,rt287,rt213,rt65,rt65,rt65,rt213,rt65,rt65,rt65,rt213,rt65,rt5,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt5,(286398559,865355),rt1,rt0,rt406,rt1,rt383,rt0,rt2,rt573,rt2,rt0,rt1,rt0,rt93,rt5,(180342839,1447550),rt0,rt474,rt114,rt115,rt168,rt88,rt89] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,rt287,rt287,rt213,rt65,rt65,rt65,rt213,rt65,rt65,rt65,rt213,rt65,rt1,rt130,rt130,rt88,rt89],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt1,rt2,rt252,rt1,rt1,rt0,rt0,rt219,rt2,rt0,rt0,rt2,rt2,rt2,rt0,rt9,rt174,(46148551,6038348),(86227456,3167845),rt179,rt76,rt475] [rt20,rt20,rt20,rt20,rt20,rt20,rt386,rt386,rt0,(171553699,1520345),rt339,rt24,rt24,rt24,rt339,rt24,rt24,rt24,rt339,rt24,rt0,rt91,rt91,rt76,rt475],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt2,rt252,rt5,rt181,rt0,rt0,rt219,rt1,rt5,rt0,rt0,rt0,(229857402,1108429),rt340,rt0,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt1,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt0,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt181,rt0,rt9,rt219,rt93,rt5,rt9,rt1,rt2,rt1,rt5,rt0,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt1,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt5,rt0,rt93,rt1,rt0,rt1,rt2,rt181,rt2,rt2,rt219,rt1,rt0,rt0,rt2,rt2,rt2,rt1,rt2,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt415,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt5,rt1,rt9,rt1,rt2,rt1,rt0,rt181,rt1,rt0,(163859683,1604765),rt2,rt0,rt0,rt0,rt2,rt0,rt1,rt0,(84517069,3237602),rt182,rt183,(161906488,1627070),rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt184,rt184,rt184,rt66,rt184,rt184,rt184,rt66,rt184,rt0,rt476,rt476,rt76,rt100],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt2,rt1,rt5,rt17,rt181,rt5,rt5,rt1,rt17,rt0,rt39,rt17,rt2,rt5,rt0,rt1,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt39,rt17,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt0,rt91,rt91,rt76,rt100],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt2,rt1,rt2,rt0,rt5,rt2,rt0,rt0,rt2,rt0,(84111953,3254125),(50113415,5548315),(87778230,3109583),(161732146,1629061),rt477,rt478] [rt214,rt214,rt214,rt214,rt214,rt214,rt479,rt479,rt0,rt1,rt341,rt185,rt185,rt185,rt341,rt185,rt185,rt185,rt341,rt185,rt5,rt480,rt480,rt477,rt478],
quote90 0 124627940119 0 250671290 990891 0 0 [rt1,rt1,rt9,rt0,rt0,rt9,rt1,rt2,rt5,rt0,rt5,rt0,rt2,rt0,rt9,rt9,rt1,rt0,rt2,(131540057,2029906),(54349964,5108031),(89435267,3052191),(182142881,1432641),rt574,rt575] [rt288,rt288,rt288,rt288,rt288,rt288,rt576,rt576,rt2,(243301267,1032510),rt481,rt17,rt17,rt17,rt481,rt17,rt17,rt17,rt481,rt17,rt2,rt577,rt577,rt574,rt575],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt5,rt0,rt1,rt2,rt252,rt5,rt1,rt0,rt0,rt219,rt2,rt0,rt0,rt1,rt2,rt5,rt2,rt2,rt174,(45854567,6076532),(86112470,3172535),rt179,rt76,rt482] [rt20,rt20,rt20,rt20,rt20,rt20,rt387,rt387,rt5,rt503,rt342,rt24,rt24,rt24,rt342,rt24,rt24,rt24,rt342,rt24,(195202889,1324473),rt91,rt91,rt76,rt482],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt9,rt0,rt0,rt0,rt0,rt181,rt0,rt2,rt219,rt2,rt1,rt1,rt1,rt93,rt2,rt17,rt2,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt0,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt17,rt39,rt39,rt1,rt39,rt39,rt2,rt5,rt0,rt2,rt219,rt2,rt5,rt2,rt0,rt0,rt2,rt340,rt1,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt1,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt415,rt91,rt91,rt76,rt100]]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 85538670611438698 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 vx1 85538670611438698 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 85538670611438698 ≤ 88530039707715898 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx83,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,11667003246,544672636],
vx0,
![500832302444,0,4502171727,0],
![0,0,0,641103717],
vx85,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2574222148606,479715205201,110846988719,1302330447],
vx20,
![16982449788805,0,0,0],
![0,576334738167,0,0],
![24282261553196,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![635935335965,51513253241,12004901818,249721349]
    | 3 => ![585363811677,51513487352,11046669337,249721349]
    | 4 => ![585363811677,51513487352,11046669337,249721349]
    | 5 => ![1240277826966,87647904617,15551151903,488401235]
    | 7 => vx24
    | 9 => vx24
    | 10 => vx24
    | 12 => ![1032521344332,87647904617,15947329085,488401235]
    | 13 => vx24
    | 15 => ![1624869515967,87951001085,15793385390,482625725]
    | 16 => ![2132442502966,128996187945,32117423217,400326590]
    | 17 => ![1211761180968,87647904617,15551151903,488401235]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt5,rt1,rt2,rt0,rt1,(165087215,1590747),rt2,rt567,rt1,rt0,rt5,rt2,rt0,rt1,rt1,rt9,(221653168,1154758),rt1,rt2,(80495064,3401637),rt202,rt203,rt275,rt166,rt167] [rt51,rt51,rt51,rt51,rt51,rt51,rt382,rt382,rt473,rt473,rt338,rt65,rt65,rt65,rt338,rt65,rt65,rt65,rt338,rt65,rt0,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt568,(244740579,1024382),rt9,rt1,(207088185,1237008),rt406,rt2,rt383,rt0,rt5,rt573,rt2,rt1,rt2,rt9,rt2,rt0,rt0,rt2,rt474,rt114,rt115,rt168,rt88,rt89] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,rt287,rt287,rt213,rt65,rt65,rt65,rt213,rt65,rt65,rt65,rt213,rt65,rt0,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt5,(286398559,865355),rt2,rt0,rt406,rt0,rt383,rt1,rt5,rt1,rt1,rt2,rt9,rt0,rt9,rt0,rt0,rt1,rt474,rt114,rt115,rt168,rt88,rt89] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,rt287,rt287,rt213,rt65,rt65,rt65,rt213,rt65,rt65,rt65,rt213,rt65,rt1,rt130,rt130,rt88,rt89],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt0,rt0,rt0,rt0,rt252,rt1,rt1,rt0,rt1,rt1,rt0,rt2,rt1,rt2,rt0,(229857402,1108429),rt2,(314062584,768151),rt174,(46148551,6038348),(86227456,3167845),rt179,rt76,rt475] [rt20,rt20,rt20,rt20,rt20,rt20,rt386,rt386,rt1,rt1,rt339,rt24,rt24,rt24,rt339,rt24,rt24,rt24,rt339,rt24,(196454382,1314108),rt91,rt91,rt76,rt475],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt1,rt0,rt0,rt252,rt2,rt1,rt0,rt0,rt219,rt2,rt1,rt2,rt1,rt0,rt2,rt0,rt5,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt5,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt415,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt1,rt0,rt1,rt0,rt252,rt2,rt181,rt1,rt93,rt1,rt2,rt1,rt9,rt5,rt2,rt0,rt1,rt2,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt1,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt0,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt93,rt2,rt0,rt1,rt0,rt181,rt0,rt1,rt219,rt1,rt0,rt1,rt2,rt2,rt2,rt1,rt0,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt415,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt0,rt2,rt1,rt1,rt1,rt0,rt181,rt2,rt0,(163859683,1604765),rt0,rt1,rt0,rt2,rt2,rt0,rt340,rt0,(84517069,3237602),rt182,rt183,(161906488,1627070),rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt184,rt184,rt184,rt66,rt184,rt184,rt184,rt66,rt184,rt1,rt476,rt476,rt76,rt100],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt5,rt0,rt0,rt2,rt17,rt39,rt5,rt17,rt1,rt219,rt5,rt2,rt1,rt39,rt0,rt39,rt340,rt1,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt39,rt5,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt1,rt91,rt91,rt76,rt100],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt1,rt0,rt2,rt0,rt1,rt1,rt2,rt0,rt1,rt9,(163074254,1613734),rt9,rt0,rt0,rt9,rt1,rt0,rt5,rt0,(84111953,3254125),(50113415,5548315),(87778230,3109583),(161732146,1629061),rt477,rt478] [rt214,rt214,rt214,rt214,rt214,rt214,rt479,rt479,(191392507,1356032),(191392507,1356032),rt341,rt185,rt185,rt185,rt341,rt185,rt185,rt185,rt341,rt185,rt1,rt480,rt480,rt477,rt478],
quote90 0 128995400104 0 250671290 990891 0 0 [rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt9,rt1,rt0,rt1,rt1,rt2,rt1,rt1,rt9,rt1,rt0,rt0,(127069949,2105767),(55346125,5010554),(89824895,3038696),(180219165,1448574),(116873637,2301536),(129411986,2061952)] [rt483,rt483,rt483,rt483,rt483,rt483,(103451500,2616165),(103451500,2616165),rt9,(252015879,986167),(126042041,2125503),rt416,rt416,rt416,(126042041,2125503),rt416,rt416,rt416,(126042041,2125503),rt416,rt0,(126799578,2110958),(126799578,2110958),(116873637,2301536),(129411986,2061952)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt2,rt2,rt0,rt0,rt252,rt0,(186425666,1397169),rt2,rt5,rt1,rt2,rt5,rt2,rt0,rt0,rt0,rt1,rt0,rt174,(45854567,6076532),(86112470,3172535),rt179,rt76,rt482] [rt20,rt20,rt20,rt20,rt20,rt20,rt387,rt387,rt503,rt503,rt342,rt24,rt24,rt24,rt342,rt24,rt24,rt24,rt342,rt24,rt5,rt91,rt91,rt76,rt482],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt9,rt5,rt1,rt1,rt2,rt181,rt0,rt2,rt1,rt0,rt0,rt0,rt0,rt93,rt0,rt1,rt1,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt1,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt5,rt1,rt34,rt5,rt0,rt17,rt0,rt1,rt0,rt2,rt219,rt1,rt17,rt0,rt0,rt0,rt1,rt340,rt5,rt174,rt182,rt183,rt1,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt1,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt0,rt91,rt91,rt76,rt100]]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 83831262404669809 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 vx1 83831262404669809 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 83831262404669809 ≤ 86726309652422625 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨vx1,![308363763000,33952894410,2414065640,317616893],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,946899874,544672636],
![0,0,11968193627,0],
![500832302444,0,0,0],
![0,0,3254081473,0],
![0,0,0,641103717],
vx85,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2574222148606,750369135573,110846988718,62358278],
![16907999857001,0,0,1239966895],
![0,0,0,5275],
![16982449788805,361068772691,0,0],
![24282261553196,215265965476,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335966,51513253241,12004901818,249721349]
    | 3 => ![585363811678,51513487353,11046669336,249721349]
    | 4 => ![585363811678,51513487353,11046669336,249721349]
    | 5 => ![1240277826966,87647904617,15551151903,488401234]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1032521344332,87647904617,15947329085,488401234]
    | 13 => vx9
    | 15 => ![1624869515967,87951001085,15793385390,482625724]
    | 16 => ![2035814700738,124628721605,33816064352,407257954]
    | 17 => ![1211761180968,87647904617,15551151903,488401234]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt9,rt2,rt1,rt1,rt1,rt567,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt0,(80495064,3401637),rt202,rt203,rt275,rt166,rt167] [rt51,rt51,rt51,rt51,rt51,rt51,rt382,rt382,rt473,rt473,rt338,rt65,rt65,rt65,rt338,rt65,rt65,rt65,rt338,rt65,rt0,rt224,rt224,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt568,(244740579,1024382),(286398559,865355),rt0,(207088185,1237008),rt406,rt1,rt383,rt9,rt1,rt5,rt0,rt0,rt1,rt2,rt2,rt2,rt5,rt0,rt474,rt114,rt115,rt168,rt88,rt89] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,rt287,rt287,rt213,rt65,rt65,rt65,rt213,rt65,rt65,rt65,rt213,rt65,rt0,rt130,rt130,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt1,rt2,rt0,rt5,rt406,rt2,rt383,rt2,rt0,rt573,rt1,rt5,rt1,rt0,rt9,rt0,(180342839,1447550),rt2,rt474,rt114,rt115,rt168,rt88,rt89] [rt51,rt51,rt51,rt51,rt51,rt51,rt236,rt236,rt287,rt287,rt213,rt65,rt65,rt65,rt213,rt65,rt65,rt65,rt213,rt65,rt317,rt130,rt130,rt88,rt89],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt1,rt1,rt0,rt252,rt0,rt0,rt2,rt2,rt219,rt1,rt0,rt0,rt0,rt2,rt2,rt1,rt9,rt174,(46148551,6038348),(86227456,3167845),rt179,rt76,rt475] [rt20,rt20,rt20,rt20,rt20,rt20,rt386,rt386,rt0,(171553699,1520345),rt339,rt24,rt24,rt24,rt339,rt24,rt24,rt24,rt339,rt24,rt0,rt91,rt91,rt76,rt475],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt17,rt1,rt0,rt2,rt2,rt252,rt2,rt181,rt1,rt2,rt5,rt1,rt1,rt2,rt1,rt0,rt2,rt340,rt2,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt1,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt0,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt2,rt2,rt1,rt1,rt0,rt181,rt0,rt93,rt219,rt9,rt0,rt9,rt0,rt2,rt2,rt1,rt0,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt415,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt5,rt5,rt2,rt0,rt0,rt1,rt0,rt181,rt2,rt0,rt219,rt1,rt1,rt5,rt2,rt2,rt1,rt0,rt2,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt1,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt0,rt9,rt2,rt0,rt1,rt1,rt181,rt1,rt0,rt1,rt2,rt0,rt1,rt2,rt2,rt0,rt1,rt1,(84517069,3237602),rt182,rt183,(161906488,1627070),rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt184,rt184,rt184,rt66,rt184,rt184,rt184,rt66,rt184,rt1,rt476,rt476,rt76,rt100],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt1,rt1,rt34,rt1,rt1,rt17,rt17,rt1,rt151,rt5,rt5,rt39,rt2,rt39,rt340,rt2,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt39,rt17,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt0,rt91,rt91,rt76,rt100],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt0,rt5,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt2,(163074254,1613734),rt9,rt0,rt1,rt2,rt0,rt0,rt0,rt0,(84111953,3254125),(50113415,5548315),(87778230,3109583),(161732146,1629061),rt477,rt478] [rt214,rt214,rt214,rt214,rt214,rt214,rt479,rt479,rt1,rt1,rt341,rt185,rt185,rt185,rt341,rt185,rt185,rt185,rt341,rt185,rt0,rt480,rt480,rt477,rt478],
quote90 0 124627940119 0 202924386 1260521 0 0 [rt1,rt2,rt2,rt5,rt1,rt0,rt1,rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt0,(131540057,2029906),(54349964,5108031),(89435267,3052191),rt0,rt574,rt575] [rt288,rt288,rt288,rt288,rt288,rt288,rt576,rt576,rt0,(243301267,1032510),rt481,rt17,rt17,rt17,rt481,rt17,rt17,rt17,rt481,rt17,rt0,rt577,rt577,rt574,rt575],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt5,rt2,rt0,rt5,rt252,rt1,rt5,rt0,rt0,rt219,rt2,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt174,(45854567,6076532),(86112470,3172535),rt179,rt76,rt482] [rt20,rt20,rt20,rt20,rt20,rt20,rt387,rt387,rt503,rt503,rt342,rt24,rt24,rt24,rt342,rt24,rt24,rt24,rt342,rt24,(195202889,1324473),rt91,rt91,rt76,rt482],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt5,rt2,rt9,rt1,(239248441,1055397),rt0,rt0,rt181,rt0,rt1,rt219,rt2,rt0,rt0,rt5,rt9,rt2,rt340,rt0,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt415,rt91,rt91,rt76,rt100],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt34,rt17,rt17,rt34,rt5,rt34,rt5,rt5,rt1,rt1,rt219,rt5,rt1,rt0,rt0,rt2,rt2,rt340,rt0,rt174,rt182,rt183,rt179,rt76,rt100] [rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt137,rt137,rt66,rt24,rt24,rt24,rt66,rt24,rt24,rt24,rt66,rt24,rt415,rt91,rt91,rt76,rt100]]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 81877898547197203 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 vx1 81877898547197203 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 81877898547197203 ≤ 84708044921176619 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1747462384572,0,19831289414,0],
vx0,
vx86,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,83200277603,188959174],
![17780971077000,272439444732,0,1954512058],
vx78,
![0,390113521440,24862957082,0],
![24732343923641,229238311992,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901698,249721230]
    | 3 => ![585363818747,51513481147,11046669264,249721542]
    | 4 => ![585363818747,51513481147,11046669264,249721542]
    | 5 => ![1582229779039,95737736321,16617081619,456013812]
    | 7 => vx26
    | 9 => vx26
    | 10 => vx26
    | 12 => ![1338519965039,95737736321,17742281896,456013298]
    | 13 => vx26
    | 15 => ![1963380459040,95737736321,16617081619,456013812]
    | 16 => ![2748211898039,135056312955,33113569360,216925076]
    | 17 => ![1472091219040,95737736321,16617081619,456013812]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt1,rt0,rt0,rt0,rt0,rt197,rt1,rt2,rt5,rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt2,rt220,rt217,rt262,(134267551,1988833),rt188,rt189] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt302,rt302,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt484,rt484,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt9,rt9,rt5,rt229,rt1,rt0,rt108,rt1,rt2,rt299,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt128,rt125,rt161,rt485,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt2,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt289,rt289,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt2,rt0,rt2,rt159,rt1,rt108,rt0,rt0,rt299,rt2,rt5,rt0,rt0,rt1,rt2,rt1,rt1,rt128,rt125,rt161,rt485,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt289,rt289,rt103,rt104],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt0,rt47,rt5,rt25,rt0,rt1,rt5,rt2,rt2,rt0,rt0,rt1,rt2,rt1,rt2,rt42,rt318,rt399,rt154,rt290,rt291] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt1,rt2,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt172,rt21,rt319,rt77,rt77,rt290,rt291],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt1,rt2,rt0,rt2,rt47,rt1,rt25,rt2,rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt2,rt0,rt2,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt0,rt2,rt1,rt0,rt2,rt25,rt1,rt9,rt0,rt9,rt1,rt93,rt0,rt0,rt0,rt2,rt2,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt1,rt2,rt2,rt1,rt0,rt25,rt0,rt2,rt0,rt0,rt5,rt0,rt2,rt0,rt2,rt1,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt17,rt34,rt17,rt2,rt0,rt34,rt0,rt198,rt0,rt39,rt17,rt0,rt39,rt0,rt39,rt2,rt17,rt34,rt1,rt320,rt59,rt83,(136776653,1951049),rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt5,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt486,rt486,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt9,rt0,rt2,rt25,rt2,rt1,rt1,rt0,rt2,rt0,rt5,rt0,rt1,rt2,rt1,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt1,rt2,rt1,rt1,rt5,rt25,rt0,rt2,rt5,rt9,rt0,rt0,rt2,rt0,rt1,rt1,rt1,rt42,rt321,rt400,rt154,rt292,rt293] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt0,rt1,rt1,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt487,rt77,rt77,rt292,rt293],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt401,rt0,rt5,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt333,rt334,rt402,(154184679,1715250),rt488,rt489] [rt81,rt81,rt81,rt81,rt81,rt81,rt209,rt209,rt5,rt5,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt490,rt490,rt488,rt489],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt1,rt0,rt0,rt47,rt1,rt25,rt0,rt0,rt178,rt0,rt9,rt2,rt0,rt0,rt0,rt1,rt2,rt42,rt322,rt403,rt154,rt327,rt294] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt0,rt73,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt77,rt77,rt327,rt294],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt2,rt0,rt0,rt1,rt47,rt0,rt25,rt0,rt2,rt1,rt0,rt5,rt0,rt0,rt2,rt1,rt1,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt39,rt17,rt1,rt17,rt1,rt1,rt0,rt25,rt2,rt2,rt0,rt2,rt5,rt1,rt2,rt2,rt1,rt1,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44]]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 94357861383126409 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 vx1 94357861383126409 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 94357861383126409 ≤ 97349230479403609 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1747462384572,97634971793,19831289414,0],
vx0,
vx0,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,627163772332,24608773309,2772288479],
![19090484699017,0,41898530122,0],
![12573960804294,0,0,0],
![0,448189766995,33814269229,0],
![24615451164691,207313945152,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901709,249721230]
    | 3 => ![585363842950,51513399082,11046669531,249722045]
    | 4 => ![585363842950,51513399082,11046669531,249722045]
    | 5 => ![1582229789023,95737736321,16617081793,456013298]
    | 7 => vx27
    | 9 => vx27
    | 10 => vx27
    | 12 => ![1338519965038,95737736321,17742282163,456013298]
    | 13 => vx27
    | 15 => ![1963380493023,95737736321,16617081793,456013298]
    | 16 => ![2748211898038,135056312955,33113568900,216925076]
    | 17 => ![1472091253023,95737736321,16617081793,456013298]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt5,rt0,rt0,rt197,rt2,rt1,rt0,rt1,rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt220,rt217,rt497,rt498,rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt302,rt302,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt305,rt305,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt2,rt1,rt229,rt159,rt2,rt108,rt2,rt5,rt299,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt2,rt128,rt125,rt34,rt306,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt2,rt2,rt2,rt159,rt0,rt108,rt0,rt1,rt5,rt1,rt0,rt1,rt5,rt2,rt2,rt0,rt0,rt128,rt125,rt34,rt306,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt1,rt47,rt2,rt25,rt0,rt2,rt178,rt5,rt0,rt2,rt0,rt1,rt9,rt0,rt9,rt42,rt318,(96346137,2822137),rt155,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt2,rt1,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt172,rt21,rt319,rt78,rt78,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt0,rt1,rt5,rt47,rt0,rt25,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt9,rt0,rt1,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt25,rt2,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt5,rt0,rt2,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt5,rt0,rt0,rt1,rt504,rt25,rt9,rt5,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt1,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt39,rt17,rt1,rt0,rt2,rt5,rt1,rt198,rt9,rt17,rt1,rt0,rt5,rt1,rt17,rt0,rt1,rt17,rt151,rt320,rt59,rt186,(117871813,2282371),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt491,rt491,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt2,rt2,rt0,rt0,rt1,rt25,rt1,rt1,rt5,rt0,rt0,rt1,rt5,rt0,rt0,rt0,rt1,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt2,rt0,rt0,rt2,rt1,rt0,rt25,rt2,rt9,rt0,rt0,rt0,rt2,(325431848,728203),rt1,rt0,rt2,rt2,rt42,rt321,(97883035,2777585),rt155,rt249,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt1,rt2,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt487,rt78,rt78,rt249,rt234],
quote90 0 135055527141 0 250671290 990891 0 0 [rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt401,rt5,rt5,rt2,rt0,rt0,rt1,rt1,rt2,rt5,rt0,rt0,rt333,rt334,(101047677,2685848),(135279839,1973589),rt578,rt579] [rt81,rt81,rt81,rt81,rt81,rt81,rt209,rt209,rt2,rt9,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt580,rt580,rt578,rt579],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt2,rt0,rt0,rt2,rt47,rt5,rt25,rt2,rt2,rt0,rt0,rt2,rt1,rt9,rt0,rt0,rt0,rt0,rt42,rt322,(95902030,2835011),rt155,rt256,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt1,rt2,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt78,rt78,rt256,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt25,rt2,rt2,rt0,rt0,rt2,rt2,rt0,rt2,rt0,rt1,rt2,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt1,rt34,rt17,rt17,rt17,rt0,rt34,rt1,rt9,rt178,rt9,rt17,rt2,rt1,rt2,rt2,rt2,rt2,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36]]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 93275919005617027 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 vx1 93275919005617027 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 93275919005617027 ≤ 96267288101894227 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
vx47,
![26615168135,0,0,0],
![123419041605,97634971793,0,0],
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,663315651046,24608773309,188959174],
![17780971077000,0,58591504295,1954512058],
vx78,
![0,390113521440,24862957082,0],
![24732343923640,229238311992,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901697,249721230]
    | 3 => ![585363818747,51513481148,11046669264,249721542]
    | 4 => ![585363818747,51513481148,11046669264,249721542]
    | 5 => ![1582229779038,95737736321,16617081618,456013812]
    | 7 => vx28
    | 9 => vx28
    | 10 => vx28
    | 12 => ![1338519965038,95737736321,17742281896,456013298]
    | 13 => vx28
    | 15 => ![1963380459038,95737736321,16617081618,456013812]
    | 16 => ![2748211898038,135056312955,33113569359,216925076]
    | 17 => ![1472091219038,95737736321,16617081618,456013812]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt0,rt0,(178468262,1463076),rt0,rt197,rt1,rt2,rt0,rt9,rt1,rt0,rt5,rt5,rt5,rt1,rt0,rt220,rt217,rt262,(134267551,1988833),rt188,rt189] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt2,rt302,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt484,rt484,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt9,rt9,rt0,rt229,rt159,rt0,rt108,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt5,rt1,rt0,rt128,rt125,rt161,rt485,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt2,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt289,rt289,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt2,rt1,rt0,rt159,rt1,rt108,rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt128,rt125,rt161,rt485,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt2,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt289,rt289,rt103,rt104],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt2,rt0,rt1,rt0,rt47,rt0,rt25,rt2,rt0,rt1,rt0,rt0,rt2,rt1,rt2,rt2,rt2,rt9,rt42,rt318,rt399,rt154,rt290,rt291] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt0,rt2,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt5,rt21,rt5,rt77,rt77,rt290,rt291],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt1,rt47,rt17,rt25,rt2,rt1,rt0,rt0,rt5,rt5,rt0,rt0,rt9,rt0,rt1,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt0,rt47,rt0,rt25,rt0,rt2,rt5,rt9,rt1,rt2,rt0,rt1,rt5,rt0,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt2,rt1,rt1,rt2,rt1,rt1,rt25,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt1,rt2,rt0,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt17,rt5,rt17,rt0,rt2,rt17,rt0,rt198,rt2,rt17,rt0,rt0,rt34,rt1,rt39,rt0,rt1,rt5,rt39,rt320,rt59,rt83,(136776653,1951049),rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt2,rt5,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt5,rt7,rt60,rt486,rt486,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt25,rt2,rt1,rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt5,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt2,rt1,rt1,rt2,rt47,rt2,rt25,rt0,rt93,rt178,rt9,rt2,rt1,rt9,rt0,rt2,rt0,rt1,rt42,rt321,rt400,rt154,rt292,rt293] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt2,rt2,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt487,rt77,rt77,rt292,rt293],
quote90 0 135055527141 0 250671290 990891 0 0 [rt0,rt1,rt17,rt0,rt1,rt2,rt2,rt401,rt2,rt2,rt2,rt1,rt0,rt1,rt0,rt0,rt0,rt2,rt5,rt333,rt334,rt402,(154184679,1715250),rt488,rt489] [rt81,rt81,rt81,rt81,rt81,rt81,rt209,rt209,rt2,rt2,rt157,rt64,rt64,rt64,rt0,rt64,rt64,rt64,rt157,rt64,rt335,rt490,rt490,rt488,rt489],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt2,rt5,rt2,rt1,rt47,rt0,rt25,rt2,rt0,rt178,rt5,rt5,rt2,rt2,rt0,rt2,rt0,rt2,rt42,rt322,rt403,rt154,rt327,rt294] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt2,rt2,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt77,rt77,rt327,rt294],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt9,rt0,rt2,rt1,rt47,rt0,rt25,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt39,rt17,rt17,rt39,rt17,rt1,rt25,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44]]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 92549232465269703 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 vx1 92549232465269703 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 92549232465269703 ≤ 95444279713022519 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
vx47,
vx86,
vx58,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,627163772332,20120023977,2772288479],
![19090484699017,0,46387279454,0],
vx0,
![12573960804294,655503712146,33814269229,0],
vx18] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901709,249721230]
    | 3 => ![585363842949,51513339613,11046669531,249722045]
    | 4 => ![585363842949,51513339613,11046669531,249722045]
    | 5 => ![1582229789022,95737736321,16617081793,456013298]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1338519965037,95737736321,17742282163,456013298]
    | 13 => vx10
    | 15 => ![1963380493022,95737736321,16617081793,456013298]
    | 16 => ![2748211898037,135056312955,33113568900,216925076]
    | 17 => ![1472091253022,95737736321,16617081793,456013298]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt9,rt2,rt0,rt0,rt197,rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt220,rt217,rt497,rt498,rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,(209746144,1221998),rt2,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt305,rt305,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt9,rt1,rt2,rt5,rt2,rt108,rt2,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt128,rt125,rt34,rt306,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt2,rt0,rt1,rt159,rt0,rt108,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt1,rt128,rt125,rt34,rt306,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt1,rt47,rt5,rt25,rt5,rt2,rt178,rt5,rt1,rt2,rt0,rt0,rt9,rt1,rt9,rt42,rt318,(96346137,2822137),rt155,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt1,rt17,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt172,rt21,rt319,rt78,rt78,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt2,rt1,rt2,rt0,rt47,rt5,rt25,rt5,rt1,rt1,rt0,rt1,rt2,rt0,rt1,rt9,rt2,rt5,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt2,rt1,rt2,rt47,rt1,rt25,rt2,rt1,rt1,rt17,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt0,rt0,rt504,rt25,rt93,rt0,rt0,rt1,rt2,rt9,(325431848,728203),rt0,rt1,rt1,rt1,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt39,rt39,rt34,rt0,rt2,rt17,rt0,rt198,rt0,rt39,rt17,rt1,rt1,rt1,rt5,rt1,rt39,rt1,rt17,rt320,rt59,rt186,(117871813,2282371),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt491,rt491,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt5,rt0,rt1,rt47,rt1,rt25,rt2,rt2,rt178,rt1,rt0,rt9,rt2,rt2,rt2,rt1,rt0,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt2,rt2,rt0,rt1,rt47,rt0,rt25,rt0,rt9,rt0,rt9,rt5,rt0,rt9,rt0,rt0,rt1,rt0,rt42,rt321,(97883035,2777585),rt155,rt249,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt1,rt1,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt319,rt78,rt78,rt249,rt234],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt401,rt2,rt1,rt5,rt0,rt0,rt2,rt0,rt9,rt2,rt0,rt0,rt333,rt334,(101047677,2685848),(135279839,1973589),rt578,rt579] [rt81,rt81,rt81,rt81,rt81,rt81,rt209,rt209,rt9,rt9,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt580,rt580,rt578,rt579],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt5,rt2,rt47,rt0,rt25,rt2,rt0,rt1,rt0,rt2,rt1,rt0,rt5,rt0,rt0,rt2,rt42,rt322,(95902030,2835011),rt155,rt256,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt5,rt2,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt5,rt21,rt323,rt78,rt78,rt256,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt2,rt2,rt2,rt1,rt0,rt25,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt0,rt0,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt34,rt5,rt1,rt1,rt5,rt1,rt504,rt25,rt1,rt1,rt1,rt1,rt5,rt2,rt1,rt1,rt1,rt1,rt0,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36]]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 91467286295387077 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 vx1 91467286295387077 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 91467286295387077 ≤ 94362333543139893 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨vx1,vx87,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1747462384573,0,19831289414,0],
vx86,
vx0,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,20120023977,2772288479],
![19090484699017,236287566018,46387279454,0],
![12573960804294,0,0,0],
![0,655503712146,33814269229,0],
vx18] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901709,249721230]
    | 3 => ![585363842950,51513339612,11046669531,249722045]
    | 4 => ![585363842950,51513339612,11046669531,249722045]
    | 5 => ![1582229789022,95737736321,16617081793,456013298]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1338519965037,95737736321,17742282163,456013298]
    | 13 => vx10
    | 15 => ![1963380493022,95737736321,16617081793,456013298]
    | 16 => ![2714733197022,136753480325,33702097315,212050680]
    | 17 => ![1472091253022,95737736321,16617081793,456013298]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt5,rt2,rt1,rt0,rt0,rt1,rt1,rt197,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt220,rt217,rt497,rt498,rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt302,rt2,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt305,rt305,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt9,rt1,rt229,rt5,rt0,rt108,rt0,rt1,rt299,rt0,rt0,rt2,rt2,rt5,rt0,rt0,rt1,rt128,rt125,rt34,rt306,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt2,rt0,rt1,rt159,rt0,rt108,rt0,rt2,rt1,rt1,rt2,rt0,rt1,rt2,rt5,rt2,rt1,rt128,rt125,rt34,rt306,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt0,rt2,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt192,rt192,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt1,rt2,rt1,rt2,rt47,rt2,rt25,rt1,rt2,rt178,rt0,rt1,rt0,rt2,rt0,(264118594,943641),rt0,rt2,rt42,rt318,(96346137,2822137),rt155,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt2,rt5,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt1,rt21,rt319,rt78,rt78,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt1,rt0,rt0,rt47,rt1,rt25,rt2,rt0,rt1,rt2,rt0,rt2,rt1,rt2,rt9,rt0,rt0,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt1,rt0,rt5,rt0,rt1,rt1,rt25,rt2,rt2,rt178,rt0,rt2,rt0,rt2,rt1,rt1,rt1,rt1,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt5,rt1,rt1,rt5,rt1,rt504,rt25,rt9,rt2,rt0,rt1,rt0,rt0,rt9,rt2,rt0,rt0,rt1,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt17,rt5,rt151,rt0,rt0,rt0,rt5,rt198,rt0,rt17,rt5,rt0,rt1,rt1,rt1,rt2,rt5,rt5,rt5,rt320,rt59,rt186,(117871813,2282371),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt491,rt491,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt2,rt2,rt2,rt5,rt0,rt0,rt25,rt0,rt5,rt0,rt0,rt1,rt1,rt0,rt5,rt2,rt2,rt0,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt2,rt0,rt1,rt0,rt0,rt25,rt2,rt93,rt0,rt93,rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt42,rt321,(97883035,2777585),rt155,rt249,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt0,rt5,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt5,rt78,rt78,rt249,rt234],
quote90 0 136752694017 0 309193484 785260 0 0 [rt0,rt0,rt0,rt1,rt2,rt5,rt2,rt2,rt2,rt0,rt0,rt2,rt0,rt2,rt5,rt5,rt2,rt2,rt0,(140877287,1889298),(61194441,4520441),(100912683,2689761),(135946349,1963552),(111935655,2411378),(126712336,2112633)] [rt295,rt295,rt295,rt295,rt295,rt295,rt581,rt581,rt9,rt9,(201271786,1274209),rt417,rt417,rt417,(201271786,1274209),rt417,rt417,rt417,(201271786,1274209),rt417,rt5,(95649895,2842320),(95649895,2842320),(111935655,2411378),(126712336,2112633)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt2,rt0,rt2,rt9,rt47,rt2,rt25,rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt42,rt322,(95902030,2835011),rt155,rt256,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt0,rt0,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt78,rt78,rt256,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt25,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt2,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt17,rt5,rt151,rt34,rt17,rt5,rt25,rt0,rt0,rt1,rt5,rt17,rt2,rt0,rt2,rt2,rt2,rt1,rt42,rt59,rt186,rt155,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt78,rt78,rt23,rt36]]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 89398120977140049 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 vx1 89398120977140049 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 89398120977140049 ≤ 92228267351119465 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
vx47,
vx0,
vx58,
vx59,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,24608773309,2143471232],
![17780971077000,272439444732,58591504295,0],
vx0,
![15955587327360,619351833432,24862957082,0],
![24732343923640,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901697,249721230]
    | 3 => ![585363818747,51513383227,11046669264,249721542]
    | 4 => ![585363818747,51513383227,11046669264,249721542]
    | 5 => ![1582229779039,95737736321,16617081618,456013812]
    | 7 => vx29
    | 9 => vx29
    | 10 => vx29
    | 12 => ![1338519965039,95737736321,17742281896,456013298]
    | 13 => vx29
    | 15 => ![1963380459039,95737736321,16617081618,456013812]
    | 16 => ![2748211898039,135056312955,33113569359,216925076]
    | 17 => ![1472091219039,95737736321,16617081618,456013812]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt2,rt0,(178468262,1463076),rt0,rt197,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt220,rt217,rt262,(134267551,1988833),rt188,rt189] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt2,rt2,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt484,rt484,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt2,rt0,rt229,rt159,rt0,rt108,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt2,rt128,rt125,rt161,rt485,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt289,rt289,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt2,rt9,rt5,rt2,rt159,rt0,rt108,rt0,rt2,rt0,rt2,rt2,rt1,rt2,rt0,rt0,rt2,rt1,rt128,rt125,rt161,rt485,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt289,rt289,rt103,rt104],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt2,rt0,rt0,rt0,rt47,rt1,rt25,rt2,rt0,rt1,rt2,rt5,rt2,rt1,rt2,rt2,rt0,rt9,rt42,rt318,rt399,rt154,rt290,rt291] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt5,rt2,rt172,rt21,rt21,rt21,rt5,rt21,rt21,rt21,rt172,rt21,rt319,rt77,rt77,rt290,rt291],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt2,rt47,rt5,rt25,rt2,rt0,rt1,rt2,rt0,rt0,rt2,rt1,rt2,rt0,rt2,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt25,rt2,rt9,rt178,rt9,rt0,rt2,rt2,rt0,rt0,rt9,rt1,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt1,rt1,rt2,rt47,rt2,rt25,rt2,rt0,rt178,rt1,rt1,rt1,rt1,rt5,rt1,rt0,rt1,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt151,rt17,rt17,rt5,rt0,rt1,rt0,rt198,rt0,rt151,rt5,rt2,rt5,rt0,rt39,rt1,rt39,rt5,rt1,rt320,rt59,rt83,rt5,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt486,rt486,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt9,rt5,rt0,rt0,rt0,rt0,rt25,rt2,rt1,rt178,rt2,rt2,rt0,rt0,rt1,rt2,rt0,rt2,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt5,rt0,rt0,rt0,rt0,rt5,rt0,rt25,rt1,rt2,rt0,rt2,rt2,rt2,rt9,rt1,rt0,rt0,rt0,rt42,rt321,rt400,rt154,rt292,rt293] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt5,rt0,rt153,rt21,rt21,rt21,rt1,rt21,rt21,rt21,rt153,rt21,rt487,rt77,rt77,rt292,rt293],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt2,rt0,rt5,rt1,rt1,rt1,rt2,rt2,rt5,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt1,rt333,rt334,rt402,(154184679,1715250),rt488,rt489] [rt81,rt81,rt81,rt81,rt81,rt81,rt209,rt209,rt0,rt0,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt490,rt490,rt488,rt489],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt5,rt9,rt0,rt0,rt2,rt25,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt42,rt322,rt403,rt154,rt327,rt294] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt73,rt73,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt77,rt77,rt327,rt294],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt0,rt1,rt0,rt5,rt47,rt1,rt25,rt1,rt1,rt178,rt9,rt0,rt0,rt5,rt0,rt0,rt1,rt2,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt5,rt34,rt1,rt17,rt17,rt2,rt25,rt0,rt1,rt0,rt0,rt39,rt0,rt2,rt2,rt0,rt2,rt0,rt42,rt59,rt83,rt154,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt77,rt77,rt30,rt44]]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 90480060188501087 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 vx1 90480060188501087 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 90480060188501087 ≤ 93310206562480503 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1624043342968,97634971793,19831289414,0],
vx0,
![123419041605,0,0,0],
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,663315651046,24608773309,188959174],
![17780971077000,0,88542448064,1208340352],
vx56,
![0,619351833432,1432277963,0],
![24830758742341,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901908,249721230]
    | 3 => ![585363818747,51513383228,11046669264,249721289]
    | 4 => ![585363818747,51513383228,11046669264,249721289]
    | 5 => ![1582229779038,95737736321,16617081510,456013973]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![1338519965038,95737736321,17742281896,456013973]
    | 13 => vx11
    | 15 => vx60
    | 16 => ![2748211898038,135056312955,33113568900,354891093]
    | 17 => vx61
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt0,rt0,(178468262,1463076),rt1,rt197,rt2,rt5,rt0,rt0,rt5,rt0,rt0,rt2,rt0,rt2,rt2,rt220,rt217,rt262,rt553,rt276,rt225] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt302,rt302,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt368,rt368,rt276,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt554,rt9,rt0,rt229,rt5,rt0,rt108,rt2,rt2,rt1,rt1,rt1,rt5,rt0,rt5,rt0,rt0,rt1,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt2,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt9,rt0,rt1,rt159,rt2,rt108,rt0,rt0,rt299,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt2,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt0,rt1,rt2,rt47,rt1,rt25,rt2,rt1,rt178,rt0,rt0,rt1,rt0,rt2,rt2,rt0,rt9,rt42,rt318,rt399,rt117,rt370,rt371] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt1,rt1,rt172,rt21,rt21,rt21,rt1,rt21,rt21,rt21,rt172,rt21,rt319,rt32,rt32,rt370,rt371],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt1,rt0,rt2,rt47,rt0,rt25,rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt2,rt9,rt1,rt0,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt0,rt0,rt25,rt5,rt2,rt1,rt2,rt2,rt9,rt5,rt1,rt2,rt0,rt0,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt2,rt0,rt1,rt2,rt1,rt2,rt25,rt0,rt5,rt178,rt5,rt1,rt1,rt0,rt1,rt2,rt0,rt1,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt5,rt5,rt5,rt2,rt2,rt5,rt2,rt198,rt0,rt17,rt5,rt2,rt17,rt0,rt5,rt5,rt34,rt17,rt5,rt320,rt59,rt83,rt0,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt1,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt372,rt372,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt25,rt0,rt2,rt0,rt5,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt1,rt2,rt2,rt1,rt47,rt1,rt25,rt1,rt2,rt0,rt9,rt0,rt0,rt2,rt0,rt2,rt0,rt5,rt42,rt321,rt400,rt117,rt373,rt374] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt0,rt0,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt1,rt21,rt487,rt32,rt32,rt373,rt374],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt5,rt1,rt1,rt0,rt0,rt1,rt5,rt401,rt0,rt0,rt2,rt0,rt9,rt0,rt0,rt2,rt0,rt0,rt2,rt333,rt334,rt402,rt555,rt375,rt376] [rt81,rt81,rt81,rt81,rt0,rt81,rt209,rt209,rt1,rt1,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt377,rt377,rt375,rt376],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt5,rt0,rt2,rt47,rt0,rt25,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt0,rt42,rt322,rt403,rt117,rt378,rt379] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt73,rt73,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt32,rt32,rt378,rt379],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt1,rt47,rt0,rt25,rt1,rt0,rt0,rt2,rt1,rt5,rt0,rt0,rt2,rt0,rt9,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt17,rt5,rt39,rt5,rt17,rt17,rt5,rt25,rt0,rt0,rt1,rt2,rt17,rt1,rt0,rt2,rt1,rt0,rt5,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt1,rt22,rt7,rt7,rt7,rt5,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71]]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 93394494191409023 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 vx1 93394494191409023 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 93394494191409023 ≤ 96289541439161839 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1624043342968,0,19831289414,0],
![123419041605,0,0,0],
vx0,
vx59,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,24608773309,188959174],
![17780971077000,272439444732,88542448064,1208340352],
vx56,
![0,377166625382,1432277963,0],
![24830758742341,242185208051,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901908,249721230]
    | 3 => vx23
    | 4 => vx23
    | 5 => ![1582229779038,95737736321,16617081510,456013973]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![1338519965038,95737736321,17742281896,456013973]
    | 13 => vx11
    | 15 => vx60
    | 16 => ![2748211898038,135056312955,33113568873,354891093]
    | 17 => vx61
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt197,rt0,rt1,rt0,rt2,rt9,rt0,rt1,rt0,rt5,rt1,rt2,rt220,rt217,rt262,rt553,rt276,rt225] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt302,rt2,rt85,rt35,rt35,rt35,rt85,rt35,rt35,rt35,rt85,rt35,rt218,rt368,rt368,rt276,rt225],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt2,rt5,rt229,rt159,rt1,rt108,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt5,rt1,rt0,rt2,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt156,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt2,rt2,rt1,rt159,rt0,rt108,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt128,rt125,rt161,rt369,rt106,rt131] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt156,rt2,rt41,rt18,rt18,rt18,rt41,rt18,rt18,rt18,rt41,rt18,rt126,rt230,rt230,rt106,rt131],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt0,rt47,rt2,rt25,rt0,rt2,rt0,rt1,rt2,rt0,rt0,rt2,(264118594,943641),rt5,rt9,rt42,rt318,rt399,rt117,rt370,rt371] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt2,rt5,rt172,rt21,rt21,rt21,rt172,rt21,rt21,rt21,rt172,rt21,rt319,rt32,rt32,rt370,rt371],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt0,rt47,rt0,rt25,rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt2,rt9,rt1,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt0,rt0,rt1,rt47,rt1,rt25,rt0,rt93,rt178,rt2,rt2,rt93,rt0,rt1,rt0,rt2,rt0,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt2,rt1,rt1,rt1,rt0,rt25,rt2,rt1,rt0,rt2,rt0,rt1,rt2,rt0,rt2,rt1,rt2,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt2,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt17,rt5,rt1,rt1,rt5,rt0,rt198,rt2,rt5,rt34,rt0,rt39,rt0,rt1,rt0,rt5,rt34,rt17,rt320,rt59,rt83,rt1,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt1,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt372,rt372,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt47,rt0,rt25,rt0,rt0,rt178,rt0,rt0,rt1,rt2,rt0,rt9,rt0,rt5,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt2,rt73,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt47,rt0,rt25,rt0,rt93,rt0,rt93,rt0,rt2,rt2,rt1,rt0,rt2,rt0,rt42,rt321,rt400,rt117,rt373,rt374] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt5,rt0,rt153,rt21,rt21,rt21,rt153,rt21,rt21,rt21,rt153,rt21,rt487,rt32,rt32,rt373,rt374],
quote90 0 135055527141 0 303794140 804232 0 0 [rt0,rt1,rt5,rt2,rt2,rt0,rt0,rt2,rt2,rt1,rt1,rt5,rt0,rt0,rt1,rt5,rt0,rt0,rt0,rt333,rt334,rt402,rt555,rt375,rt376] [rt81,rt81,rt0,rt81,rt81,rt81,rt209,rt209,rt0,rt0,rt157,rt64,rt64,rt64,rt157,rt64,rt64,rt64,rt157,rt64,rt335,rt377,rt377,rt375,rt376],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt1,rt47,rt0,rt25,rt0,rt0,rt1,rt2,rt2,rt0,rt2,rt2,rt2,rt1,rt0,rt42,rt322,rt403,rt117,rt378,rt379] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt2,rt73,rt138,rt21,rt21,rt21,rt138,rt21,rt21,rt21,rt138,rt21,rt323,rt32,rt32,rt378,rt379],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt25,rt5,rt2,rt1,rt2,rt0,rt0,rt2,rt0,rt2,rt5,rt5,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt73,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt17,rt1,rt1,rt5,rt2,rt25,rt0,rt2,rt1,rt2,rt17,rt0,rt2,rt0,rt1,rt0,rt1,rt42,rt59,rt83,rt117,rt32,rt71] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt22,rt7,rt7,rt7,rt22,rt7,rt7,rt7,rt22,rt7,rt60,rt32,rt32,rt32,rt71]]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 91325336175641922 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 vx1 91325336175641922 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 91325336175641922 ≤ 94155482549621338 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1097403288366,0,17271304687,0],
vx88,
vx49,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723595,432800923445,32050927635,149162026],
![17256144161001,272151105213,76553166943,1286381298],
vx81,
![0,600498258351,1432298053,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx64
  | some i => match i.val with
    | 1 => ![635935335964,51513263387,12004901908,249721230]
    | 3 => vx65
    | 4 => vx65
    | 5 => ![1582229779037,95737736321,16617081510,456013817]
    | 7 => vx64
    | 9 => vx17
    | 10 => vx17
    | 12 => ![1338519965037,95737736321,17742281890,456013817]
    | 13 => vx17
    | 15 => ![1963380459038,95737736321,16617081515,456013817]
    | 16 => ![2714733163038,136753480325,33702097247,350498437]
    | 17 => ![1472091219038,95737736321,16617081515,456013817]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt197,rt1,rt2,rt1,rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt330,rt331,rt332,(160802839,1639673),rt188,rt189] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt328,rt328,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,rt492,rt492,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,(309968292,782537),rt1,rt2,rt159,rt2,rt108,rt1,rt0,rt316,rt2,rt2,rt2,rt1,rt0,rt0,rt2,rt0,rt206,rt207,rt208,rt493,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt296,rt296,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt9,rt0,rt1,rt1,rt1,rt108,rt5,rt5,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt206,rt207,rt208,rt493,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt296,rt296,rt103,rt104],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt2,rt47,rt5,rt25,rt0,rt2,rt0,rt9,rt2,rt0,rt0,rt0,rt2,rt2,rt2,rt92,rt505,rt506,rt158,rt290,rt291] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt0,rt1,rt239,rt13,rt13,rt13,rt239,rt13,rt13,rt13,rt239,rt13,rt582,rt30,rt30,rt290,rt291],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt5,rt0,rt1,rt0,rt5,rt47,rt1,rt25,rt1,rt1,rt240,rt9,rt0,rt0,rt5,rt0,rt418,rt1,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt2,rt5,rt0,rt47,rt1,rt25,rt0,rt9,rt0,rt9,rt0,rt2,rt1,rt2,rt2,rt1,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt5,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt5,rt2,rt0,rt0,rt0,rt0,rt25,rt0,rt1,rt1,rt5,rt5,rt5,rt2,rt2,rt0,rt0,rt0,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt5,rt2,rt1,rt1,rt1,rt0,rt198,rt2,rt0,rt1,rt2,rt2,rt2,rt0,rt2,rt0,rt0,rt0,rt507,rt122,rt123,(163311941,1611020),rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt124,rt124,rt124,rt37,rt124,rt124,rt124,rt37,rt124,rt133,rt494,rt494,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt1,rt1,rt0,rt2,rt17,rt1,rt25,rt34,rt17,rt0,rt17,rt0,rt17,rt5,rt0,rt1,rt5,rt0,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt5,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt0,rt2,rt2,rt1,rt1,rt25,rt0,rt2,rt240,rt2,rt0,rt2,rt9,rt1,rt2,rt0,rt0,rt92,rt508,rt509,rt158,rt292,rt293] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt2,rt2,rt261,rt13,rt13,rt13,rt261,rt13,rt13,rt13,rt261,rt13,rt1,rt30,rt30,rt292,rt293],
quote90 0 136752694017 0 202924386 1260521 0 0 [rt1,rt0,rt2,rt0,rt1,rt1,rt2,rt2,rt0,rt2,rt0,rt1,rt1,rt2,rt2,rt1,rt0,rt2,rt2,(135684766,1967491),(59705949,4638120),(92933956,2931012),(181386477,1438906),(118104310,2277907),(131170596,2035469)] [rt295,rt295,rt295,rt295,rt295,rt295,rt581,rt581,rt9,rt9,(171950221,1517060),rt419,rt419,rt419,(171950221,1517060),rt419,rt419,rt419,(171950221,1517060),rt419,rt0,(127620898,2095189),(127620898,2095189),(118104310,2277907),(131170596,2035469)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt1,rt0,rt2,rt1,rt47,rt1,rt25,rt1,rt1,rt240,rt2,rt1,rt5,rt1,rt2,rt5,rt2,rt1,rt92,rt510,rt511,rt158,rt30,rt294] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt420,rt0,rt241,rt13,rt13,rt13,rt241,rt13,rt13,rt13,rt241,rt13,(149662274,1766894),rt30,rt30,rt30,rt294],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt25,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt1,rt2,rt0,rt0,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt34,rt5,rt1,rt34,rt1,rt5,rt39,rt1,rt0,rt240,rt2,rt5,rt1,rt5,rt0,rt0,rt0,rt0,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44]]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 92950753813771828 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 vx1 92950753813771828 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 92950753813771828 ≤ 95942122910049028 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1097403288366,0,17271304687,0],
vx49,
vx88,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723595,432800923445,37493429128,2342595486],
![17256144161001,272151105213,39224340472,0],
![14552685066310,0,0,0],
![0,393184313199,25576961006,0],
![24615451164691,207313945152,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![635935335964,51513263387,12004901927,249721230]
    | 3 => ![585363818747,51513468655,11046669327,249721890]
    | 4 => ![585363818747,51513468655,11046669327,249721890]
    | 5 => ![1582229779037,95737736321,16617081529,456013298]
    | 7 => vx30
    | 9 => vx30
    | 10 => vx30
    | 12 => ![1338519965037,95737736321,17742282008,456013298]
    | 13 => vx30
    | 15 => ![1963380459038,95737736321,16617081529,456013298]
    | 16 => ![2624527525037,133524096434,35287846325,221325860]
    | 17 => ![1472091219038,95737736321,16617081529,456013298]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt5,rt0,rt1,rt2,rt197,rt1,rt2,rt500,rt2,rt1,rt0,rt9,rt2,rt2,rt2,rt1,rt330,rt331,rt332,(124691486,2151433),rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt328,rt328,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,rt583,rt583,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt9,rt9,rt2,rt229,rt1,rt2,rt108,rt0,rt0,rt316,rt0,rt0,rt5,rt0,rt0,rt0,rt0,rt1,rt206,rt207,rt208,rt584,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt151,rt151,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt1,rt9,rt0,rt1,rt1,rt0,rt108,rt2,rt1,rt5,rt0,rt0,rt2,rt0,rt9,rt2,rt0,rt0,rt206,rt207,rt208,rt584,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt151,rt151,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt5,rt1,rt1,rt5,rt5,rt47,rt1,rt25,rt5,rt2,rt1,rt5,rt1,rt1,rt2,rt9,rt2,rt0,rt0,rt92,rt505,rt506,rt215,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt0,rt1,rt239,rt13,rt13,rt13,rt239,rt13,rt13,rt13,rt239,rt13,rt582,rt119,rt119,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt1,rt47,rt0,rt25,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt418,rt0,rt0,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt1,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt5,rt0,rt5,rt0,rt2,rt5,rt2,rt25,rt0,rt2,rt0,rt93,rt0,rt2,rt1,rt5,rt5,rt5,rt2,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt1,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt1,rt5,rt0,rt0,rt5,rt2,rt25,rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt2,rt2,rt0,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt17,rt39,rt39,rt0,rt5,rt39,rt1,rt198,rt2,rt17,rt1,rt2,rt34,rt0,rt5,rt0,rt5,rt17,rt5,rt507,rt122,rt123,(127200588,2103259),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt1,rt37,rt124,rt124,rt124,rt37,rt124,rt124,rt124,rt37,rt124,rt5,rt585,rt585,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt0,rt1,rt2,rt1,rt0,rt25,rt2,rt1,rt1,rt1,rt0,rt1,rt2,rt1,rt0,rt2,rt0,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt1,rt1,rt0,rt0,rt0,rt25,rt1,rt93,rt0,rt9,rt0,rt0,rt9,rt0,rt0,rt5,rt0,rt92,rt508,rt509,rt215,rt249,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt1,rt2,rt5,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt261,rt13,(165826293,1582307),rt119,rt119,rt249,rt234],
quote90 0 133523302147 0 202924386 1260521 0 0 [rt2,rt5,rt0,rt1,rt2,rt1,rt0,rt586,rt1,rt5,rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt5,rt0,rt587,rt588,rt589,(147070989,1796486),rt590,rt591] [rt175,rt175,rt175,rt175,rt175,rt175,rt388,rt388,rt9,rt2,rt297,rt150,rt150,rt150,rt297,rt150,rt150,rt150,rt297,rt150,(187578844,1387618),rt592,rt592,rt590,rt591],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt47,rt2,rt25,rt0,rt0,rt240,rt2,rt5,rt1,rt9,rt1,rt1,rt0,rt1,rt92,rt510,rt511,rt215,rt256,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt420,rt1,rt241,rt13,rt13,rt13,rt241,rt13,rt13,rt13,rt241,rt13,(149662274,1766894),rt119,rt119,rt256,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt5,rt0,rt0,rt1,rt17,rt2,rt25,rt0,rt2,rt240,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt34,rt17,rt1,rt5,rt1,rt17,rt2,rt25,rt5,rt0,rt240,rt5,rt39,rt0,rt0,rt0,rt0,rt0,rt2,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36]]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 91929503989403627 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 vx1 91929503989403627 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 91929503989403627 ≤ 94920873085680827 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![406923705223,0,11849165900,0],
![0,45384504481,3684440073,0],
vx0,
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,750235604506,103186933895,72832333],
![16907999857001,0,0,1418745599],
vx34,
![0,584682347285,1432322207,0],
vx82] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901908,249721334]
    | 3 => vx63
    | 4 => vx63
    | 5 => ![1582229779038,95737736321,16617081510,456013509]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1338519965038,95737738081,17742282185,456013509]
    | 13 => vx8
    | 15 => ![1963380459038,95737736321,16617081510,456013509]
    | 16 => ![2553392427038,132405726165,36538348537,347792349]
    | 17 => ![1472091219038,95737736321,16617081510,456013509]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt5,rt0,rt0,rt2,rt5,rt0,rt197,rt2,rt2,rt390,rt2,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt243,rt202,rt203,(152035357,1739794),rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt380,rt380,rt281,rt14,rt14,rt14,rt281,rt14,rt14,rt14,rt281,rt14,rt552,rt462,rt462,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt9,rt9,rt2,rt229,rt1,rt2,rt108,rt0,rt1,rt177,rt2,rt9,rt2,rt2,rt1,(218131256,1174647),rt5,rt5,rt141,rt114,rt115,rt463,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt317,rt282,rt282,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt9,rt2,rt0,rt159,rt2,rt108,rt2,rt0,rt177,rt5,rt5,rt1,rt1,rt1,rt1,rt0,rt2,rt141,rt114,rt115,rt463,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt1,rt282,rt282,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt0,rt47,rt0,rt25,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt464,rt2,rt9,rt118,rt556,rt557,rt160,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt404,rt404,rt283,rt16,rt16,rt16,rt283,rt16,rt16,rt16,rt283,rt16,rt1,rt23,rt23,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt5,rt2,rt1,rt47,rt2,rt25,rt0,rt1,rt199,rt9,rt17,rt9,rt0,rt2,rt2,rt1,rt5,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt1,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt5,rt0,rt47,rt0,rt25,rt2,rt9,rt5,rt2,rt1,rt9,rt2,rt2,rt2,rt1,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt0,rt5,rt2,rt25,rt2,rt0,rt199,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt1,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt17,rt0,rt0,rt0,rt0,rt5,rt198,rt2,rt0,(169774907,1537215),rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt558,rt146,rt147,(154544460,1711141),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt148,rt148,rt148,rt43,rt148,rt148,rt148,rt43,rt148,rt5,rt465,rt465,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt5,rt9,rt0,rt17,rt5,rt25,rt17,rt17,rt1,rt34,rt1,rt17,rt5,rt1,rt17,rt1,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt0,rt1,rt0,rt2,rt47,rt1,rt25,rt5,rt93,rt199,rt2,rt1,rt2,(287059674,863032),rt1,rt2,rt0,rt1,rt118,rt559,rt560,rt160,rt23,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt0,(176204584,1481824),rt284,rt16,rt16,rt16,rt284,rt16,rt16,rt16,rt284,rt16,rt0,rt23,rt23,rt23,rt234],
quote90 0 132404933300 0 250671290 990891 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt2,(137031413,1947212),(56801505,4882161),(90394136,3018980),(175831058,1484918),rt561,rt562] [rt285,rt285,rt285,rt285,rt285,rt285,rt17,rt17,rt563,rt563,rt466,rt250,rt250,rt250,rt466,rt250,rt250,rt250,rt466,rt250,rt2,rt564,rt564,rt561,rt562],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt5,rt0,rt5,rt47,rt2,rt25,rt2,rt0,rt199,rt1,rt5,rt1,rt0,rt0,rt0,rt2,rt2,rt118,rt565,rt566,rt160,rt256,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt381,rt381,rt286,rt16,rt16,rt16,rt286,rt16,rt16,rt16,rt286,rt16,(194349380,1331542),rt23,rt23,rt256,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt2,rt0,rt2,rt25,rt1,rt1,rt5,rt0,rt1,rt5,rt1,rt0,rt0,rt0,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt5,rt17,rt17,rt17,rt5,rt2,rt39,rt0,rt0,rt1,rt2,rt39,rt2,rt1,rt0,rt1,rt0,rt5,rt118,rt146,rt147,rt1,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt5,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36]]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 90361830214948415 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 vx1 90361830214948415 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 90361830214948415 ≤ 93353199311225615 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx87,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![406923705222,45384504481,8077298578,0],
![0,0,7456307395,0],
vx0,
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,479581674134,55918519417,72832333],
![16907999857001,270653930373,54456260810,1247370939],
![16945028558206,0,0,0],
vx57,
![24319682783795,223613574594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx66
  | some i => match i.val with
    | 1 => ![635935335966,51513252455,12004901818,249721334]
    | 3 => ![585363818748,51513487353,11046669220,249721334]
    | 4 => ![585363818748,51513487353,11046669220,249721334]
    | 5 => ![1582229779038,95737736321,16617081507,456014154]
    | 7 => vx66
    | 9 => ![1338519965038,95737736321,16617081477,456014154]
    | 10 => vx66
    | 12 => ![1338519965038,95737738081,17742281997,456014154]
    | 13 => ![1338519965038,95737736321,16617081477,456014154]
    | 15 => ![1963380459039,95737736321,16617081507,456014154]
    | 16 => ![2435646487083,137668709938,38608233268,367945784]
    | 17 => ![1472091219039,95737736321,16617081507,456014154]
    | 18 => vx66
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt5,rt0,rt0,rt1,rt197,rt2,rt0,rt5,rt0,rt0,rt2,rt0,rt0,rt5,rt0,rt1,rt243,rt202,rt203,rt275,rt166,rt167] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt380,rt380,rt281,rt14,rt14,rt14,rt281,rt14,rt14,rt14,rt281,rt14,rt0,rt354,rt354,rt166,rt167],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt554,rt9,rt1,rt2,rt1,rt2,rt108,rt0,rt0,rt177,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt141,rt114,rt115,rt168,rt88,rt89] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt317,rt223,rt223,rt88,rt89],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt1,rt2,rt1,rt0,rt159,rt1,rt108,rt0,rt2,rt177,rt0,rt2,rt0,rt0,rt1,rt2,(183216945,1423745),rt9,rt141,rt114,rt115,rt168,rt88,rt89] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt1,rt223,rt223,rt88,rt89],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt0,rt47,rt1,rt25,rt0,rt0,rt199,rt0,rt2,rt0,rt1,rt1,rt464,rt0,(318323584,753179),rt118,rt556,rt557,rt343,rt196,(127721577,2093256)] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt404,rt404,rt283,rt16,rt16,rt16,rt283,rt16,rt16,rt16,rt283,rt16,rt1,rt216,rt216,rt196,(127721577,2093256)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt0,rt1,rt2,rt0,rt47,rt0,rt25,rt1,rt2,rt199,rt0,rt0,rt0,rt2,rt0,rt464,rt1,rt1,rt118,rt146,rt147,rt343,rt196,rt257] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt216,rt216,rt196,rt257],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt1,rt2,rt0,rt0,rt0,rt1,rt25,rt0,rt2,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt5,rt1,rt118,rt146,rt147,rt343,rt196,rt257] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt0,rt216,rt216,rt196,rt257],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt1,rt0,rt504,rt25,rt9,rt0,rt199,rt1,rt0,rt9,rt2,rt0,rt1,rt1,rt2,rt118,rt146,rt147,rt343,rt196,rt257] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt216,rt216,rt196,rt257],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt5,rt5,rt17,rt2,rt5,rt17,rt1,rt198,rt2,rt5,rt5,rt0,rt5,rt0,rt5,rt1,rt39,rt5,rt17,rt558,rt146,rt147,rt1,rt196,rt257] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt148,rt148,rt148,rt43,rt148,rt148,rt148,rt43,rt148,rt0,(114462607,2351128),(114462607,2351128),rt196,rt257],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt0,rt5,rt0,rt25,rt0,rt0,rt1,rt0,rt0,rt1,rt5,rt1,rt5,rt0,rt5,rt118,rt146,rt147,rt343,rt196,rt257] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt0,rt216,rt216,rt196,rt257],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt5,rt0,rt2,rt5,rt0,rt25,rt1,rt9,rt199,rt9,rt2,rt5,rt9,rt0,rt1,rt0,rt2,rt118,rt559,rt560,rt343,rt196,(128497851,2078351)] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt5,(176204584,1481824),rt284,rt16,rt16,rt16,rt284,rt16,rt16,rt16,rt284,rt16,rt2,rt216,rt216,rt196,(128497851,2078351)],
quote90 0 137667916807 0 250671290 990891 0 0 [rt0,rt2,rt1,rt2,rt2,rt2,rt5,rt9,rt5,rt0,rt0,rt0,rt5,rt0,rt1,rt0,rt2,rt2,rt1,(142478477,1865186),(55587630,4989249),(89919354,3035424),(186315465,1398082),(116831974,2302336),(129459696,2061234)] [rt495,rt495,rt495,rt495,rt495,rt495,(109862263,2460815),(109862263,2460815),rt1,rt0,(128216963,2083744),rt421,rt421,rt421,(128216963,2083744),rt421,rt421,rt421,(128216963,2083744),rt421,(236636540,1070146),(131088863,2036700),(131088863,2036700),(116831974,2302336),(129459696,2061234)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt1,rt47,rt0,rt25,rt1,rt2,rt199,rt2,rt0,rt0,rt5,rt2,rt2,rt1,rt2,rt118,rt565,rt566,rt343,rt196,(127497262,2097562)] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt381,rt381,rt286,rt16,rt16,rt16,rt286,rt16,rt16,rt16,rt286,rt16,rt0,rt216,rt216,rt196,(127497262,2097562)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt1,rt1,rt2,rt0,rt0,rt25,rt9,rt2,rt199,rt2,rt0,rt1,rt1,rt5,rt1,rt1,rt2,rt118,rt146,rt147,rt343,rt196,rt257] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt5,rt216,rt216,rt196,rt257],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt5,rt39,rt39,rt17,rt1,rt5,rt1,rt25,rt0,rt2,rt199,rt2,rt5,rt2,rt2,rt1,rt1,rt5,rt0,rt118,rt146,rt147,rt343,rt196,rt257] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt216,rt216,rt196,rt257]]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 91088567746457964 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 vx1 91088567746457964 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 91088567746457964 ≤ 94079936842735164 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1097403288366,0,15281949043,0],
![0,0,2576182426,0],
vx49,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723595,704952028658,32050927635,149162026],
![17256144161001,0,76553166943,1286381298],
vx0,
![16624797967360,600498258351,1432298053,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![635935335964,51513263387,12004901908,249721230]
    | 3 => vx65
    | 4 => vx65
    | 5 => ![1582229779037,95737736321,16617081510,456013817]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx64
    | 12 => ![1338519965037,95737736321,17742281890,456013817]
    | 13 => vx64
    | 15 => ![1963380459038,95737736321,16617081515,456013817]
    | 16 => ![2624527525037,133524096434,35287846325,356969217]
    | 17 => ![1472091219038,95737736321,16617081510,456013817]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt9,rt5,rt0,rt0,rt0,rt197,rt0,rt2,rt1,rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt0,rt330,rt331,rt332,(160802839,1639673),rt188,rt189] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt328,rt328,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,rt492,rt492,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt2,rt9,rt0,rt229,rt159,rt5,rt108,rt0,rt1,rt1,rt0,rt5,rt2,rt2,rt0,rt1,rt0,rt0,rt206,rt207,rt208,rt493,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt296,rt296,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt2,rt2,rt0,rt159,rt5,rt108,rt2,rt2,rt1,rt0,rt2,rt2,rt5,rt0,rt2,rt5,rt1,rt206,rt207,rt208,rt493,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt296,rt296,rt103,rt104],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt5,rt2,rt1,rt2,rt47,rt0,rt25,rt0,rt2,rt5,rt5,rt2,rt2,rt0,rt2,rt418,rt2,rt2,rt92,rt505,rt506,rt158,rt290,rt291] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt1,(199199597,1291371),rt239,rt13,rt13,rt13,rt239,rt13,rt13,rt13,rt239,rt13,rt582,rt30,rt30,rt290,rt291],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt5,rt0,rt2,rt2,rt0,rt47,rt2,rt25,rt9,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt418,rt5,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt0,rt2,rt2,rt0,rt0,rt2,rt25,rt0,rt93,rt0,rt2,rt2,rt9,rt1,rt1,rt0,rt5,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt1,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt5,rt1,rt2,rt2,rt47,rt0,rt25,rt5,rt2,rt240,rt2,rt2,rt1,rt1,rt2,rt2,rt0,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt5,rt0,rt0,rt2,rt0,rt2,rt198,rt1,rt0,(181634731,1436850),rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt507,rt122,rt123,(163311941,1611020),rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt124,rt124,rt124,rt37,rt124,rt124,rt124,rt37,rt124,rt133,rt494,rt494,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt5,rt5,rt5,rt34,rt25,rt17,rt34,rt240,rt17,rt0,rt39,rt17,rt1,rt1,rt0,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt1,rt5,rt1,rt0,rt47,rt2,rt25,rt1,rt2,rt240,rt2,rt1,rt1,rt9,rt0,rt2,rt0,rt2,rt92,rt508,rt509,rt158,rt292,rt293] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt0,rt1,rt261,rt13,rt13,rt13,rt261,rt13,rt13,rt13,rt261,rt13,rt1,rt30,rt30,rt292,rt293],
quote90 0 133523302147 0 323741639 734142 0 0 [rt1,rt1,rt0,rt0,rt0,rt5,rt0,rt586,rt1,rt5,rt2,rt0,rt5,rt0,rt0,rt2,rt0,rt0,rt5,rt587,rt588,rt589,(183182342,1424032),rt593,rt594] [rt175,rt175,rt175,rt175,rt175,rt175,rt388,rt388,rt2,(276682329,899495),rt297,rt150,rt150,rt150,rt297,rt150,rt150,rt150,rt297,rt150,rt1,rt595,rt595,rt593,rt594],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt1,rt2,rt0,rt47,rt2,rt25,rt1,rt1,rt5,rt0,rt0,rt2,rt5,rt0,rt1,rt2,rt2,rt92,rt510,rt511,rt158,rt327,rt294] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt420,rt0,rt241,rt13,rt13,rt13,rt241,rt13,rt13,rt13,rt241,rt13,rt1,rt30,rt30,rt327,rt294],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt2,rt1,rt0,rt25,rt2,rt0,rt0,rt0,rt0,rt5,rt0,rt1,rt0,rt0,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt34,rt5,rt39,rt5,rt0,rt25,rt0,rt1,rt0,rt0,rt17,rt2,rt0,rt0,rt2,rt2,rt2,rt92,rt122,rt123,rt5,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt1,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44]]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 91142124897181673 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 vx1 91142124897181673 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 91142124897181673 ≤ 94037172144934489 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨vx1,vx87,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1097403288366,0,17858131468,0],
vx49,
vx0,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,432800923445,76717769600,2342595486],
![17256144161000,272151105213,0,0],
![14552685066310,0,0,0],
![0,600498258351,25576961006,0],
vx18] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => ![635935335967,51513263387,12004901928,249721230]
    | 3 => ![585363818748,51513468655,11046669328,249721890]
    | 4 => ![585363818748,51513468655,11046669328,249721890]
    | 5 => ![1582229779039,95737736321,16617081530,456013298]
    | 7 => vx31
    | 9 => vx31
    | 10 => vx31
    | 12 => ![1338519965039,95737736321,17742282009,456013298]
    | 13 => vx31
    | 15 => ![1963380459040,95737736321,16617081530,456013298]
    | 16 => ![2624527525039,133524096434,35287846326,221325860]
    | 17 => ![1472091219040,95737736321,16617081530,456013298]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt5,(238872951,1057517),rt0,rt0,rt197,rt0,rt9,rt500,rt0,rt2,rt0,rt0,rt2,rt1,rt1,rt0,rt330,rt331,rt332,(124691486,2151433),rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt328,rt328,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,rt583,rt583,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt9,rt2,rt1,rt229,rt159,rt0,rt108,rt1,rt1,rt316,rt5,rt5,rt1,rt2,rt0,rt2,rt0,rt0,rt206,rt207,rt208,rt584,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt151,rt151,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt0,rt9,rt1,rt0,rt5,(205190268,1247726),rt108,rt0,rt2,rt5,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt206,rt207,rt208,rt584,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt151,rt151,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt5,rt2,rt0,rt0,rt47,rt2,rt25,rt1,rt0,rt240,rt1,rt0,rt5,rt0,rt0,rt418,rt1,rt2,rt92,rt505,rt506,rt215,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt1,rt5,rt239,rt13,rt13,rt13,rt239,rt13,rt13,rt13,rt239,rt13,rt582,rt119,rt119,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt5,rt0,rt1,rt1,rt2,rt47,rt0,rt25,rt1,rt1,rt0,rt0,rt0,rt0,rt0,rt5,rt2,rt2,rt2,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt1,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt0,rt2,rt9,rt47,rt1,rt25,rt1,rt2,rt0,rt9,rt1,rt2,rt1,rt1,rt0,rt1,rt5,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt2,rt0,rt9,rt1,rt0,rt25,rt0,rt1,rt0,rt1,rt0,rt5,rt2,rt0,rt2,rt0,rt1,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt39,rt17,rt5,rt2,rt2,rt17,rt0,rt198,rt1,rt1,rt17,rt1,rt5,rt0,rt17,rt2,rt17,rt17,rt17,rt507,rt122,rt123,(127200588,2103259),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt124,rt124,rt124,rt37,rt124,rt124,rt124,rt37,rt124,rt133,rt585,rt585,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt5,rt1,rt2,rt0,rt0,rt0,rt25,rt5,rt0,rt240,rt2,rt2,rt1,rt0,rt0,rt2,rt2,rt1,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt5,rt1,rt0,rt2,rt0,rt1,rt25,rt2,rt2,rt0,rt9,rt0,rt5,rt2,rt2,rt2,rt1,rt0,rt92,rt508,rt509,rt215,rt249,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt0,rt2,rt261,rt13,rt13,rt13,rt261,rt13,rt13,rt13,rt261,rt13,(165826293,1582307),rt119,rt119,rt249,rt234],
quote90 0 133523302147 0 202924386 1260521 0 0 [rt1,rt0,rt1,rt1,rt0,rt2,rt1,rt586,rt1,rt0,rt1,rt1,rt2,rt2,rt1,rt5,rt1,rt2,rt5,rt587,rt588,rt589,(147070989,1796486),rt590,rt591] [rt175,rt175,rt175,rt175,rt175,rt175,rt388,rt388,rt9,rt9,rt297,rt150,rt150,rt150,rt297,rt150,rt150,rt150,rt297,rt150,rt0,rt592,rt592,rt590,rt591],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt1,rt47,rt0,rt25,rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt5,rt0,rt1,rt92,rt510,rt511,rt215,rt256,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt420,rt420,rt241,rt13,rt13,rt13,rt241,rt13,rt13,rt13,rt241,rt13,rt1,rt119,rt119,rt256,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt2,rt5,rt2,rt47,rt1,rt25,rt5,rt1,rt1,rt0,rt2,rt2,rt2,rt1,rt5,rt0,rt0,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt17,rt5,rt5,rt0,rt17,rt34,rt1,rt25,rt0,rt0,rt0,rt0,rt17,rt0,rt0,rt1,rt5,rt2,rt1,rt92,rt122,rt123,rt215,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt5,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt119,rt119,rt23,rt36]]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 88051710036431448 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 vx1 88051710036431448 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 88051710036431448 ≤ 90881856410410864 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![1097403288367,0,17271304687,0],
vx88,
vx49,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,704952028658,30478244988,149162026],
![17256144161000,0,78125849591,1286381298],
vx81,
![0,600498258351,1432298053,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx67
  | some i => match i.val with
    | 1 => ![635935335965,51513263387,12004901907,249721230]
    | 3 => ![585363818747,51513468655,11046669247,249721289]
    | 4 => ![585363818747,51513468655,11046669247,249721289]
    | 5 => ![1582229779038,95737736321,16617081515,456013817]
    | 7 => vx67
    | 9 => ![1338519965038,95737736321,16617081515,456013817]
    | 10 => vx67
    | 12 => ![1338519965038,95737736321,17742281890,456013817]
    | 13 => vx67
    | 15 => ![1963380459039,95737736321,16617081509,456013817]
    | 16 => ![2624527525038,133524096434,35287846325,356969217]
    | 17 => ![1472091219039,95737736321,16617081509,456013817]
    | 18 => ![1338519965038,95737736321,16617081515,456013817]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt197,rt0,rt2,rt500,rt5,rt1,rt2,rt1,rt2,rt1,rt0,rt5,rt330,rt331,rt332,(160802839,1639673),rt188,rt189] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt328,rt328,rt152,rt63,rt63,rt63,rt152,rt63,rt63,rt63,rt152,rt63,rt362,rt492,rt492,rt188,rt189],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt9,rt9,rt2,rt229,rt159,rt0,rt108,rt2,rt0,rt316,rt2,rt1,rt1,rt0,rt0,(234975644,1079526),rt2,rt2,rt206,rt207,rt208,rt493,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt296,rt296,rt103,rt104],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt93,rt0,rt9,rt0,rt0,rt159,rt0,rt108,rt0,rt0,rt316,rt0,rt1,rt0,rt0,rt1,rt2,rt2,rt1,rt206,rt207,rt208,rt493,rt103,rt104] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt195,rt195,rt74,rt33,rt33,rt33,rt74,rt33,rt33,rt33,rt74,rt33,rt227,rt296,rt296,rt103,rt104],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt5,rt9,rt0,rt0,rt47,rt5,rt25,rt1,rt0,rt240,rt0,rt0,rt1,rt0,rt2,rt418,rt0,rt2,rt92,rt505,rt506,rt158,rt290,rt291] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt0,(199199597,1291371),rt239,rt13,rt13,rt13,rt239,rt13,rt13,rt13,rt239,rt13,rt1,rt30,rt30,rt290,rt291],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt1,rt47,rt2,rt25,rt0,rt5,rt0,rt0,rt2,rt1,rt1,rt0,rt418,rt0,rt1,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt1,rt25,rt0,rt2,rt240,rt9,rt0,rt2,rt1,rt0,rt0,rt1,rt0,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt9,rt2,rt1,rt1,rt1,rt1,rt0,rt25,rt1,rt1,rt1,rt1,rt0,rt1,rt5,rt2,rt2,rt0,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt9,rt1,rt0,rt0,rt0,rt1,rt0,rt198,rt0,rt5,(181634731,1436850),rt0,rt2,rt0,rt1,rt0,rt1,rt1,rt0,rt507,rt122,rt123,(163311941,1611020),rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt124,rt124,rt124,rt37,rt124,rt124,rt124,rt37,rt124,rt133,rt494,rt494,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt1,rt1,rt17,rt25,rt5,rt5,rt0,rt1,rt0,rt17,rt17,rt5,rt5,rt1,rt0,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt0,rt0,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt5,rt0,rt2,rt25,rt2,rt2,rt0,rt9,rt2,rt2,rt2,rt0,rt1,rt0,rt1,rt92,rt508,rt509,rt158,rt292,rt293] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt2,rt1,rt261,rt13,rt13,rt13,rt261,rt13,rt13,rt13,rt261,rt13,rt1,rt30,rt30,rt292,rt293],
quote90 0 133523302147 0 250671290 990891 0 0 [rt0,rt0,rt1,rt1,rt2,rt0,rt2,rt586,rt0,rt0,rt0,rt0,rt5,rt0,rt17,rt0,rt1,rt0,rt0,rt587,rt588,rt589,(183182342,1424032),rt593,rt594] [rt175,rt175,rt175,rt175,rt175,rt175,rt388,rt388,rt9,rt2,rt297,rt150,rt150,rt150,rt297,rt150,rt150,rt150,rt297,rt150,rt5,rt595,rt595,rt593,rt594],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt5,rt47,rt0,rt25,rt0,rt2,rt1,rt0,rt5,rt0,rt0,rt0,rt5,rt0,rt1,rt92,rt510,rt511,rt158,rt327,rt294] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt420,rt420,rt241,rt13,rt13,rt13,rt241,rt13,rt13,rt13,rt241,rt13,(149662274,1766894),rt30,rt30,rt327,rt294],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt5,rt2,rt1,rt2,rt0,rt1,rt25,rt0,rt1,rt240,rt0,rt0,rt0,rt2,rt5,rt2,rt0,rt5,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt151,rt1,rt1,rt5,rt5,rt1,rt0,rt25,rt0,rt0,rt0,rt2,rt39,rt1,rt1,rt1,rt0,rt1,rt2,rt92,rt122,rt123,rt158,rt30,rt44] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt95,rt95,rt37,rt13,rt13,rt13,rt37,rt13,rt13,rt13,rt37,rt13,rt133,rt30,rt30,rt30,rt44]]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 89072959288119127 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 vx1 89072959288119127 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 89072959288119127 ≤ 91903105662098543 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx4,
vx0,
![406923705222,0,15533605972,0],
vx0,
![0,45384504481,0,0],
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114739,479581674134,103186933895,1491577931],
vx20,
vx0,
![15021219562311,584682347285,1432322207,0],
vx82] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx32
  | some i => match i.val with
    | 1 => ![635935335964,51513252455,12004901909,249721334]
    | 3 => ![585363818747,51513487353,11046669505,249721334]
    | 4 => ![585363818747,51513487353,11046669505,249721334]
    | 5 => ![1582229779037,95737736321,16617081511,456013510]
    | 7 => vx32
    | 9 => vx32
    | 10 => vx32
    | 12 => ![1338519965037,95737738081,17742282186,456013510]
    | 13 => vx32
    | 15 => ![1963380459038,95737736321,16617081511,456013510]
    | 16 => ![2672095624039,135227045871,34451633790,337217720]
    | 17 => ![1472091219038,95737736321,16617081511,456013510]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt5,rt0,rt0,rt0,rt197,rt0,rt1,rt390,rt1,rt2,rt0,rt0,rt0,rt1,(189079604,1375189),rt0,rt243,rt202,rt203,(152035357,1739794),rt139,rt140] [rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt380,rt380,rt281,rt14,rt14,rt14,rt281,rt14,rt14,rt14,rt281,rt14,rt552,rt462,rt462,rt139,rt140],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt9,rt9,rt5,rt229,rt1,rt0,rt108,rt2,rt0,rt177,rt5,rt0,rt1,rt2,rt5,rt2,(183216945,1423745),rt1,rt141,rt114,rt115,rt463,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt317,rt282,rt282,rt69,rt70],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt9,rt2,rt2,rt1,rt1,rt1,rt0,rt108,rt2,rt2,rt177,rt0,rt0,rt0,rt9,rt0,rt1,rt1,rt2,rt141,rt114,rt115,rt463,rt69,rt70] [rt11,rt11,rt11,rt11,rt11,rt11,rt49,rt49,rt231,rt231,rt173,rt14,rt14,rt14,rt173,rt14,rt14,rt14,rt173,rt14,rt5,rt282,rt282,rt69,rt70],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt1,rt5,rt2,rt1,rt47,rt1,rt25,rt1,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt464,rt2,rt9,rt118,rt556,rt557,rt160,rt232,rt233] [rt4,rt4,rt4,rt4,rt4,rt4,rt109,rt109,rt1,rt404,rt283,rt16,rt16,rt16,rt283,rt16,rt16,rt16,rt283,rt16,rt1,rt23,rt23,rt232,rt233],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt2,rt1,rt0,rt2,rt47,rt0,rt25,rt9,rt5,rt17,rt0,rt5,rt0,rt5,rt0,rt464,rt0,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt5,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt0,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt0,rt5,rt2,rt25,rt2,rt9,rt199,rt9,rt1,rt9,rt1,rt0,rt1,rt0,rt2,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt0,rt1,rt2,rt25,rt2,rt1,rt5,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt260,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt1,rt1,rt2,rt5,rt2,rt0,rt198,rt2,rt0,(169774907,1537215),rt0,rt5,rt1,rt0,rt1,rt2,rt1,rt5,rt558,rt146,rt147,(154544460,1711141),rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt148,rt148,rt148,rt43,rt148,rt148,rt148,rt43,rt148,rt0,rt465,rt465,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt1,rt0,rt0,rt17,rt1,rt25,rt5,rt5,rt199,rt17,rt0,rt151,rt1,rt9,rt1,rt0,rt1,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt0,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt2,rt1,rt1,rt1,rt47,rt1,rt25,rt1,rt9,rt199,rt9,rt0,rt1,rt9,rt1,rt0,rt0,rt0,rt118,rt559,rt560,rt160,rt249,rt234] [rt4,rt4,rt4,rt4,rt4,rt4,rt110,rt110,rt1,rt5,rt284,rt16,rt16,rt16,rt284,rt16,rt16,rt16,rt284,rt16,rt0,rt23,rt23,rt249,rt234],
quote90 0 135226257054 0 316069962 761098 0 0 [rt5,rt0,rt2,rt2,rt0,rt1,rt1,(235970040,1073910),rt1,rt2,rt0,rt0,rt1,rt2,rt0,rt0,rt0,rt2,rt2,(131540057,2029906),(58025251,4774203),(90872778,3002402),(173467848,1504491),(111808724,2414405),(126625498,2114300)] [rt496,rt496,rt496,rt496,rt496,rt496,(120527540,2231381),(120527540,2231381),rt0,(228889330,1113895),(138882240,1919341),rt17,rt17,rt17,(138882240,1919341),rt17,rt17,rt17,(138882240,1919341),rt17,rt2,(122049483,2202160),(122049483,2202160),(111808724,2414405),(126625498,2114300)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt1,rt0,rt2,rt47,rt1,rt25,rt2,rt0,rt1,rt2,rt1,rt5,rt0,rt1,rt1,rt0,rt1,rt118,rt565,rt566,rt160,rt256,rt235] [rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt381,rt381,rt286,rt16,rt16,rt16,rt286,rt16,rt16,rt16,rt286,rt16,(194349380,1331542),rt23,rt23,rt256,rt235],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt2,rt2,rt1,rt1,rt0,rt25,rt0,rt2,rt199,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt0,rt23,rt23,rt23,rt36],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt151,rt39,rt17,rt1,rt5,rt34,rt2,rt25,rt1,rt2,rt5,rt1,rt34,rt2,rt1,rt0,rt1,(202346794,1265305),rt2,rt118,rt146,rt147,rt160,rt23,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt15,rt80,rt80,rt43,rt16,rt16,rt16,rt43,rt16,rt16,rt16,rt43,rt16,rt0,rt23,rt23,rt23,rt36]]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 88553201462582619 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 vx1 88553201462582619 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 88553201462582619 ≤ 91448248710335435 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

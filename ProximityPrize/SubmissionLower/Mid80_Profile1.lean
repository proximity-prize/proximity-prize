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
def p_24_16_0_0_0 : Profile := ⟨HS47, ML107, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_24_16_0_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 0) i k = p_24_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = (46286435557658340019 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
theorem p_24_16_0_0_0_valid : p_24_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0

section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS48, ML110, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = (46286435557658340019 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
theorem p_24_16_16_0_0_valid : p_24_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_16_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0

section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS49, ML113, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (1108852394483700086 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0

section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS50, ML116, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = (1108852394483700086 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
theorem p_24_24_8_0_0_valid : p_24_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_8_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0

section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS51, ML119, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = (1109713780376925086 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
theorem p_24_8_8_0_0_valid : p_24_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_8_8_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0

section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS52, ML122, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = (45895500947602554769 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
theorem p_25_16_0_0_0_valid : p_25_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_16_0_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0

section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS53, ML123, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = (45580825822037823019 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
theorem p_25_17_16_0_0_valid : p_25_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_16_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0

section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS54, ML124, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = (45365455629574078519 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
theorem p_25_17_1_0_0_valid : p_25_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_1_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0

section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS55, ML125, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ML126.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = (45580825822037823019 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
theorem p_25_1_0_0_0_valid : p_25_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_1_0_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0

section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS56, ML128, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ML129.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = (945158194708643138399 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
theorem p_25_24_16_0_0_valid : p_25_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_16_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0

section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS57, ML131, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = (1099106102266242836 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
theorem p_25_24_24_0_0_valid : p_25_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_24_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0

section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS58, ML132, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = (1099106102266242836 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
theorem p_25_24_8_0_0_valid : p_25_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_8_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0

section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS59, ML133, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = (938550017071783771649 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
theorem p_25_25_0_0_0_valid : p_25_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_0_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0

section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS60, ML136, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = (1091261016033327086 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
theorem p_25_25_24_0_0_valid : p_25_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0

section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS61, ML137, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = (1091261016033327086 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
theorem p_25_25_8_0_0_valid : p_25_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_8_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0

section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS62, ML138, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = (945158194708643138399 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
theorem p_25_8_0_0_0_valid : p_25_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_0_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0

section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS63, ML141, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = (1099967488159467836 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
theorem p_25_8_8_0_0_valid : p_25_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_8_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0

section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS64, ML142, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = (938550017071783771649 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
theorem p_25_9_0_0_0_valid : p_25_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_0_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0

section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS65, ML143, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (1092122401926552086 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_8_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0

section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS66, ML144, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = (1086753061948231586 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
theorem p_25_9_9_0_0_valid : p_25_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_9_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0

section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS67, ML145, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = (288982117362986490451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
theorem p_26_0_0_0_0_valid : p_26_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_0_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0

section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS68, ML148, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (531133662433060238 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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
def p_26_2_0_0_0 : Profile := ⟨HS69, ML151, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_26_2_0_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 0) i k = p_26_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = (12156083442338135641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
theorem p_26_2_0_0_0_valid : p_26_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_2_0_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0

section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS70, ML154, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = (286383552013792153201 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
theorem p_27_0_0_0_0_valid : p_27_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_0_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0

section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS71, ML155, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = (336042296163248732 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
theorem p_27_10_10_0_0_valid : p_27_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_10_0_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0

section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS72, ML158, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = (22090879817386958 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
theorem p_27_10_8_0_0_valid : p_27_10_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_8_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0

section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS73, ML161, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = (21913389178633208 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
theorem p_27_11_8_0_0_valid : p_27_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_8_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_8_0_0

section Prof_p_27_11_9_0_0
def p_27_11_9_0_0 : Profile := ⟨HS74, ML162, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = (21791910898580708 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
theorem p_27_11_9_0_0_valid : p_27_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_9_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0

section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS75, ML163, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = (286383552013792153201 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
theorem p_27_16_0_0_0_valid : p_27_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_0_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_0_0_0

section Prof_p_27_16_16_0_0
def p_27_16_16_0_0 : Profile := ⟨HS76, ML166, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = (286383552013792153201 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
theorem p_27_16_16_0_0_valid : p_27_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_16_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_16_0_0

section Prof_p_27_17_0_0_0
def p_27_17_0_0_0 : Profile := ⟨HS77, ML169, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = (284291887943861877451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
theorem p_27_17_0_0_0_valid : p_27_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_0_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_0_0_0

section Prof_p_27_17_16_0_0
def p_27_17_16_0_0 : Profile := ⟨HS78, ML170, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = (284291887943861877451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
theorem p_27_17_16_0_0_valid : p_27_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_16_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_16_0_0

section Prof_p_27_17_17_0_0
def p_27_17_17_0_0 : Profile := ⟨HS79, ML171, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = (282860309605720516951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
theorem p_27_17_17_0_0_valid : p_27_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_17_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_17_0_0

section Prof_p_27_17_1_0_0
def p_27_17_1_0_0 : Profile := ⟨HS80, ML172, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = (282860309605720516951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
theorem p_27_17_1_0_0_valid : p_27_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_1_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_1_0_0

section Prof_p_27_1_0_0_0
def p_27_1_0_0_0 : Profile := ⟨HS81, ML173, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = (284291887943861877451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
theorem p_27_1_0_0_0_valid : p_27_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0

section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS82, ML174, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = (282860309605720516951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
theorem p_27_1_1_0_0_valid : p_27_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_1_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0

section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS83, ML175, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = (453084978834115886267 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
theorem p_27_24_0_0_0_valid : p_27_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0

section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS84, ML178, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ML179.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = (453084978834115886267 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
theorem p_27_24_16_0_0_valid : p_27_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_16_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0

section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS85, ML181, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = (526150264149925988 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
theorem p_27_24_24_0_0_valid : p_27_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_24_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0

section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS86, ML182, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = (526150264149925988 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
theorem p_27_24_8_0_0_valid : p_27_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_8_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0

section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS87, ML185, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = (449706136874997748517 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
theorem p_27_25_0_0_0_valid : p_27_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0

section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS88, ML186, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ML179.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = (447393587251846320017 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
theorem p_27_25_17_0_0_valid : p_27_25_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_17_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0

section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS89, ML187, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = (447393587251846320017 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
theorem p_27_25_1_0_0_valid : p_27_25_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_1_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0

section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS90, ML188, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = (522138975714091238 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
theorem p_27_25_24_0_0_valid : p_27_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_24_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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

namespace p_24_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13546105444,0,200583871],
![0,0,0,0],
![641099344983,90756068503,4885442714,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,872358335],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8249405558,0,223300135],
![0,0,0,0],
![0,369331432541,60836553032,2017678648],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1068218363826,66563689382,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131368892,24492698769,389893477]
  | some i => match i.val with
    | 1 => ![449053907347,132194097300,16817480829,402137066]
    | 3 => ![414342921272,132194106189,16817480829,437540770]
    | 4 => ![414342921272,132194106189,16817480829,437540770]
    | 5 => ![1842475977301,118816055784,18233869940,551197500]
    | 7 => ![2032392764441,116494077173,20113360034,430148686]
    | 9 => ![1852877126993,116583386005,24086243531,474669648]
    | 10 => ![2029779504400,116457591442,20087497229,431241722]
    | 12 => ![1706725617109,117892189239,23092579897,517045734]
    | 13 => ![2017632727974,116287881967,19967288220,446271407]
    | 15 => ![2719831986288,116232192961,19293565974,466836606]
    | 16 => ![3629876735458,140907580682,44510756987,332468804]
    | 17 => ![3256389519287,116232192961,19293565974,466836606]
    | 18 => ![2591998654835,120092444341,23057189590,381677325]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132171842946,16813670253,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 91673929, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4366723, 4339795, 2831419, 2312176]⟩,
⟨67524,132171851833,16813670253,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 91673929, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4392491, 4339795, 2833689, 2312176]⟩,
⟨67524,132171851833,16813670253,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 91673929, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4392491, 4339795, 2833689, 2312176]⟩,
⟨52162,118795974615,18229885759,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 155101276, 155101276, 119124161, 75770749, 75770749, 75770749, 139308715, 75770749, 75770749, 75770749, 139308715, 70889811, 61916512, 93247068, 93247068, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2487149, 2487149, 3294727, 5288792, 5288792, 5288792, 2790804, 5288792, 5288792, 5288792, 2790804, 5666980, 6513680, 4260304, 4260304, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066361,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 167710280, 167710280, 128808396, 81930558, 81930558, 81930558, 149848420, 81930558, 81930558, 81930558, 149848420, 76652822, 66600940, 95334559, 95334559, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2277079, 2277079, 3023458, 4877318, 4877318, 4877318, 2574664, 4877318, 4877318, 4877318, 2574664, 5227749, 6044935, 4160066, 4160066, 2780607, 2284637]⟩,
⟨51492,116563667521,24081311635,0,0,0,0,[123016681, 123016681, 123016681, 123016681, 123016681, 123016681, 104307212, 104307212, 167350261, 167350261, 139885939, 94951218, 94951218, 94951218, 139885939, 94951218, 94951218, 94951218, 139885939, 88834728, 62173062, 95598515, 95598515, 139238644, 166891143],[3185692, 3185692, 3185692, 3185692, 3185692, 3185692, 3783377, 3783377, 2283077, 2283077, 2778123, 4176278, 4176278, 4176278, 2778123, 4176278, 4176278, 4176278, 2778123, 4483261, 6487330, 4148903, 4148903, 2792344, 2290726]⟩,
⟨54930,116437893392,20083210472,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 167536772, 167536772, 128675134, 81845795, 81845795, 81845795, 146945235, 81845795, 81845795, 81845795, 149703387, 76573520, 66536480, 95305834, 95305834, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2279969, 2279969, 3027191, 4882361, 4882361, 4882361, 2623032, 4882361, 4882361, 4882361, 2577080, 5233237, 6050788, 4161281, 4161281, 2780778, 2284726]⟩,
⟨51440,117872258147,23087802066,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 85787894, 58568134, 97774828, 98643485, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2444738, 2444738, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 4452386, 4452386, 2956316, 4647801, 6897903, 4056863, 4020126, 2801899, 2295683]⟩,
⟨59598,116268211486,19962982411,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 166730322, 166730322, 128055748, 81451824, 81451824, 81451824, 149029285, 81451824, 81451824, 81451824, 149029285, 76204928, 66236872, 94910966, 94910966, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2293405, 2293405, 3044541, 4905803, 4905803, 4905803, 2588311, 4905803, 4905803, 4905803, 2588311, 5258745, 6077995, 4177981, 4177981, 2781572, 2285138]⟩,
⟨49350,116212531526,19289421583,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 83557103, 94424039, 94424039, 141818530, 168353770],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2368707, 2368707, 3141780, 5048443, 5048443, 5048443, 2585574, 5048443, 5048443, 5048443, 2585574, 5408205, 4780536, 4200831, 4200831, 2735664, 2266358]⟩,
⟨29424,140883910873,44502602023,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 161890167, 161890167, 161890167, 170456466, 161890167, 146945235, 161890167, 238503080, 151461659, 106003984, 122431982, 122431982, 144526643, 170508846],[2231326, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2623032, 2374044, 2374044, 2374044, 2231326, 2374044, 2623032, 2374044, 1545885, 2547787, 3724354, 3202071, 3202071, 2676168, 2230693]⟩,
⟨50208,116212531526,19289414260,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 96791665, 94424039, 94424039, 143415219, 168353770],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2368707, 2368707, 3141780, 5048443, 5048443, 5048443, 2585574, 5048443, 5048443, 5048443, 2585574, 5408205, 4098443, 4200831, 4200831, 2700585, 2266358]⟩,
⟨47855,120072155831,23052436041,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170456466, 170456466, 143976732, 91578614, 91578614, 91578614, 172416580, 91578614, 91578614, 91578614, 172416580, 85679378, 80404006, 98604178, 98604178, 141438123, 168395883],[2561585, 2561585, 2561585, 2561585, 2561585, 2561585, 2725712, 2725712, 2231326, 2231326, 2688249, 4344611, 4344611, 4344611, 2207641, 4344611, 4344611, 4344611, 2207641, 4654258, 4968150, 4021788, 4021788, 2744022, 2265656]⟩,
⟨67749,119111236503,24487592234,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 170456466, 191657289, 151373317, 96283327, 96283327, 96283327, 160203872, 96283327, 96283327, 96283327, 160203872, 90081027, 71203477, 100198553, 100198553, 140328122, 167636493],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 2231326, 1975149, 2549258, 4119941, 4119941, 4119941, 2402138, 4119941, 4119941, 4119941, 2402138, 4420285, 5642000, 3954360, 3954360, 2768408, 2278308]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 114964064486912022 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 114964064486912022 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 114964064486912022 ≤ 117440542132932709 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13546105444,0,200583871],
![0,0,0,0],
![641099344983,90756068503,4885442714,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,867638748],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8249405558,0,223300134],
![0,0,0,0],
![0,320984195133,56234404796,2250133906],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1141318067979,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131368892,24492699006,389893477]
  | some i => match i.val with
    | 1 => ![449053907347,132194097300,16817481156,402137066]
    | 3 => ![414342921272,132194106189,16817481156,437540770]
    | 4 => ![414342921272,132194106189,16817481156,437540770]
    | 5 => ![1842475977301,118816055784,18233869941,555917088]
    | 7 => ![2032392764441,116494077173,20113360344,430148812]
    | 9 => ![1852877126993,116583387259,24086243531,474669648]
    | 10 => ![2029779504400,116457573223,20087497085,431454357]
    | 12 => ![1706725617109,117892278167,24285513383,517045734]
    | 13 => ![2017632727974,116287888279,19967288359,449556041]
    | 15 => ![2591998654835,116232192961,19293566251,471556303]
    | 16 => ![4001620455544,153323088466,48783511987,274012940]
    | 17 => ![2164490393703,116232192961,19293566251,471556303]
    | 18 => ![3144169896502,121001746836,22920110614,373904028]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132171842946,16813670580,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,132171851833,16813670580,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4601712, 4601712, 2944815, 2395757]⟩,
⟨67524,132171851833,16813670580,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,118795974615,18229885760,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 155101276, 155101276, 119124161, 75770749, 75770749, 75770749, 139308715, 75770749, 75770749, 75770749, 139308715, 70889811, 61916512, 88135619, 88135623, 134149518, 161853213],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2487149, 2487149, 3294727, 5288792, 5288792, 5288792, 2790804, 5288792, 5288792, 5288792, 2790804, 5666980, 6513680, 4518587, 4518587, 2904150, 2374660]⟩,
⟨53724,116474373196,20109066671,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 167710280, 146945235, 128808396, 81930558, 81930558, 81930558, 149848420, 81930558, 81930558, 81930558, 149848420, 76652822, 66600940, 90223110, 90223114, 134714673, 162239855],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2277079, 2623032, 3023458, 4877318, 4877318, 4877318, 2574664, 4877318, 4877318, 4877318, 2574664, 5227749, 6044935, 4413105, 4413105, 2891734, 2368218]⟩,
⟨51492,116563668774,24081311635,0,0,0,0,[123016681, 123016681, 123016681, 123016681, 123016681, 123016681, 104307212, 104307212, 167350261, 167350261, 139885939, 94951218, 94951218, 94951218, 139885939, 94951218, 94951218, 94951218, 139885939, 88834728, 62173062, 90489406, 94635671, 134180470, 161874388],[3185692, 3185692, 3185692, 3185692, 3185692, 3185692, 3783377, 3783377, 2283077, 2283077, 2778123, 4176278, 4176278, 4176278, 2778123, 4176278, 4176278, 4176278, 2778123, 4483261, 6487330, 4399649, 4190137, 2903470, 2374307]⟩,
⟨54930,116437875177,20083210328,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134536064, 114124660, 114124660, 167536772, 167536772, 128675134, 81845795, 81845795, 81845795, 149703387, 81845795, 81845795, 81845795, 149703387, 76573520, 66536480, 90194384, 90194389, 134706896, 162234535],[2890702, 2890702, 2890702, 2890702, 2890702, 2895658, 3441874, 3441874, 2279969, 2279969, 3027191, 4882361, 4882361, 4882361, 2577080, 4882361, 4882361, 4882361, 2577080, 5233237, 6050788, 4414557, 4414557, 2891905, 2368307]⟩,
⟨51440,117872347061,24280541767,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 93558726, 94856994, 133745552, 161576846],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2444738, 2444738, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 6897903, 4244556, 4180263, 2913025, 2379264]⟩,
⟨59598,116268217796,19962982550,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 166730322, 166730322, 128055748, 81451824, 81451824, 81451824, 149029285, 81451824, 81451824, 81451824, 149029285, 76204928, 66236872, 89796359, 90060877, 134670750, 162209806],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2293405, 2293405, 3044541, 4905803, 4905803, 4905803, 2588311, 4905803, 4905803, 4905803, 2588311, 5258745, 6077995, 4434669, 4421303, 2892699, 2368719]⟩,
⟨49350,116212531526,19289421860,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 146945235, 79243779, 79243779, 79243779, 149193588, 74139118, 80404006, 89312590, 89312595, 136379949, 163337015],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2368707, 2368707, 3141780, 5048443, 5048443, 5048443, 2623032, 5048443, 5048443, 5048443, 2585574, 5408205, 4968150, 4459114, 4459114, 2855148, 2349939]⟩,
⟨29424,153297401830,48774662940,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 240820093, 240820093, 202924353, 223554802, 170456466, 250671240, 202924353, 175893620, 175893620, 146945235, 170456466, 170456466, 175893620, 170456466, 170456466, 164563050, 115173298, 122066147, 122066152, 140574705, 166248905],[1839006, 1839006, 1839006, 1839006, 1526796, 1526796, 1839006, 1669039, 2231326, 1445636, 1839006, 2165627, 2165627, 2623032, 2231326, 2231326, 2165627, 2231326, 2231326, 2329513, 3405396, 3212318, 3212318, 2762991, 2301426]⟩,
⟨50208,116212531526,19289414537,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 69859219, 89312590, 89312595, 135107769, 162508786],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2368707, 2368707, 3141780, 5048443, 5048443, 5048443, 2585574, 5048443, 5048443, 5048443, 2585574, 5408205, 5749057, 4459114, 4459114, 2883098, 2363737]⟩,
⟨47855,120981310615,22915379332,0,0,0,0,[153764882, 153764882, 153764882, 153764882, 153764882, 153764882, 141425706, 141425706, 186540030, 186540030, 143270420, 91129354, 91129354, 91129354, 146945235, 91129354, 91129354, 91129354, 129133695, 85259058, 94023690, 93340479, 93340484, 138023102, 164503265],[2509414, 2509414, 2509414, 2509414, 2509414, 2509414, 2744294, 2744294, 2036983, 2036983, 2703767, 4367312, 4367312, 4367312, 2623032, 4367312, 4367312, 4367312, 3014346, 4679268, 4221061, 4255584, 4255583, 2819049, 2330509]⟩,
⟨67749,119111236503,24487592471,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 191657289, 191657289, 151373317, 96283327, 96283327, 96283327, 160203872, 96283327, 96283327, 96283327, 160203872, 90081027, 71203477, 95087104, 95087108, 135269948, 162619738],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 1975149, 1975149, 2549258, 4119941, 4119941, 4119941, 2402138, 4119941, 4119941, 4119941, 2402138, 4420285, 5642000, 4170531, 4170531, 2879535, 2361889]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 113078615691613042 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 113078615691613042 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 113078615691613042 ≤ 115555093337633729 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13546105444,0,200583871],
![0,0,0,0],
![0,43236604608,2303828680,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855813754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10587448550,0,264360139],
![0,0,0,0],
![214209976015,365518025769,50121376282,2532008706],
![2839102611739,0,0,0],
![40157676518659,0,0,0],
![0,1141965658246,75343601830,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131368892,24492699021,389893477]
  | some i => match i.val with
    | 1 => ![449053924003,131020657949,17083001476,402137066]
    | 3 => ![414342916038,132194106189,16817480783,437541042]
    | 4 => ![414342916038,132194106189,16817480783,437540873]
    | 5 => ![1842475970507,118143502913,18233869972,586964445]
    | 7 => ![2032392774093,116494077173,20113360359,430148001]
    | 9 => ![1842912973232,116625932345,24231873760,477430674]
    | 10 => ![2029779504400,116457573223,20087497171,430716691]
    | 12 => ![1706725617109,117892278167,24678348061,517045734]
    | 13 => ![2017632727974,116287900398,19967288498,440285820]
    | 15 => ![3284990087206,118189897802,18202212449,589838136]
    | 16 => ![3629876735458,167259873073,49706123821,274012940]
    | 17 => ![3256389519287,116765543022,19293566390,493919775]
    | 18 => ![3138829459005,120092444341,23057189833,381677325]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130998594213,17079147767,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 76006260, 77200523, 132401847, 160657571],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6347139, 6347139, 6347139, 5647273, 6347139, 6347139, 6347139, 5647273, 6796757, 11067780, 5272494, 5189845, 2942546, 2394579]⟩,
⟨67524,132171851833,16813670207,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 75397687, 76905618, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6905357, 11334972, 5314610, 5210254, 2944815, 2395757]⟩,
⟨67524,132171851833,16813670207,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75397687, 76905618, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 5314610, 5210254, 2944815, 2395757]⟩,
⟨52162,118123530997,18229885791,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 78478752, 78478757, 134149518, 161853213],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 5980561, 5980561, 5980561, 3805009, 5980561, 5980561, 5980561, 3805009, 6405074, 7893490, 5101386, 5101386, 2904150, 2374660]⟩,
⟨53724,116474373196,20109066686,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 80566243, 80566248, 134714673, 162239855],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5461521, 5461521, 5461521, 3436829, 5461521, 5461521, 5461521, 3436829, 5850969, 7216670, 4958496, 4958496, 2891734, 2368218]⟩,
⟨51492,116606206949,24226918208,0,0,0,0,[122355138, 122355138, 122355138, 122355138, 122355138, 122355138, 103754237, 103754237, 124124689, 124124689, 103754237, 86967597, 86967597, 86967597, 103754237, 86967597, 86967597, 86967597, 103754237, 81365387, 51397768, 85140547, 85140551, 134150818, 161854103],[3204223, 3204223, 3204223, 3204223, 3204223, 3204223, 3803984, 3803984, 3154656, 3154656, 3803984, 4577607, 4577607, 4577607, 3803984, 4577607, 4577607, 4577607, 3803984, 4910946, 7891791, 4686319, 4686319, 2904122, 2374645]⟩,
⟨54930,116437875177,20083210414,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 80537518, 80537522, 134706896, 162234535],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5468272, 5468272, 5468272, 3441874, 5468272, 5468272, 5468272, 3441874, 5858170, 7224967, 4960205, 4960205, 2891905, 2368307]⟩,
⟨51440,117872347061,24673312632,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 83922980, 85636436, 133745552, 161576846],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4503668, 4503668, 4503668, 4123621, 4503668, 4503668, 4503668, 4123621, 4829488, 8453916, 4758766, 4656813, 2913025, 2379264]⟩,
⟨59598,116268229913,19962982689,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 80404006, 80404010, 134670750, 162209806],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5499648, 5499648, 5499648, 3465322, 5499648, 5499648, 5499648, 3465322, 5891641, 7263528, 4968150, 4968149, 2892699, 2368719]⟩,
⟨49350,118169918349,18198245342,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 86967597, 78443591, 78443596, 138442155, 162124883],[3210985, 3210985, 3210985, 3210985, 3210985, 3210985, 3504842, 3504842, 2829014, 2829014, 3736353, 5989982, 5989982, 5989982, 3087280, 5989982, 5989982, 5989982, 3087280, 6415044, 4577607, 5103819, 5103819, 2809842, 2370133]⟩,
⟨29424,167231922486,49697124901,0,0,0,0,[240995689, 202924353, 202924353, 240995689, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 95474463, 113433997, 113434001, 139468469, 165492091],[1525349, 1839006, 1839006, 1525349, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 4154149, 3465899, 3465898, 2787294, 2314034]⟩,
⟨50208,116745794947,19289414676,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 119048544, 119048544, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 86262144, 79655724, 79655728, 138357045, 163337015],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3296845, 3296845, 2668160, 2668160, 3540745, 5675497, 5675497, 5675497, 2923604, 5675497, 5675497, 5675497, 2923604, 6079233, 4619583, 5019934, 5019934, 2811712, 2349939]⟩,
⟨47855,120072155831,23052436283,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170140289, 146945235, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 83362439, 83835862, 83835867, 138007209, 164492393],[2561585, 2561585, 2561585, 2561585, 2561585, 2561585, 2725712, 2725712, 2236594, 2623032, 2980490, 4806681, 4806681, 4806681, 2464062, 4806681, 4806681, 4806681, 2464062, 5150885, 4792119, 4763950, 4763949, 2819398, 2330690]⟩,
⟨67749,119111236503,24487592486,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 85430237, 85430242, 135269948, 162619738],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 2587245, 2587245, 3140637, 4534413, 4534413, 4534413, 3140637, 4534413, 4534413, 4534413, 3140637, 4863359, 6655015, 4669082, 4669082, 2879535, 2361889]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 110855384304434282 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 110855384304434282 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 110855384304434282 ≤ 113331861950454969 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13546105444,0,200583871],
![0,0,0,0],
![0,43616392882,2303828680,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855813754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10587448551,0,264360139],
![0,0,0,0],
![214209976015,414954627112,56704695069,2147568282],
![4114136015293,0,0,0],
![40582411272222,0,0,0],
![0,1067396801884,73277161379,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131368892,24492698728,389893477]
  | some i => match i.val with
    | 1 => ![449053932334,131020657949,17083001476,402137796]
    | 3 => ![414342916038,132194106189,16817481025,437540770]
    | 4 => ![414342916038,132194106189,16817481025,437541042]
    | 5 => ![1842475970507,117763714639,18233870199,586964445]
    | 7 => ![2032392774093,116494077173,20113360061,430148001]
    | 9 => ![1842912973232,116625932345,24231873490,477430674]
    | 10 => ![2029779504400,116457573223,20087497019,430716613]
    | 12 => ![1706725617109,117892189239,24678348061,517045734]
    | 13 => ![2017632727974,116287864060,19967288228,440285820]
    | 15 => ![3768048034122,117810109527,18202212691,589838136]
    | 16 => ![3972961282894,166880084799,49706123554,274012940]
    | 17 => ![3256389519287,116385710990,19293566120,493919775]
    | 18 => ![3018888052554,120092444341,23057189514,381677325]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130998594213,17079147767,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 82421319, 84512392, 137460021, 165674326],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6347139, 6347139, 6347139, 5647273, 6347139, 6347139, 6347139, 5647273, 6796757, 11067780, 4848117, 4723695, 2831419, 2310998]⟩,
⟨67524,132171851833,16813670449,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81911366, 84217487, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4878460, 4741243, 2833689, 2312176]⟩,
⟨67524,132171851833,16813670449,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 81911366, 84217487, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6905357, 11334972, 4878460, 4741243, 2833689, 2312176]⟩,
⟨52162,117743804417,18229886017,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 85790626, 85790626, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 5980561, 5980561, 5980561, 3805009, 5980561, 5980561, 5980561, 3805009, 6405074, 7893490, 4647639, 4647639, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066388,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 87878116, 87878116, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5461521, 5461521, 5461521, 3436829, 5461521, 5461521, 5461521, 3436829, 5850969, 7216670, 4531599, 4531599, 2780607, 2284637]⟩,
⟨51492,116606206949,24226917937,0,0,0,0,[122355138, 122355138, 122355138, 122355138, 122355138, 122355138, 103754237, 103754237, 124124689, 124124689, 103754237, 86967597, 86967597, 86967597, 103754237, 86967597, 86967597, 86967597, 103754237, 81365387, 51397768, 91055901, 92452420, 139208992, 166870858],[3204223, 3204223, 3204223, 3204223, 3204223, 3204223, 3803984, 3803984, 3154656, 3154656, 3803984, 4577607, 4577607, 4577607, 3803984, 4577607, 4577607, 4577607, 3803984, 4910946, 7891791, 4371024, 4300458, 2792995, 2291064]⟩,
⟨54930,116437875177,20083210262,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 87849391, 87849391, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5468272, 5468272, 5468272, 3441874, 5468272, 5468272, 5468272, 3441874, 5858170, 7224967, 4533050, 4533050, 2780778, 2284726]⟩,
⟨51440,117872258147,24673312632,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 89055120, 92948305, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4503668, 4503668, 4503668, 4123621, 4503668, 4503668, 4503668, 4123621, 4829488, 8453916, 4472124, 4275400, 2801899, 2295683]⟩,
⟨59598,116268193582,19962982419,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 87715879, 87715879, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5499648, 5499648, 5499648, 3465322, 5499648, 5499648, 5499648, 3465322, 5891641, 7263528, 4539796, 4539796, 2781572, 2285138]⟩,
⟨49350,117790191769,18198245585,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 98882554, 85755465, 85755465, 144937814, 167141638],[3210985, 3210985, 3210985, 3210985, 3210985, 3210985, 3504842, 3504842, 2829014, 2829014, 3736353, 5989982, 5989982, 5989982, 3087280, 5989982, 5989982, 5989982, 3087280, 6415044, 4010015, 4649731, 4649731, 2667134, 2286552]⟩,
⟨29424,166852195907,49697124634,0,0,0,0,[250671240, 202924353, 250671240, 250671240, 202924353, 202924353, 221964324, 202924353, 202924353, 170456466, 221964324, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 120745870, 120745870, 145547595, 171207314],[1445636, 1839006, 1445636, 1445636, 1839006, 1839006, 1682142, 1839006, 1839006, 2231326, 1682142, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 3796259, 3249301, 3249301, 2653738, 2222253]⟩,
⟨50208,116366024617,19289414406,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116884996, 116884996, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 86262144, 86967597, 86967597, 143415219, 168353770],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3357449, 3357449, 2668160, 2668160, 3540745, 5675497, 5675497, 5675497, 2923604, 5675497, 5675497, 5675497, 2923604, 6079233, 4619583, 4577607, 4577607, 2700585, 2266358]⟩,
⟨47855,120072155831,23052435965,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 146945235, 146945235, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 80404006, 91147735, 91147735, 142708462, 169264965],[2561585, 2561585, 2561585, 2561585, 2561585, 2561585, 2725712, 2725712, 2623032, 2623032, 2980490, 4806681, 4806681, 4806681, 2464062, 4806681, 4806681, 4806681, 2464062, 5150885, 4968150, 4366384, 4366384, 2716113, 2251177]⟩,
⟨67749,119111236503,24487592193,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 92742110, 92742110, 140328122, 167636493],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 2587245, 2587245, 3140637, 4534413, 4534413, 4534413, 3140637, 4534413, 4534413, 4534413, 3140637, 4863359, 6655015, 4285819, 4285819, 2768408, 2278308]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 112649959931689070 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 112649959931689070 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 112649959931689070 ≤ 115126437577709757 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13546105444,0,200583871],
![0,0,0,0],
![0,43769923392,2303828680,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855813754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10587448550,0,264360139],
![0,0,0,0],
![214209976015,470727913007,62870955975,1836109369],
![5710531844713,0,0,0],
![40462426020393,0,0,0],
![0,990987270755,71033623189,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131368892,24492698749,389893477]
  | some i => match i.val with
    | 1 => ![449053924003,131020657949,17083001654,402137471]
    | 3 => ![414342949279,132194106189,16817480768,437540770]
    | 4 => ![414342949279,132194106189,16817480768,437541042]
    | 5 => ![1842475970507,117610184129,18233869972,586964445]
    | 7 => ![2032392774093,116494077173,20113360087,430148001]
    | 9 => ![1806313213872,117444151889,24766794238,487572524]
    | 10 => ![2029779504400,116457573223,20087497287,430716288]
    | 12 => ![1706725617109,117988429121,24678348183,517045734]
    | 13 => ![2017632727974,116288012134,19967288118,440285820]
    | 15 => ![3284990087206,117656579018,18202212434,589838136]
    | 16 => ![3629876735458,166726554289,49706123938,274012940]
    | 17 => ![3018888052554,116232231826,19293566076,493919775]
    | 18 => ![3138829459005,120092444341,23057189560,381677325]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130998594213,17079147946,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 88462847, 91361050, 141853527, 170031171],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6347139, 6347139, 6347139, 5647273, 6347139, 6347139, 6347139, 5647273, 6796757, 11067780, 4502052, 4355605, 2734895, 2238412]⟩,
⟨67524,132171851833,16813670192,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88036760, 91066144, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4523582, 4370507, 2737165, 2239589]⟩,
⟨67524,132171851833,16813670192,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 88036760, 91066144, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6905357, 11334972, 4523582, 4370507, 2737165, 2239589]⟩,
⟨52162,117590298847,18229885791,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 92639283, 92639283, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 5980561, 5980561, 5980561, 3805009, 5980561, 5980561, 5980561, 3805009, 6405074, 7893490, 4291015, 4291015, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066414,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 94726774, 94726774, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5461521, 5461521, 5461521, 3436829, 5461521, 5461521, 5461521, 3436829, 5850969, 7216670, 4185770, 4185770, 2684083, 2217346]⟩,
⟨51492,117424293578,24761751791,0,0,0,0,[119925192, 119925192, 119925192, 119925192, 119925192, 119925192, 101723076, 101723076, 121694743, 121694743, 101723076, 88720737, 88720737, 88720737, 101723076, 88720737, 88720737, 88720737, 101723076, 83005595, 50495008, 95228145, 99895197, 143493585, 171153191],[3272289, 3272289, 3272289, 3272289, 3272289, 3272289, 3889885, 3889885, 3222722, 3222722, 3889885, 4489021, 4489021, 4489021, 3889885, 4489021, 4489021, 4489021, 3889885, 4813352, 8034095, 4164566, 3967189, 2698864, 2222907]⟩,
⟨54930,116437875177,20083210530,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 94698049, 94698049, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5468272, 5468272, 5468272, 3441874, 5468272, 5468272, 5468272, 3441874, 5858170, 7224967, 4186985, 4186985, 2684254, 2217410]⟩,
⟨51440,117968482396,24673312754,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 94005679, 99796963, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4503668, 4503668, 4503668, 4123621, 4503668, 4503668, 4503668, 4123621, 4829488, 8453916, 4221971, 3971343, 2705374, 2225357]⟩,
⟨59598,116268341632,19962982309,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 94564536, 94564536, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5499648, 5499648, 5499648, 3465322, 5499648, 5499648, 5499648, 3465322, 5891641, 7263528, 4193732, 4193732, 2685048, 2217709]⟩,
⟨49350,117636686199,18198245327,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 86967597, 92604122, 92604122, 147893835, 171498483],[3210985, 3210985, 3210985, 3210985, 3210985, 3210985, 3504842, 3504842, 2829014, 2829014, 3736353, 5989982, 5989982, 5989982, 3087280, 5989982, 5989982, 5989982, 3087280, 6415044, 4577607, 4292792, 4292792, 2607228, 2218735]⟩,
⟨29424,166698690337,49697125017,0,0,0,0,[240995689, 202924353, 202924353, 240995689, 202924353, 202924353, 202924353, 146945235, 242765240, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95474463, 117612925, 127594528, 148920149, 174865691],[1525349, 1839006, 1839006, 1525349, 1839006, 1839006, 1839006, 2623032, 1510771, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4154149, 3337059, 3057461, 2590129, 2178048]⟩,
⟨50208,116212570384,19289414362,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 80404006, 93816254, 93816254, 147101968, 172710615],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2668160, 2668160, 3540745, 5675497, 5675497, 5675497, 2923604, 5675497, 5675497, 5675497, 2923604, 6079233, 4968150, 4231543, 4231543, 2620421, 2204089]⟩,
⟨47855,120072155831,23052436011,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170140289, 170140289, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 83362439, 97996393, 97996393, 147458889, 173865993],[2561585, 2561585, 2561585, 2561585, 2561585, 2561585, 2725712, 2725712, 2236594, 2236594, 2980490, 4806681, 4806681, 4806681, 2464062, 4806681, 4806681, 4806681, 2464062, 5150885, 4792119, 4047493, 4047493, 2614474, 2190128]⟩,
⟨67749,119111236503,24487592214,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 99590768, 99590768, 144721628, 171993338],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 2587245, 2587245, 3140637, 4534413, 4534413, 4534413, 3140637, 4534413, 4534413, 4534413, 3140637, 4863359, 6655015, 3980064, 3980064, 2671884, 2212756]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 114186870576457387 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 114186870576457387 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 114186870576457387 ≤ 116663348222478074 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![641099344983,91250126340,4682819554,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,905060170],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8358551693,0,225413792],
![0,0,0,0],
![0,368692395893,61285882711,1989086887],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1068254196501,66114359704,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226062689,117022672971,20487773070,421925588]
  | some i => match i.val with
    | 1 => ![449053907347,131298626201,17020104179,402137066]
    | 3 => ![414342921272,131298635088,17020104179,437540770]
    | 4 => ![414342921272,131298635088,17020104179,437540770]
    | 5 => ![1842475977301,117920590773,18233869987,532512392]
    | 7 => ![2032392764441,116494077173,20113360133,430148001]
    | 9 => ![1845116530814,115710008229,24199667768,476819978]
    | 10 => ![2029779504400,116457573223,20087497061,430716066]
    | 12 => ![1706725617109,116996718140,24488136468,517045734]
    | 13 => ![2017632727974,116287857945,19967288388,433355907]
    | 15 => ![2904606603339,115336731537,19293566280,448151805]
    | 16 => ![3857282623332,157432692063,47327142288,274012940]
    | 17 => ![2497025768348,115336731537,19293566280,448151805]
    | 18 => ![2478231279293,116410769331,20054354466,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260688,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 92172986, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4366723, 4314577, 2831419, 2312176]⟩,
⟨67524,131276526197,17016260688,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92172986, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4392491, 4314577, 2833689, 2312176]⟩,
⟨67524,131276526197,17016260688,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92172986, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4392491, 4314577, 2833689, 2312176]⟩,
⟨52162,117900655067,18229885806,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153741931, 153741931, 118080127, 75106676, 75106676, 75106676, 139308715, 75106676, 75106676, 75106676, 139308715, 70268515, 61916512, 93521077, 93521077, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2509796, 2509796, 3323972, 5334749, 5334749, 5334749, 2790804, 5334749, 5334749, 5334749, 2790804, 5716460, 6513680, 4246458, 4246458, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066460,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166350935, 166350935, 127764362, 81266484, 81266484, 81266484, 129133695, 81266484, 81266484, 81266484, 149848420, 76031527, 66600940, 95608568, 95608568, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2299726, 2299726, 3052703, 4916831, 4916831, 4916831, 3014346, 4916831, 4916831, 4916831, 2574664, 5270745, 6044935, 4148478, 4148478, 2780607, 2284637]⟩,
⟨51492,115690431620,24194717447,0,0,0,0,[122501437, 122501437, 122501437, 122501437, 122501437, 122501437, 103876526, 103876526, 166835017, 166835017, 139455253, 94658879, 94658879, 94658879, 139455253, 94658879, 94658879, 94658879, 139455253, 88561221, 61981641, 95566515, 95566515, 139215550, 166875344],[3200125, 3200125, 3200125, 3200125, 3200125, 3200125, 3798812, 3798812, 2291661, 2291661, 2787585, 4188964, 4188964, 4188964, 2787585, 4188964, 4188964, 4188964, 2787585, 4497081, 6506990, 4150256, 4150256, 2792851, 2290989]⟩,
⟨54930,116437875177,20083210304,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 166177427, 166177427, 127631101, 81181721, 81181721, 81181721, 149703387, 81181721, 81181721, 81181721, 149703387, 75952224, 66536480, 95579843, 95579843, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2302617, 2302617, 3056436, 4921875, 4921875, 4921875, 2577080, 4921875, 4921875, 4921875, 2577080, 5276233, 6050788, 4149693, 4149693, 2780778, 2284726]⟩,
⟨51440,116976932512,24483131937,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 97774828, 98560112, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2444738, 2444738, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 6897903, 4056863, 4023652, 2801899, 2295683]⟩,
⟨59598,116268187467,19962982579,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165370977, 165370977, 127011714, 80787751, 80787751, 80787751, 149029285, 80787751, 80787751, 80787751, 149029285, 75583632, 66236872, 95446331, 95446331, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2316052, 2316052, 3073786, 4945316, 4945316, 4945316, 2588311, 4945316, 4945316, 4945316, 2588311, 5301742, 6077995, 4155339, 4155339, 2781572, 2285138]⟩,
⟨49350,115317215564,19289421890,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 88114693, 94698049, 94698049, 142368383, 168128723],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2391354, 2391354, 3171025, 5094400, 5094400, 5094400, 2606403, 5094400, 5094400, 5094400, 2606403, 5457685, 4519644, 4186985, 4186985, 2723584, 2270107]⟩,
⟨29424,157406337845,47318529819,0,0,0,0,[250671240, 202924353, 250671240, 250671240, 250671240, 202924353, 202924353, 146945235, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 146945235, 170456466, 170456466, 170456466, 250671240, 159476141, 111613107, 125834062, 125834062, 145203358, 170971810],[1445636, 1839006, 1445636, 1445636, 1445636, 1839006, 1839006, 2623032, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2623032, 2231326, 2231326, 2231326, 1445636, 2414262, 3529239, 3106774, 3106774, 2661300, 2225099]⟩,
⟨50208,115317215564,19289414566,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 146945235, 78579705, 78579705, 78579705, 147943326, 73517822, 78061434, 94698049, 94698049, 141155503, 168128723],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2391354, 2391354, 3171025, 5094400, 5094400, 5094400, 2623032, 5094400, 5094400, 5094400, 2606403, 5457685, 5130266, 4186985, 4186985, 2750231, 2270107]⟩,
⟨47855,116391078887,20050088710,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 165955082, 165955082, 127460331, 81073100, 81073100, 81073100, 152637681, 81073100, 81073100, 81073100, 152637681, 75850600, 77597854, 95543032, 95543032, 141099574, 168164270],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2306321, 2306321, 3061220, 4928338, 4928338, 4928338, 2528194, 4928338, 4928338, 4928338, 2528194, 5283266, 5162348, 4151249, 4151249, 2751459, 2269515]⟩,
⟨60285,117002883127,20483356308,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 168862773, 168862773, 129693558, 82493579, 82493579, 82493579, 151948033, 82493579, 82493579, 82493579, 151948033, 77179575, 67534125, 96024417, 96024417, 139885431, 167333633],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2257878, 2257878, 3002046, 4843817, 4843817, 4843817, 2539683, 4843817, 4843817, 4843817, 2539683, 5191295, 5960194, 4130891, 4130891, 2778134, 2283354]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 111265231918750679 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 111265231918750679 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 111265231918750679 ≤ 113658148286968138 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14604742623,0,200583871],
![0,0,0,0],
![641099344983,91176983805,4645899069,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907614223],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8378439488,0,225798927],
![0,0,0,0],
![0,320007049395,56234404796,2243163589],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1141745264485,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481878474,115349653363,19302738363,447950012]
  | some i => match i.val with
    | 1 => ![449053907347,131135460122,17057024801,402137066]
    | 3 => ![414342921272,131135469010,17057024801,437540770]
    | 4 => ![414342921272,131135469010,17057024801,437540770]
    | 5 => ![1842475977301,117920590475,18233870017,532512612]
    | 7 => ![2032392764441,116494077173,20113360379,430148001]
    | 9 => ![1843702458383,115559952916,24220335173,477211855]
    | 10 => ![2029779504400,116457573223,20087497191,430716066]
    | 12 => ![1706725617109,116833640989,24525057027,517045734]
    | 13 => ![2017632727974,116287857945,19967288163,433355907]
    | 15 => ![2455378272345,115336756995,19293566410,448152270]
    | 16 => ![3452300678200,140744496323,42709273950,274012940]
    | 17 => ![1993959555187,115336756995,19293566410,448152270]
    | 18 => ![2057753676950,116410769331,20054354482,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131113377738,17053175312,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,131113386624,17053175312,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4601712, 4601712, 2944815, 2395757]⟩,
⟨67524,131113386624,17053175312,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,117900654769,18229885836,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153494241, 153494241, 117889891, 74985673, 74985673, 74985673, 139308715, 74985673, 74985673, 74985673, 139308715, 70155308, 61916512, 87869565, 87869570, 134149518, 161853213],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2513923, 2513923, 3329301, 5343123, 5343123, 5343123, 2790804, 5343123, 5343123, 5343123, 2790804, 5725476, 6513680, 4532031, 4532030, 2904150, 2374660]⟩,
⟨53724,116474373196,20109066706,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166103245, 166103245, 127574126, 81145482, 81145482, 81145482, 149848420, 81145482, 81145482, 81145482, 149848420, 75918319, 66600940, 89957056, 89957061, 134714673, 162239855],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2303852, 2303852, 3058032, 4924031, 4924031, 4924031, 2574664, 4924031, 4924031, 4924031, 2574664, 5278580, 6044935, 4426549, 4426549, 2891734, 2368218]⟩,
⟨51492,115540400683,24215381495,0,0,0,0,[122407553, 122407553, 122407553, 122407553, 122407553, 122407553, 103798050, 103798050, 166741133, 166741133, 139376777, 94605611, 94605611, 94605611, 139376777, 94605611, 94605611, 94605611, 139376777, 88511384, 61946762, 89570100, 94518549, 134153168, 161855710],[3202755, 3202755, 3202755, 3202755, 3202755, 3202755, 3802131, 3802131, 2293225, 2293225, 2789309, 4191656, 4191656, 4191656, 2789309, 4191656, 4191656, 4191656, 2789309, 4499599, 6510573, 4446102, 4196055, 2904070, 2374618]⟩,
⟨54930,116437875177,20083210434,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165929737, 165929737, 127440865, 81060719, 81060719, 81060719, 149703387, 81060719, 81060719, 81060719, 149703387, 75839016, 66536480, 89928331, 89928335, 134706896, 162234535],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2306743, 2306743, 3061765, 4929074, 4929074, 4929074, 2577080, 4929074, 4929074, 4929074, 2577080, 5284068, 6050788, 4428001, 4428000, 2891905, 2368307]⟩,
⟨51440,116813881853,24520046499,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 92556803, 94856994, 133745552, 161576846],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2444738, 2444738, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 6897903, 4295183, 4180263, 2913025, 2379264]⟩,
⟨59598,116268187467,19962982354,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165123287, 165123287, 126821478, 80666748, 80666748, 80666748, 149029285, 80666748, 80666748, 80666748, 149029285, 75470424, 66236872, 89794818, 89794823, 134670750, 162209806],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2320179, 2320179, 3079115, 4952516, 4952516, 4952516, 2588311, 4952516, 4952516, 4952516, 2588311, 5309576, 6077995, 4434747, 4434747, 2892699, 2368719]⟩,
⟨49350,115317241018,19289422020,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 160603463, 160603463, 123350067, 78458703, 78458703, 78458703, 147715513, 78458703, 78458703, 78458703, 147715513, 73404615, 77034170, 89046537, 89046541, 135973394, 163070962],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3354440, 3354440, 2395481, 2395481, 3176354, 5102773, 5102773, 5102773, 2610199, 5102773, 5102773, 5102773, 2610199, 5466701, 5201358, 4472558, 4472558, 2864080, 2354371]⟩,
⟨29424,140720853006,42701411627,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 193069517, 193069517, 202924353, 170456466, 202924353, 155200941, 155200941, 146945235, 170456466, 155200941, 155200941, 155200941, 202924353, 145203334, 101623949, 115053628, 115053633, 138940038, 165130573],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1958085, 1958085, 1839006, 2231326, 1839006, 2485489, 2485489, 2623032, 2231326, 2485489, 2485489, 2485489, 1839006, 2661301, 3894077, 3409559, 3409559, 2798904, 2320058]⟩,
⟨50208,115317241018,19289414696,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 112136786, 112136786, 160603463, 160603463, 123350067, 78458703, 78458703, 78458703, 147715513, 78458703, 78458703, 78458703, 147715513, 73404615, 65652958, 89046537, 89046541, 134600303, 162161611],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3511023, 3511023, 2395481, 2395481, 3176354, 5102773, 5102773, 5102773, 2610199, 5102773, 5102773, 5102773, 2610199, 5466701, 6131019, 4472558, 4472558, 2894247, 2369522]⟩,
⟨47855,116391078887,20050088726,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 165707392, 165707392, 127270095, 80952098, 80952098, 80952098, 146945235, 80952098, 80952098, 80952098, 151255859, 75737392, 67226485, 89891520, 89891525, 134790142, 162291486],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3391283, 3391283, 2310447, 2310447, 3066548, 4935537, 4935537, 4935537, 2623032, 4935537, 4935537, 4935537, 2551215, 5291101, 5988130, 4429861, 4429860, 2890076, 2367358]⟩,
⟨54277,115330135291,19298545652,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 160664997, 160664997, 123397328, 78488764, 78488764, 78488764, 145302658, 78488764, 78488764, 78488764, 145302658, 73432739, 64580552, 89056724, 89056728, 134470922, 162073097],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2394456, 2394456, 3175030, 5100693, 5100693, 5100693, 2659119, 5100693, 5100693, 5100693, 2659119, 5464461, 6240060, 4472043, 4472043, 2897089, 2370996]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 107324293107514183 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 107324293107514183 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 107324293107514183 ≤ 109649948468625293 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14619354095,0,200583871],
![0,0,0,0],
![641099344983,93350842019,4642592851,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907842937],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8380220434,0,238632302],
![0,0,0,0],
![0,366392233923,61326109413,1973085609],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1068419180901,66074133002,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1823403170690,116388857553,18045118520,535806083]
  | some i => match i.val with
    | 1 => ![449053907347,131120848650,17060330691,402137066]
    | 3 => ![414342921272,131120857538,17060330691,437540770]
    | 4 => ![414342921272,131120857538,17060330691,437540770]
    | 5 => ![1842475977301,115740180717,18233869942,521458354]
    | 7 => ![2032392764441,116494077173,20113360041,430148001]
    | 9 => ![1843575769859,115546504851,24222185916,477247033]
    | 10 => ![2029779504400,116457573223,20087497077,430716066]
    | 12 => ![1706725617109,116831733740,24528363170,517045734]
    | 13 => ![2017632727974,116287857945,19967288388,433355907]
    | 15 => ![2334141624157,115474835778,18342695329,513930091]
    | 16 => ![3275574459008,137513923576,40681319304,332468804]
    | 17 => ![1949555050491,115336731537,19293566280,448151805]
    | 18 => ![1884704514215,115453034994,19967845161,465850103]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131098768639,17056480666,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 92217664, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4366723, 4312320, 2831419, 2312176]⟩,
⟨67524,131098777525,17056480666,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92217664, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4392491, 4312320, 2833689, 2312176]⟩,
⟨67524,131098777525,17056480666,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92217664, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4392491, 4312320, 2833689, 2312176]⟩,
⟨52162,115720599207,18229885761,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153472061, 153472061, 117872856, 74974837, 74974837, 74974837, 139308715, 74974837, 74974837, 74974837, 139308715, 70145170, 61916512, 93521077, 93521077, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2514293, 2514293, 3329778, 5343873, 5343873, 5343873, 2790804, 5343873, 5343873, 5343873, 2790804, 5726283, 6513680, 4246458, 4246458, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066368,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166081065, 166081065, 127557091, 81134646, 81134646, 81134646, 149848420, 81134646, 81134646, 81134646, 149848420, 75908181, 66600940, 95608568, 95608568, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2304222, 2304222, 3058509, 4924676, 4924676, 4924676, 2574664, 4924676, 4924676, 4924676, 2574664, 5279281, 6044935, 4148478, 4148478, 2780607, 2284637]⟩,
⟨51492,115526954803,24217231937,0,0,0,0,[122399145, 122399145, 122399145, 122399145, 122399145, 122399145, 103791022, 103791022, 166732726, 166732726, 139369749, 94600841, 94600841, 94600841, 139369749, 94600841, 94600841, 94600841, 139369749, 88506922, 61943639, 95186201, 95186201, 139210965, 166872207],[3202990, 3202990, 3202990, 3202990, 3202990, 3202990, 3802428, 3802428, 2293365, 2293365, 2789463, 4191897, 4191897, 4191897, 2789463, 4191897, 4191897, 4191897, 2789463, 4499825, 6510894, 4166340, 4166340, 2792952, 2291041]⟩,
⟨54930,116437875177,20083210320,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165907557, 165907557, 127423830, 81049883, 81049883, 81049883, 149703387, 81049883, 81049883, 81049883, 149703387, 75828878, 66536480, 95579843, 95579843, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2307113, 2307113, 3062242, 4929719, 4929719, 4929719, 2577080, 4929719, 4929719, 4929719, 2577080, 5284769, 6050788, 4149693, 4149693, 2780778, 2284726]⟩,
⟨51440,116811974913,24523352105,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 97774828, 98176236, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2444738, 2444738, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 6897903, 4056863, 4039887, 2801899, 2295683]⟩,
⟨59598,116268187467,19962982579,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165101107, 165101107, 126804443, 80655912, 80655912, 80655912, 149029285, 80655912, 80655912, 80655912, 149029285, 75460286, 66236872, 95446331, 95446331, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2320548, 2320548, 3079592, 4953161, 4953161, 4953161, 2588311, 4953161, 4953161, 4953161, 2588311, 5310278, 6077995, 4155339, 4155339, 2781572, 2285138]⟩,
⟨49350,115455297372,18338705402,0,0,0,0,[123056209, 123056209, 123056209, 123056209, 123056209, 123056209, 113181309, 113181309, 154202141, 154202141, 118433588, 75331500, 75331500, 75331500, 141827877, 75331500, 75331500, 75331500, 141827877, 70478857, 74043781, 93641946, 93641946, 140670792, 167027942],[3184585, 3184585, 3184585, 3184585, 3184585, 3184585, 3474688, 3474688, 2502129, 2502129, 3314071, 5319190, 5319190, 5319190, 2735459, 5319190, 5319190, 5319190, 2735459, 5699709, 5415797, 4240350, 4240350, 2760880, 2288447]⟩,
⟨29424,137490805047,40673786411,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 183261834, 183261834, 250671240, 170456466, 218840561, 148543721, 148543721, 148543721, 218840561, 148543721, 148543721, 148543721, 202924353, 138974953, 97264871, 118452755, 118452755, 143472310, 169787540],[1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 2076595, 2076595, 1445636, 2231326, 1707878, 2596401, 2596401, 2596401, 1707878, 2596401, 2596401, 2596401, 1839006, 2798137, 4078430, 3313534, 3313534, 2699331, 2242471]⟩,
⟨50208,115317215564,19289414566,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 160581283, 160581283, 123333031, 78447867, 78447867, 78447867, 145251222, 78447867, 78447867, 78447867, 145251222, 73394477, 64557691, 94698049, 94698049, 139526338, 167087965],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3596744, 3596744, 2395850, 2395850, 3176831, 5103523, 5103523, 5103523, 2660249, 5103523, 5103523, 5103523, 2660249, 5467508, 6242408, 4186985, 4186985, 2786023, 2287447]⟩,
⟨47855,115433500129,19963593457,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 165104844, 165104844, 126807313, 80657738, 80657738, 80657738, 141652248, 80657738, 80657738, 80657738, 141652248, 75461994, 62958108, 94968679, 94968679, 139333356, 166955939],[3126502, 3126502, 3126502, 3126502, 3126502, 3126502, 3721935, 3721935, 2320486, 2320486, 3079512, 4953052, 4953052, 4953052, 2739317, 4953052, 4953052, 4953052, 2739317, 5310159, 6406699, 4175540, 4175540, 2790263, 2289646]⟩,
⟨47901,116369170669,18041163584,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 152205775, 152205775, 116900296, 74356225, 74356225, 74356225, 138250243, 74356225, 74356225, 74356225, 138250243, 69566407, 61446068, 93311437, 93311437, 139150935, 166697433],[3240506, 3240506, 3240506, 3240506, 3240506, 3240506, 3849774, 3849774, 2535389, 2535389, 3357021, 5390914, 5390914, 5390914, 2814058, 5390914, 5390914, 5390914, 2814058, 5775646, 6565959, 4257051, 4257051, 2794270, 2293953]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 107920123332080785 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 107920123332080785 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 107920123332080785 ≤ 110199743862762249 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14606560943,0,200583871],
![0,0,0,0],
![641099344983,91176168705,4645487627,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907642685],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8378661117,0,225803219],
![0,0,0,0],
![0,423520806924,68789484615,1670479598],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,993241948769,62533480515,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481878474,115349693342,19302738372,447950012]
  | some i => match i.val with
    | 1 => ![449053936078,131133641802,17057435915,402137789]
    | 3 => ![414342921272,131133650690,17057435915,437540770]
    | 4 => ![414342921272,131133650690,17057435915,437540770]
    | 5 => ![1842475977301,117920593674,18233869991,532512471]
    | 7 => ![2032392764441,116494077173,20113360000,430148001]
    | 9 => ![1843686664323,117355817099,24220565352,477216327]
    | 10 => ![2029779504400,116457573223,20087497200,430716066]
    | 12 => ![1706725617109,116831601589,24525468394,517045734]
    | 13 => ![2017632727974,116287857945,19967288196,433355907]
    | 15 => ![2455378272345,115336759696,19293566419,448152050]
    | 16 => ![3452283778410,137513923576,42709489657,332468804]
    | 17 => ![1993913873995,115336759696,19293566419,448152050]
    | 18 => ![2057753676950,116410769331,20054354402,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131111559713,17053586360,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 95998810, 100506986, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 4131974, 3941315, 2734895, 2239589]⟩,
⟨67524,131111568599,17053586360,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 95572722, 100506986, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4149994, 3941315, 2737165, 2239589]⟩,
⟨67524,131111568599,17053586360,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 95572722, 100506986, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 4149994, 3941315, 2737165, 2239589]⟩,
⟨52162,117900657968,18229885810,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153491481, 153491481, 117887771, 74984325, 74984325, 74984325, 139308715, 74984325, 74984325, 74984325, 139308715, 70154046, 61916512, 101813614, 101813614, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2513969, 2513969, 3329360, 5343216, 5343216, 5343216, 2790804, 5343216, 5343216, 5343216, 2790804, 5725577, 6513680, 3886056, 3886056, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066327,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166100485, 166100485, 127572006, 81144133, 81144133, 81144133, 149848420, 81144133, 81144133, 81144133, 149848420, 75917057, 66600940, 103901105, 103901105, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2303898, 2303898, 3058091, 4924111, 4924111, 4924111, 2574664, 4924111, 4924111, 4924111, 2574664, 5278667, 6044935, 3797772, 3797772, 2684083, 2217346]⟩,
⟨51492,117335973138,24215611637,0,0,0,0,[122406507, 122406507, 122406507, 122406507, 122406507, 122406507, 103797175, 103797175, 166740087, 166740087, 139375902, 94605017, 94605017, 94605017, 139375902, 94605017, 94605017, 94605017, 139375902, 88510829, 61946373, 103222879, 108462849, 143604801, 171229278],[3202784, 3202784, 3202784, 3202784, 3202784, 3202784, 3802168, 3802168, 2293242, 2293242, 2789328, 4191686, 4191686, 4191686, 2789328, 4191686, 4191686, 4191686, 2789328, 4499627, 6510613, 3826456, 3638822, 2696420, 2221988]⟩,
⟨54930,116437875177,20083210443,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165926977, 165926977, 127438745, 81059370, 81059370, 81059370, 149703387, 81059370, 81059370, 81059370, 149703387, 75837754, 66536480, 103872380, 103872380, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2306789, 2306789, 3061824, 4929155, 4929155, 4929155, 2577080, 4929155, 4929155, 4929155, 2577080, 5284155, 6050788, 3798987, 3798987, 2684254, 2217410]⟩,
⟨51440,116811842784,24520457799,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 101541641, 107358470, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2444738, 2444738, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 6897903, 3897558, 3677238, 2705374, 2225357]⟩,
⟨59598,116268187467,19962982387,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165120527, 165120527, 126819358, 80665400, 80665400, 80665400, 149029285, 80665400, 80665400, 80665400, 149029285, 75469162, 66236872, 103738867, 103738867, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2320225, 2320225, 3079174, 4952596, 4952596, 4952596, 2588311, 4952596, 4952596, 4952596, 2588311, 5309663, 6077995, 3804634, 3804634, 2685048, 2217709]⟩,
⟨49350,115317243719,19289422029,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 160600703, 160600703, 123347947, 78457354, 78457354, 78457354, 147712974, 78457354, 78457354, 78457354, 147712974, 73403353, 77034170, 102990586, 102990586, 145425074, 172444105],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3353872, 3353872, 2395527, 2395527, 3176413, 5102867, 5102867, 5102867, 2610241, 5102867, 5102867, 5102867, 2610241, 5466801, 5201358, 3836280, 3836280, 2656429, 2207309]⟩,
⟨29424,137490805047,42701627299,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 193068572, 193068572, 202924353, 202924353, 228647299, 155200299, 155200299, 155200299, 170456466, 155200299, 155200299, 155200299, 228647299, 145202734, 101623529, 122968880, 128997917, 148391668, 174504138],[2231326, 1839006, 1839006, 1839006, 2231326, 2231326, 1958096, 1958096, 1839006, 1839006, 1627083, 2485500, 2485500, 2485500, 2231326, 2485500, 2485500, 2485500, 1627083, 2661314, 3894095, 3187031, 3018150, 2598934, 2182417]⟩,
⟨50208,115317243719,19289414705,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 112134247, 112134247, 160600703, 160600703, 123347947, 78457354, 78457354, 78457354, 147712974, 78457354, 78457354, 78457354, 147712974, 73403353, 65651830, 102990586, 102990586, 144051847, 171535118],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3511111, 3511111, 2395527, 2395527, 3176413, 5102867, 5102867, 5102867, 2610241, 5102867, 5102867, 5102867, 2610241, 5466801, 6131122, 3836280, 3836280, 2686599, 2218292]⟩,
⟨47855,116391078887,20050088646,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 165704632, 165704632, 127267975, 80950749, 80950749, 80950749, 151255859, 80950749, 80950749, 80950749, 151255859, 75736130, 67226485, 103835569, 103835569, 144241822, 171665086],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3391283, 3391283, 2310493, 2310493, 3066608, 4935618, 4935618, 4935618, 2551215, 4935618, 4935618, 4935618, 2551215, 5291188, 5988130, 3800544, 3800544, 2682425, 2216722]⟩,
⟨54277,115330175264,19298545661,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 160662237, 146945235, 123395208, 78487415, 78487415, 78487415, 145302658, 78487415, 78487415, 78487415, 145302658, 73431477, 64580552, 103000773, 103000773, 143922602, 171446697],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2394502, 2623032, 3175089, 5100786, 5100786, 5100786, 2659119, 5100786, 5100786, 5100786, 2659119, 5464561, 6240060, 3835849, 3835849, 2689438, 2219361]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 110857844323125134 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 110857844323125134 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 110857844323125134 ≤ 113183499684236244 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![229140693853,69849918938,3457482398,9141577],
![0,0,0,0],
![0,0,0,0],
![0,0,0,981313146],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7165481292,0,237925183],
![0,0,0,0],
![78139656496,341911479521,54623615395,2297902032],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1142380857421,69485085839,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226059536,117022672971,20487773014,421925588]
  | some i => match i.val with
    | 1 => ![449053924003,131298626201,17020104092,402137231]
    | 3 => ![414342916038,131298635088,17020104092,437540770]
    | 4 => ![414342916038,131298635088,17020104092,437540770]
    | 5 => ![1842475970507,117624382227,18233870272,544342305]
    | 7 => ![2032392774093,116494077173,20113360286,430148001]
    | 9 => ![1881995660793,115635679721,23660665739,466600766]
    | 10 => ![2029779504400,116457573223,20087497083,430716066]
    | 12 => ![1706725617109,116996807068,24678347902,517045734]
    | 13 => ![2017632727974,116287857945,19967288301,433355907]
    | 15 => ![2904606603339,115336712929,19293566193,448151601]
    | 16 => ![3775610054419,158741063940,51415465241,274012940]
    | 17 => ![2497025768348,115336712929,19293566193,448151601]
    | 18 => ![2478231279293,116410769331,20054354775,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260601,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 80968007, 83412488, 132401847, 160586905],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3949347, 3949347, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4934591, 4789141, 2942546, 2395757]⟩,
⟨67524,131276526197,17016260601,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 80359434, 83412488, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4971234, 4789141, 2944815, 2395757]⟩,
⟨67524,131276526197,17016260601,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 80359434, 83412488, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4971234, 4789141, 2944815, 2395757]⟩,
⟨52162,117604494639,18229886090,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111766472, 71090792, 71090792, 71090792, 116446479, 71090792, 71090792, 71090792, 116446479, 66511323, 53682636, 84760575, 84760580, 134149518, 161853213],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2790801, 2790801, 3523904, 5650974, 5650974, 5650974, 3369733, 5650974, 5650974, 5650974, 3369733, 6053073, 7547527, 4708928, 4708928, 2904150, 2374660]⟩,
⟨53724,116474373196,20109066613,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 146945235, 121450707, 77250600, 77250600, 77250600, 126986184, 77250600, 77250600, 77250600, 126986184, 72274334, 58367065, 86848066, 86848070, 134714673, 162239855],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2540186, 2623032, 3229557, 5186380, 5186380, 5186380, 3074501, 5186380, 5186380, 5186380, 3074501, 5556716, 6921207, 4584720, 4584719, 2891734, 2368218]⟩,
⟨51492,115616115186,23655802977,0,0,0,0,[124949923, 124949923, 124949923, 124949923, 124949923, 124949923, 105923184, 105923184, 141932641, 141932641, 118639675, 88876479, 88876479, 88876479, 118639675, 88876479, 88876479, 88876479, 118639675, 83151307, 54657414, 87874311, 90787951, 134267121, 161933669],[3131540, 3131540, 3131540, 3131540, 3131540, 3131540, 3727165, 3727165, 2733157, 2733157, 3308298, 4481151, 4481151, 4481151, 3308298, 4481151, 4481151, 4481151, 3308298, 4804682, 7408326, 4531791, 4384564, 2901566, 2373319]⟩,
⟨54930,116437875177,20083210326,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121317446, 77165837, 77165837, 77165837, 126841151, 77165837, 77165837, 77165837, 126841151, 72195032, 58302604, 86819340, 86819345, 134706896, 162234535],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2543077, 2543077, 3233290, 5192246, 5192246, 5192246, 3078564, 5192246, 5192246, 5192246, 3078564, 5563032, 6929504, 4586429, 4586429, 2891905, 2368307]⟩,
⟨51440,116977021426,24673312473,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86271788, 50334258, 88884726, 91918259, 133745552, 161576846],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2988809, 2988809, 3623170, 4463866, 4463866, 4463866, 3623170, 4463866, 4463866, 4463866, 3623170, 4619009, 8059435, 4480734, 4327449, 2913025, 2379264]⟩,
⟨59598,116268187467,19962982492,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120698059, 76771867, 76771867, 76771867, 126167050, 76771867, 76771867, 76771867, 126167050, 71826440, 58002996, 86685828, 86685833, 134670750, 162209806],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2556513, 2556513, 3250640, 5219510, 5219510, 5219510, 3097446, 5219510, 5219510, 5219510, 3097446, 5592387, 6968065, 4594373, 4594373, 2892699, 2368719]⟩,
⟨49350,115317196960,19289421802,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 79880817, 85937546, 85937551, 137310209, 163111968],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2528310, 2528310, 3347879, 5374381, 5374381, 5374381, 2767213, 5374381, 5374381, 5374381, 2767213, 5758009, 5004357, 4638897, 4638897, 2834711, 2353688]⟩,
⟨29424,158714497184,51406188648,0,0,0,0,[250671240, 250671240, 250671240, 202924353, 202924353, 202924353, 202924353, 146945235, 250671240, 250671240, 202924353, 179839581, 179839581, 179839581, 202924353, 179839581, 179839581, 179839581, 202924353, 168254823, 101364716, 121614331, 121614336, 139902142, 165788782],[1445636, 1445636, 1445636, 1839006, 1839006, 1839006, 1839006, 2623032, 1445636, 1445636, 1839006, 2117947, 2117947, 2117947, 1839006, 2117947, 2117947, 2117947, 1839006, 2268006, 3905041, 3224974, 3224974, 2777767, 2309092]⟩,
⟨50208,115317196960,19289414479,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 69827558, 85937546, 85937551, 136097329, 163111968],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2528310, 2528310, 3347879, 5374381, 5374381, 5374381, 2767213, 5374381, 5374381, 5374381, 2767213, 5758009, 5751932, 4638897, 4638897, 2861357, 2353688]⟩,
⟨47855,116391078887,20050089019,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 146945235, 157734618, 121146675, 77057216, 77057216, 77057216, 145076883, 77057216, 77057216, 77057216, 145076883, 72093408, 69363978, 86782530, 86782535, 136041400, 163147515],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2623032, 2443277, 3238074, 5199763, 5199763, 5199763, 2664079, 5199763, 5199763, 5199763, 2664079, 5571125, 5794029, 4588619, 4588619, 2862586, 2353096]⟩,
⟨60285,117002883127,20483356252,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 154429688, 154429688, 123379902, 78477695, 78477695, 78477695, 129085797, 78477695, 78477695, 78477695, 129085797, 73422383, 59300249, 87263914, 87263919, 134827257, 162316878],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2498338, 2498338, 3175518, 5101459, 5101459, 5101459, 3015688, 5101459, 5101459, 5101459, 3015688, 5465286, 6813460, 4562634, 4562634, 2889260, 2366935]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 108265294251611642 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 108265294251611642 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 108265294251611642 ≤ 110658210619829101 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![0,43941112800,2101205520,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,917712515],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10692528456,0,266393866],
![0,0,0,0],
![214209976015,364764113997,50997721526,2457790451],
![2848521793841,0,0,0],
![40148257336557,0,0,0],
![0,1141909981919,74467256586,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773204,421925588]
  | some i => match i.val with
    | 1 => ![449053924003,131298626203,17020103928,402137066]
    | 3 => ![414342936079,131298635088,17020103928,437540944]
    | 4 => ![414342936079,131298635088,17020103928,437540944]
    | 5 => ![1842475970507,116840453964,18233869987,543458285]
    | 7 => ![2032392774093,116494077173,20113360383,430148001]
    | 9 => ![1825528199996,115892072432,24485960373,482247975]
    | 10 => ![2029779504400,116457573223,20087497195,430716066]
    | 12 => ![1706725617109,116996807068,24678348031,517045734]
    | 13 => ![2017632727974,116287857945,19967288192,433355907]
    | 15 => ![2936342998656,116840453964,18233870108,543458285]
    | 16 => ![3894582649462,165659893781,49908746840,332468804]
    | 17 => ![2352126689869,115336752971,19293566414,448152206]
    | 18 => ![2436715054119,116410769331,20054354484,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517313,17016260437,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 76171402, 77878947, 132401847, 160586905],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 5261065, 5142895, 2942546, 2395757]⟩,
⟨67524,131276526197,17016260437,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77878947, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 5303181, 5142895, 2944815, 2395757]⟩,
⟨67524,131276526197,17016260437,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77878947, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 5303181, 5142895, 2944815, 2395757]⟩,
⟨52162,116820693720,18229885806,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 79227034, 79227039, 134149518, 161853213],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6040864, 6040864, 6040864, 3805009, 6040864, 6040864, 6040864, 3805009, 6468886, 7893490, 5049601, 5049601, 2904150, 2374660]⟩,
⟨53724,116474373196,20109066710,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 81314525, 81314530, 134714673, 162239855],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5514408, 5514408, 5514408, 3436829, 5514408, 5514408, 5514408, 3436829, 5907387, 7216670, 4913973, 4913972, 2891734, 2368218]⟩,
⟨51492,115872466248,24480963546,0,0,0,0,[121200917, 121200917, 121200917, 121200917, 121200917, 121200917, 102789438, 102789438, 122970468, 122970468, 102789438, 87136262, 87136262, 87136262, 102789438, 87136262, 87136262, 87136262, 102789438, 81523188, 50968958, 86171035, 86171039, 134099085, 161818710],[3236554, 3236554, 3236554, 3236554, 3236554, 3236554, 3844787, 3844787, 3186987, 3186987, 3844787, 4569085, 4569085, 4569085, 3844787, 4569085, 4569085, 4569085, 3844787, 4901557, 7959385, 4625004, 4625004, 2905258, 2375234]⟩,
⟨54930,116437875177,20083210438,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 81285800, 81285804, 134706896, 162234535],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5521159, 5521159, 5521159, 3441874, 5521159, 5521159, 5521159, 3441874, 5914589, 7224967, 4915682, 4915681, 2891905, 2368307]⟩,
⟨51440,116977021426,24673312602,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 84088122, 86384718, 133745552, 161576846],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4537224, 4537224, 4537224, 4123621, 4537224, 4537224, 4537224, 4123621, 4866456, 8453916, 4748940, 4612289, 2913025, 2379264]⟩,
⟨59598,116268187467,19962982383,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 81152287, 81152292, 134670750, 162209806],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5552534, 5552534, 5552534, 3465322, 5552534, 5552534, 5552534, 3465322, 5948060, 7263528, 4923626, 4923626, 2892699, 2368719]⟩,
⟨49350,116820693720,18229897858,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 79227034, 79227039, 137404650, 161934997],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 2854212, 2854212, 3766996, 6040864, 6040864, 6040864, 3116830, 6040864, 6040864, 6040864, 3116830, 6468886, 5109052, 5049601, 5049601, 2832636, 2373297]⟩,
⟨29424,165632203102,49899715004,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 217614588, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 217614588, 159476139, 102003618, 114407326, 114407330, 140256182, 166030992],[2231326, 2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1717978, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1717978, 2414262, 3878020, 3432041, 3432041, 2769988, 2305056]⟩,
⟨50208,115317236995,19289414700,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 80404006, 80404010, 135666138, 162890785],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2698024, 2698024, 3577062, 5728384, 5728384, 5728384, 2951072, 5728384, 5728384, 5728384, 2951072, 6135652, 6304014, 4968150, 4968149, 2870830, 2357373]⟩,
⟨47855,116391078887,20050088728,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 81248989, 81248994, 135917856, 163062994],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2594868, 2594868, 3440702, 5529809, 5529809, 5529809, 2847938, 5529809, 5529809, 5529809, 2847938, 5923817, 6095482, 4917872, 4917872, 2865300, 2354504]⟩,
⟨60285,117002883127,20483356442,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 81730374, 81730378, 134827257, 162316878],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2792830, 2792830, 3371895, 5416682, 5416682, 5416682, 3371895, 5416682, 5416682, 5416682, 3371895, 5803135, 7096564, 4889229, 4889229, 2889260, 2366935]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 107157787299571010 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 107157787299571010 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 107157787299571010 ≤ 109550703667788469 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![0,43941112800,2101205520,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,917712515],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10692528456,0,266393866],
![0,0,0,0],
![214209976015,414678357798,56907318230,2106301957],
![4085325849866,0,0,0],
![40611221437648,0,0,0],
![0,1067243271372,73074538219,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773014,421925588]
  | some i => match i.val with
    | 1 => ![449053924003,131298626201,17020104019,402137259]
    | 3 => ![414342920037,131298635088,17020104019,437540770]
    | 4 => ![414342920037,131298635088,17020104019,437540770]
    | 5 => ![1842475970507,116840453964,18233870199,543458285]
    | 7 => ![2032392774093,116494077173,20113360031,430148001]
    | 9 => ![1829049468123,115859338180,24434496608,481272232]
    | 10 => ![2029779504400,116457573223,20087496981,430716066]
    | 12 => ![1706725617109,116996718140,24678348031,517045734]
    | 13 => ![2017632727974,116287857945,19967288228,433355907]
    | 15 => ![2936342998656,116840453964,18233870199,543458285]
    | 16 => ![3901412620002,165430278735,49822249998,332468804]
    | 17 => ![2352126689869,115336712929,19293566120,448151568]
    | 18 => ![2436715054119,116410769331,20054354702,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260528,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 81998057, 84442534, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 4873301, 4727852, 2831419, 2312176]⟩,
⟨67524,131276526197,17016260528,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84442534, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4903644, 4727852, 2833689, 2312176]⟩,
⟨67524,131276526197,17016260528,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84442534, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4903644, 4727852, 2833689, 2312176]⟩,
⟨52162,116820693720,18229886017,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 85790626, 85790626, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6040864, 6040864, 6040864, 3805009, 6040864, 6040864, 6040864, 3805009, 6468886, 7893490, 4647639, 4647639, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066358,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 87878116, 87878116, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5514408, 5514408, 5514408, 3436829, 5514408, 5514408, 5514408, 3436829, 5907387, 7216670, 4531599, 4531599, 2780607, 2284637]⟩,
⟨51492,115839737313,24429508141,0,0,0,0,[121434697, 121434697, 121434697, 121434697, 121434697, 121434697, 102984852, 102984852, 123204248, 123204248, 102984852, 86967597, 86967597, 86967597, 102984852, 86967597, 86967597, 86967597, 102984852, 81365387, 51055811, 90428963, 92677467, 139167737, 166842634],[3230006, 3230006, 3230006, 3230006, 3230006, 3230006, 3836522, 3836522, 3180438, 3180438, 3836522, 4577607, 4577607, 4577607, 3836522, 4577607, 4577607, 4577607, 3836522, 4910946, 7945694, 4402703, 4289086, 2793901, 2291534]⟩,
⟨54930,116437875177,20083210224,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 87849391, 87849391, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5521159, 5521159, 5521159, 3441874, 5521159, 5521159, 5521159, 3441874, 5914589, 7224967, 4533050, 4533050, 2780778, 2284726]⟩,
⟨51440,116976932512,24673312602,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 88631859, 92948305, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4537224, 4537224, 4537224, 4123621, 4537224, 4537224, 4537224, 4123621, 4866456, 8453916, 4493512, 4275400, 2801899, 2295683]⟩,
⟨59598,116268187467,19962982419,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 87715879, 87715879, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5552534, 5552534, 5552534, 3465322, 5552534, 5552534, 5552534, 3465322, 5948060, 7263528, 4539796, 4539796, 2781572, 2285138]⟩,
⟨49350,116820693720,18229897949,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 129133695, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 85790626, 85790626, 142462824, 166951752],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 3014346, 2854212, 3766996, 6040864, 6040864, 6040864, 3116830, 6040864, 6040864, 6040864, 3116830, 6468886, 5109052, 4647639, 4647639, 2721509, 2289716]⟩,
⟨29424,165402625356,49813232214,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 217993624, 170172983, 170172983, 170172983, 170456466, 170172983, 170172983, 170172983, 202924353, 159210917, 102172082, 120874848, 120874848, 145334680, 171061652],[2231326, 2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1714855, 2236049, 2236049, 2236049, 2231326, 2236049, 2236049, 2236049, 1839006, 2418681, 3870896, 3245688, 3245688, 2658415, 2224014]⟩,
⟨50208,115317196960,19289414406,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 86967597, 86967597, 140724312, 167907540],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2698024, 2698024, 3577062, 5728384, 5728384, 5728384, 2951072, 5728384, 5728384, 5728384, 2951072, 6135652, 6304014, 4577607, 4577607, 2759704, 2273792]⟩,
⟨47855,116391078887,20050088946,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 87812581, 87812581, 140976030, 168079749],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2594868, 2594868, 3440702, 5529809, 5529809, 5529809, 2847938, 5529809, 5529809, 5529809, 2847938, 5923817, 6095482, 4534910, 4534910, 2754174, 2270923]⟩,
⟨60285,117002883127,20483356252,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 88293965, 88293965, 139885431, 167333633],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2792830, 2792830, 3371895, 5416682, 5416682, 5416682, 3371895, 5416682, 5416682, 5416682, 3371895, 5803135, 7096564, 4510586, 4510586, 2778134, 2283354]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 108949959761890151 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 108949959761890151 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 108949959761890151 ≤ 111342876130107610 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14604742623,0,200583871],
![0,0,0,0],
![229140693853,69766456773,3420561913,9141577],
![0,0,0,0],
![0,0,0,0],
![0,0,0,984252334],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7182483776,0,238337345],
![0,0,0,0],
![78139656496,391747177983,58704882417,2081953643],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1067859151894,69920697153,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481876874,115349653363,19302738283,447950012]
  | some i => match i.val with
    | 1 => ![449053924003,131135460122,17057024501,402137104]
    | 3 => ![414342916038,131135469010,17057024501,437540770]
    | 4 => ![414342916038,131135469010,17057024501,437540770]
    | 5 => ![1842475970507,117624394616,18233870324,544342592]
    | 7 => ![2032392774093,116494077173,20113360134,430148001]
    | 9 => ![1885327223610,115466512186,23611973391,465677642]
    | 10 => ![2029779504400,116457573223,20087497086,430716066]
    | 12 => ![1706725617109,116833552061,24678347922,517045734]
    | 13 => ![2017632727974,116287857945,19967288353,433355907]
    | 15 => ![2455378271727,115336766176,19293566410,448152265]
    | 16 => ![3252346239803,142939791088,45241577145,274012940]
    | 17 => ![2086403142376,115336766176,19293566245,448152265]
    | 18 => ![2057753670156,116410769331,20054354827,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131113377738,17053175013,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 84937980, 87945406, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3949347, 3949347, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4698372, 4528198, 2831419, 2312176]⟩,
⟨67524,131113386624,17053175013,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 84428028, 87945406, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4728715, 4528198, 2833689, 2312176]⟩,
⟨67524,131113386624,17053175013,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 84428028, 87945406, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4728715, 4528198, 2833689, 2312176]⟩,
⟨52162,117604507026,18229886142,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111576236, 70969789, 70969789, 70969789, 116446479, 70969789, 70969789, 70969789, 116446479, 66398115, 53682636, 89252492, 89252492, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2790801, 2790801, 3530521, 5660611, 5660611, 5660611, 3369733, 5660611, 5660611, 5660611, 3369733, 6063353, 7547527, 4462151, 4462151, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066461,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121260471, 77129598, 77129598, 77129598, 126986184, 77129598, 77129598, 77129598, 126986184, 72161127, 58367065, 91339982, 91339982, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2540186, 2540186, 3234886, 5194754, 5194754, 5194754, 3074501, 5194754, 5194754, 5194754, 3074501, 5565732, 6921207, 4356669, 4356669, 2780607, 2284637]⟩,
⟨51492,115446975131,23607118538,0,0,0,0,[125171113, 125171113, 125171113, 125171113, 125171113, 125171113, 106108075, 106108075, 142153831, 142153831, 118824566, 88595893, 88595893, 88595893, 118824566, 88595893, 88595893, 88595893, 118824566, 82888795, 54739589, 94195686, 95225782, 139335209, 166957207],[3125344, 3125344, 3125344, 3125344, 3125344, 3125344, 3720734, 3720734, 2728298, 2728298, 3303119, 4495329, 4495329, 4495329, 3303119, 4495329, 4495329, 4495329, 3303119, 4820301, 7396591, 4212370, 4164666, 2790222, 2289625]⟩,
⟨54930,116437875177,20083210329,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121127210, 77044835, 77044835, 77044835, 126841151, 77044835, 77044835, 77044835, 126841151, 72081824, 58302604, 91311257, 91311257, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2543077, 2543077, 3238619, 5200620, 5200620, 5200620, 3078564, 5200620, 5200620, 5200620, 3078564, 5572048, 6929504, 4358121, 4358121, 2780778, 2284726]⟩,
⟨51440,116813792939,24673312493,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86158580, 50334258, 91571782, 96410171, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2988809, 2988809, 3623170, 4463866, 4463866, 4463866, 3623170, 4463866, 4463866, 4463866, 3623170, 4625745, 8059435, 4344956, 4114577, 2801899, 2295683]⟩,
⟨59598,116268187467,19962982544,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120507823, 76650864, 76650864, 76650864, 126167050, 76650864, 76650864, 76650864, 126167050, 71713232, 58002996, 91177745, 91177745, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2556513, 2556513, 3255969, 5227884, 5227884, 5227884, 3097446, 5227884, 5227884, 5227884, 3097446, 5601403, 6968065, 4364867, 4364867, 2781572, 2285138]⟩,
⟨49350,115317250198,19289422020,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 152382999, 152382999, 117036411, 74442819, 74442819, 74442819, 140154715, 74442819, 74442819, 74442819, 140154715, 69647422, 68800294, 90429463, 90429463, 141031568, 168087717],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3354440, 3354440, 2532437, 2532437, 3353208, 5384018, 5384018, 5384018, 2772218, 5384018, 5384018, 5384018, 2772218, 5768290, 5845216, 4402678, 4402678, 2752953, 2270790]⟩,
⟨29424,142915791158,45233303464,0,0,0,0,[202924353, 215930582, 215930582, 202924353, 215930582, 202924353, 181972752, 181972752, 202924353, 232913300, 170456466, 159484384, 159484384, 159484384, 170456466, 159484384, 159484384, 159484384, 170456466, 149210850, 88458056, 114279087, 119249104, 143403187, 169740251],[1839006, 1731852, 1731852, 1839006, 1731852, 1839006, 2092171, 2092171, 1839006, 1591937, 2231326, 2414125, 2414125, 2414125, 2231326, 2414125, 2414125, 2414125, 2231326, 2585286, 4502294, 3436502, 3291227, 2700850, 2243259]⟩,
⟨50208,115317250198,19289414531,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 152382999, 152382999, 117036411, 74442819, 74442819, 74442819, 129983567, 74442819, 74442819, 74442819, 129983567, 69647422, 59699268, 90429463, 90429463, 139933571, 167366567],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3354440, 3354440, 2532437, 2532437, 3353208, 5384018, 5384018, 5384018, 2995675, 5384018, 5384018, 5384018, 2995675, 5768290, 6767437, 4402678, 4402678, 2777076, 2282805]⟩,
⟨47855,116391078887,20050089071,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120956440, 76936214, 76936214, 76936214, 128393623, 76936214, 76936214, 76936214, 128393623, 71980200, 58992609, 91274447, 91274447, 139848316, 167308241],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3391283, 3391283, 2512134, 2512134, 3243403, 5208137, 5208137, 5208137, 3035077, 5208137, 5208137, 5208137, 3035077, 5580141, 6848943, 4359981, 4359981, 2778949, 2283777]⟩,
⟨54277,115330135291,19298545572,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117083672, 74472880, 74472880, 74472880, 122440422, 74472880, 74472880, 74472880, 122440422, 69675547, 56346676, 90439650, 90439650, 139529096, 167089852],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2633262, 2633262, 3351884, 5381624, 5381624, 5381624, 3201834, 5381624, 5381624, 5381624, 3201834, 5765736, 7181243, 4402163, 4402163, 2785962, 2287415]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 108051329400234906 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 108051329400234906 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 108051329400234906 ≤ 110376984761346016 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14604742623,0,200583871],
![0,0,0,0],
![0,43809139582,2064285035,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920651703],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10715220742,0,266833055],
![0,0,0,0],
![214209976015,364710228851,51034642011,2454412074],
![2848521793841,0,0,0],
![40148257336557,0,0,0],
![0,1142073147997,74430336101,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481876385,115349653363,19302738367,447950012]
  | some i => match i.val with
    | 1 => ![449053924003,131135460122,17057024805,402137066]
    | 3 => ![414342936079,131135469010,17057024805,437540944]
    | 4 => ![414342936079,131135469010,17057024805,437540944]
    | 5 => ![1842475970507,116863368411,18233869980,543870516]
    | 7 => ![2032392774093,116494077173,20113360383,430148001]
    | 9 => ![1826523249062,115719664533,24471417269,481972364]
    | 10 => ![2029779504400,116457573223,20087497195,430716066]
    | 12 => ![1706725617109,116833640989,24678348004,517045734]
    | 13 => ![2017632727974,116287857945,19967288061,433355907]
    | 15 => ![2487114823764,116863368411,18233869980,543870516]
    | 16 => ![3418721072199,147547901295,43134539927,332468804]
    | 17 => ![2048675080040,115336752971,19293566414,448152206]
    | 18 => ![2026958567969,116410769331,20054354484,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131113377738,17053175316,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 76171402, 77919954, 132401847, 160586905],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 5261065, 5140057, 2942546, 2395757]⟩,
⟨67524,131113386624,17053175316,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77919954, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 5303181, 5140057, 2944815, 2395757]⟩,
⟨67524,131113386624,17053175316,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77919954, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 5303181, 5140057, 2944815, 2395757]⟩,
⟨52162,116843604446,18229885799,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66524767, 66524767, 66524767, 103729988, 66524767, 66524767, 66524767, 103729988, 62239427, 51386991, 79227034, 79227039, 134149518, 161853213],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6051852, 6051852, 6051852, 3805009, 6051852, 6051852, 6051852, 3805009, 6480514, 7893490, 5049601, 5049601, 2904150, 2374660]⟩,
⟨53724,116474373196,20109066710,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72684576, 72684576, 72684576, 114269693, 72684576, 72684576, 72684576, 114269693, 68002438, 56071420, 81314525, 81314530, 134714673, 162239855],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5524045, 5524045, 5524045, 3436829, 5524045, 5524045, 5524045, 3436829, 5917667, 7216670, 4913973, 4913972, 2891734, 2368218]⟩,
⟨51492,115700086355,24466422805,0,0,0,0,[121266981, 121266981, 121266981, 121266981, 121266981, 121266981, 102844660, 102844660, 123036532, 123036532, 102844660, 86967597, 86967597, 86967597, 102844660, 86967597, 86967597, 86967597, 102844660, 81365387, 50993502, 86154882, 86154887, 134102046, 161820736],[3234704, 3234704, 3234704, 3234704, 3234704, 3234704, 3842451, 3842451, 3185136, 3185136, 3842451, 4577607, 4577607, 4577607, 3842451, 4577607, 4577607, 4577607, 3842451, 4910946, 7955516, 4625965, 4625965, 2905193, 2375201]⟩,
⟨54930,116437875177,20083210438,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72599813, 72599813, 72599813, 114124660, 72599813, 72599813, 72599813, 114124660, 67923135, 56006959, 81285800, 81285804, 134706896, 162234535],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5530795, 5530795, 5530795, 3441874, 5530795, 5530795, 5530795, 3441874, 5924869, 7224967, 4915682, 4915681, 2891905, 2368307]⟩,
⟨51440,116813881853,24673312575,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87645788, 87645788, 87645788, 96196324, 87645788, 87645788, 87645788, 96196324, 81999892, 48038613, 84088122, 86384718, 133745552, 161576846],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4543338, 4543338, 4543338, 4123621, 4543338, 4543338, 4543338, 4123621, 4873192, 8453916, 4748940, 4612289, 2913025, 2379264]⟩,
⟨59598,116268187467,19962982252,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72205842, 72205842, 72205842, 113450558, 72205842, 72205842, 72205842, 113450558, 67554543, 55707351, 81152287, 81152292, 134670750, 162209806],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5562171, 5562171, 5562171, 3465322, 5562171, 5562171, 5562171, 3465322, 5958340, 7263528, 4923626, 4923626, 2892699, 2368719]⟩,
⟨49350,116843604446,18229897731,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136174873, 136174873, 104587902, 66524767, 66524767, 66524767, 125247241, 66524767, 66524767, 66524767, 125247241, 62239427, 67287453, 79227034, 79227039, 136067836, 161893990],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 2859654, 2859654, 3773613, 6051852, 6051852, 6051852, 3123211, 6051852, 6051852, 6051852, 3123211, 6480514, 5982594, 5049601, 5049601, 2862005, 2373980]⟩,
⟨29424,147523152805,43126608523,0,0,0,0,[226976588, 226976588, 202924353, 226976588, 170456466, 226976588, 191205967, 191205967, 170456466, 228746140, 191205967, 148133793, 148133793, 148133793, 191205967, 148133793, 148133793, 148133793, 170456466, 138591430, 90266163, 106883427, 106883431, 138840112, 165062210],[1640848, 1640848, 1839006, 1640848, 2231326, 1640848, 1980603, 1980603, 2231326, 1626269, 1980603, 2603230, 2603230, 2603230, 1980603, 2603230, 2603230, 2603230, 2231326, 2806563, 4410930, 3693763, 3693762, 2801099, 2321196]⟩,
⟨50208,115317236995,19289414700,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110048078, 69997797, 69997797, 69997797, 115173298, 69997797, 69997797, 69997797, 115173298, 65488734, 56473032, 80404006, 80404010, 134763126, 162273003],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2824264, 2824264, 3583679, 5738020, 5738020, 5738020, 3405396, 5738020, 5738020, 5738020, 3405396, 6146783, 7164980, 4968150, 4968149, 2890669, 2367666]⟩,
⟨47855,116391078887,20050088728,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113968106, 113968106, 136343884, 136343884, 113968106, 72491192, 72491192, 72491192, 113968106, 72491192, 72491192, 72491192, 113968106, 67821511, 55937378, 81248989, 81248994, 134698501, 162228792],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3447319, 3447319, 2855941, 2855941, 3447319, 5539446, 5539446, 5539446, 3447319, 5539446, 5539446, 5539446, 3447319, 5934097, 7233922, 4917872, 4917872, 2892089, 2368402]⟩,
⟨54277,115330135291,19298545656,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70027858, 70027858, 70027858, 109723931, 70027858, 70027858, 70027858, 109723931, 65516858, 54051031, 80414193, 80414197, 134470922, 162073097],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2967491, 2967491, 3594955, 5735626, 5735626, 5735626, 3594955, 5735626, 5735626, 5735626, 3594955, 6143894, 7494919, 4967543, 4967543, 2897089, 2370996]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 105100563647087574 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 105100563647087574 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 105100563647087574 ≤ 107426219008198684 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14604742623,0,200583871],
![0,0,0,0],
![0,43809139582,2064285035,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920651703],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10715220742,0,266833055],
![0,0,0,0],
![214209976015,414624472652,56944238714,2102923581],
![4085325849866,0,0,0],
![40611221437648,0,0,0],
![0,1067406437451,73037617735,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481876385,115349653363,19302738283,447950012]
  | some i => match i.val with
    | 1 => ![449053924003,131135460123,17057024412,402137259]
    | 3 => ![414342920037,131135469010,17057024412,437540770]
    | 4 => ![414342920037,131135469010,17057024412,437540770]
    | 5 => ![1842475970507,116863368411,18233870199,543870516]
    | 7 => ![2032392774093,116494077173,20113360101,430148001]
    | 9 => ![1826523249062,115719664533,24471417487,481972364]
    | 10 => ![2029779504400,116457573223,20087497086,430716066]
    | 12 => ![1706725617109,116833552061,24678348004,517045734]
    | 13 => ![2017632727974,116287857945,19967288228,433355907]
    | 15 => ![2487114823764,116863368411,18233870199,543870516]
    | 16 => ![3418721072199,147547901295,43134539633,332468804]
    | 17 => ![2048675080040,115336712929,19293566120,448151616]
    | 18 => ![2026958567969,116410769331,20054354702,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131113377739,17053174924,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 81998057, 84483540, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 4873301, 4725412, 2831419, 2312176]⟩,
⟨67524,131113386624,17053174924,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84483540, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4903644, 4725412, 2833689, 2312176]⟩,
⟨67524,131113386624,17053174924,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84483540, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4903644, 4725412, 2833689, 2312176]⟩,
⟨52162,116843604446,18229886017,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66524767, 66524767, 66524767, 103729988, 66524767, 66524767, 66524767, 103729988, 62239427, 51386991, 85790626, 85790626, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6051852, 6051852, 6051852, 3805009, 6051852, 6051852, 6051852, 3805009, 6480514, 7893490, 4647639, 4647639, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066428,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72684576, 72684576, 72684576, 114269693, 72684576, 72684576, 72684576, 114269693, 68002438, 56071420, 87878116, 87878116, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5524045, 5524045, 5524045, 3436829, 5524045, 5524045, 5524045, 3436829, 5917667, 7216670, 4531599, 4531599, 2780607, 2284637]⟩,
⟨51492,115700086355,24466423023,0,0,0,0,[121266981, 121266981, 121266981, 121266981, 121266981, 121266981, 102844660, 102844660, 123036532, 123036532, 102844660, 86967597, 86967597, 86967597, 102844660, 86967597, 86967597, 86967597, 102844660, 81365387, 50993502, 90391851, 92718474, 139160220, 166837491],[3234704, 3234704, 3234704, 3234704, 3234704, 3234704, 3842451, 3842451, 3185136, 3185136, 3842451, 4577607, 4577607, 4577607, 3842451, 4577607, 4577607, 4577607, 3842451, 4910946, 7955516, 4404579, 4287014, 2794066, 2291620]⟩,
⟨54930,116437875177,20083210329,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72599813, 72599813, 72599813, 114124660, 72599813, 72599813, 72599813, 114124660, 67923135, 56006959, 87849391, 87849391, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5530795, 5530795, 5530795, 3441874, 5530795, 5530795, 5530795, 3441874, 5924869, 7224967, 4533050, 4533050, 2780778, 2284726]⟩,
⟨51440,116813792939,24673312575,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87645788, 87645788, 87645788, 96196324, 87645788, 87645788, 87645788, 96196324, 81999892, 48038613, 88631859, 92948305, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4543338, 4543338, 4543338, 4123621, 4543338, 4543338, 4543338, 4123621, 4873192, 8453916, 4493512, 4275400, 2801899, 2295683]⟩,
⟨59598,116268187467,19962982419,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72205842, 72205842, 72205842, 113450558, 72205842, 72205842, 72205842, 113450558, 67554543, 55707351, 87715879, 87715879, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5562171, 5562171, 5562171, 3465322, 5562171, 5562171, 5562171, 3465322, 5958340, 7263528, 4539796, 4539796, 2781572, 2285138]⟩,
⟨49350,116843604446,18229897949,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136174873, 136174873, 104587902, 66524767, 66524767, 66524767, 125247241, 66524767, 66524767, 66524767, 125247241, 62239427, 67287453, 85790626, 85790626, 141126010, 166910745],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 2859654, 2859654, 3773613, 6051852, 6051852, 6051852, 3123211, 6051852, 6051852, 6051852, 3123211, 6480514, 5982594, 4647639, 4647639, 2750879, 2290399]⟩,
⟨29424,147523152805,43126608228,0,0,0,0,[226976588, 226976588, 202924353, 226976588, 170456466, 226976588, 191205967, 191205967, 202924353, 228746140, 191205967, 148133793, 148133793, 148133793, 191205967, 148133793, 148133793, 148133793, 146945235, 138591430, 90266163, 113447018, 113447018, 143898286, 170078965],[1640848, 1640848, 1839006, 1640848, 2231326, 1640848, 1980603, 1980603, 1839006, 1626269, 1980603, 2603230, 2603230, 2603230, 1980603, 2603230, 2603230, 2603230, 2623032, 2806563, 4410930, 3465446, 3465446, 2689973, 2237615]⟩,
⟨50208,115317196960,19289414406,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110048078, 69997797, 69997797, 69997797, 115173298, 69997797, 69997797, 69997797, 115173298, 65488734, 56473032, 86967597, 86967597, 139821300, 167289758],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2824264, 2824264, 3583679, 5738020, 5738020, 5738020, 3405396, 5738020, 5738020, 5738020, 3405396, 6146783, 7164980, 4577607, 4577607, 2779543, 2284085]⟩,
⟨47855,116391078887,20050088946,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113968106, 113968106, 136343884, 136343884, 113968106, 72491192, 72491192, 72491192, 113968106, 72491192, 72491192, 72491192, 113968106, 67821511, 55937378, 87812581, 87812581, 139756675, 167245547],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3447319, 3447319, 2855941, 2855941, 3447319, 5539446, 5539446, 5539446, 3447319, 5539446, 5539446, 5539446, 3447319, 5934097, 7233922, 4534910, 4534910, 2780963, 2284821]⟩,
⟨54277,115330135291,19298545572,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70027858, 70027858, 70027858, 109723931, 70027858, 70027858, 70027858, 109723931, 65516858, 54051031, 86977784, 86977784, 139529096, 167089852],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2967491, 2967491, 3594955, 5735626, 5735626, 5735626, 3594955, 5735626, 5735626, 5735626, 3594955, 6143894, 7494919, 4577093, 4577093, 2785962, 2287415]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 106892731195972177 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 106892731195972177 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 106892731195972177 ≤ 109218386557083287 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![229140693853,69849918938,3457482398,9141577],
![0,0,0,0],
![0,0,0,0],
![0,0,0,981313146],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7165481292,0,237925183],
![0,0,0,0],
![78139656496,447202902032,63532690440,1847998930],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,990958782341,69015611846,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226059536,117022672971,20487773014,421925588]
  | some i => match i.val with
    | 1 => ![449053936078,131298626201,17020104017,402137460]
    | 3 => ![414342916038,131298635088,17020104017,437540770]
    | 4 => ![414342916038,131298635088,17020104017,437540770]
    | 5 => ![1842475970507,117624382227,18233869987,544342305]
    | 7 => ![2032392774093,116494077173,20113360378,430148001]
    | 9 => ![1851221103006,117198176300,24110447796,475128452]
    | 10 => ![2029779504400,116457573223,20087497083,430716066]
    | 12 => ![1706725617109,117988429121,24678347902,517045734]
    | 13 => ![2017632727974,116288012134,19967288218,433355907]
    | 15 => ![2904606603339,115336727963,19293566029,448151721]
    | 16 => ![3879890901683,150983600960,48552474990,332468804]
    | 17 => ![2497025768348,115336727963,19293566029,448151721]
    | 18 => ![2478231279293,116410769331,20054354479,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260526,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 93307486, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3949347, 3949347, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4434699, 4257251, 2734895, 2239589]⟩,
⟨67524,131276526197,17016260526,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93307486, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4456230, 4257251, 2737165, 2239589]⟩,
⟨67524,131276526197,17016260526,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93307486, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4456230, 4257251, 2737165, 2239589]⟩,
⟨52162,117604494639,18229885806,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111766472, 71090792, 71090792, 71090792, 116446479, 71090792, 71090792, 71090792, 116446479, 66511323, 53682636, 94655578, 94655578, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2790801, 2790801, 3523904, 5650974, 5650974, 5650974, 3369733, 5650974, 5650974, 5650974, 3369733, 6053073, 7547527, 4189131, 4189131, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066705,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121450707, 77250600, 77250600, 77250600, 126986184, 77250600, 77250600, 77250600, 126986184, 72274334, 58367065, 96743069, 96743069, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2540186, 2540186, 3229557, 5186380, 5186380, 5186380, 3074501, 5186380, 5186380, 5186380, 3074501, 5556716, 6921207, 4100498, 4100498, 2684083, 2217346]⟩,
⟨51492,117178357947,24105511969,0,0,0,0,[122906730, 122906730, 122906730, 122906730, 122906730, 122906730, 104215306, 104215306, 139889448, 139889448, 116931797, 90350587, 90350587, 90350587, 116931797, 90350587, 90350587, 90350587, 116931797, 84530457, 53898338, 97112319, 101182508, 143627222, 171244617],[3188772, 3188772, 3188772, 3188772, 3188772, 3188772, 3786574, 3786574, 2778046, 2778046, 3356138, 4406664, 4406664, 4406664, 3356138, 4406664, 4406664, 4406664, 3356138, 4722620, 7516724, 4084882, 3912746, 2695928, 2221803]⟩,
⟨54930,116437875177,20083210326,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121317446, 77165837, 77165837, 77165837, 126841151, 77165837, 77165837, 77165837, 126841151, 72195032, 58302604, 96714343, 96714343, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2543077, 2543077, 3233290, 5192246, 5192246, 5192246, 3078564, 5192246, 5192246, 5192246, 3078564, 5563032, 6929504, 4101713, 4101713, 2684254, 2217410]⟩,
⟨51440,117968482396,24673312473,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86271788, 50334258, 95338595, 101813257, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2988809, 2988809, 3623170, 4463866, 4463866, 4463866, 3623170, 4463866, 4463866, 4463866, 3623170, 4619009, 8059435, 4159895, 3886071, 2705374, 2225357]⟩,
⟨59598,116268341632,19962982409,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120698059, 76771867, 76771867, 76771867, 126167050, 76771867, 76771867, 76771867, 126167050, 71826440, 58002996, 96580831, 96580831, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2556513, 2556513, 3250640, 5219510, 5219510, 5219510, 3097446, 5219510, 5219510, 5219510, 3097446, 5592387, 6968065, 4107359, 4107359, 2685048, 2217709]⟩,
⟨49350,115317211992,19289421638,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 79880817, 95832549, 95832549, 146761889, 172485568],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2528310, 2528310, 3347879, 5374381, 5374381, 5374381, 2767213, 5374381, 5374381, 5374381, 2767213, 5758009, 5004357, 4139005, 4139005, 2627060, 2206808]⟩,
⟨29424,150958294360,48543663474,0,0,0,0,[235212232, 170456466, 235212232, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 159476141, 103936881, 122014839, 128329501, 149664142, 175374682],[1572997, 2231326, 1572997, 2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 1445636, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2623032, 2231326, 2414262, 3796259, 3213755, 3036873, 2577734, 2171898]⟩,
⟨50208,115317211992,19289414315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 69827558, 95832549, 95832549, 145549009, 172485568],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2528310, 2528310, 3347879, 5374381, 5374381, 5374381, 2767213, 5374381, 5374381, 5374381, 2767213, 5758009, 5751932, 4139005, 4139005, 2653707, 2206808]⟩,
⟨47855,116391078887,20050088723,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 157734618, 157734618, 121146675, 77057216, 77057216, 77057216, 145076883, 77057216, 77057216, 77057216, 145076883, 72093408, 69363978, 96677533, 96677533, 145493080, 172521115],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2443277, 2443277, 3238074, 5199763, 5199763, 5199763, 2664079, 5199763, 5199763, 5199763, 2664079, 5571125, 5794029, 4103269, 4103269, 2654935, 2206378]⟩,
⟨60285,117002883127,20483356252,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 146945235, 154429688, 123379902, 78477695, 78477695, 78477695, 129085797, 78477695, 78477695, 78477695, 129085797, 73422383, 59300249, 97158917, 97158917, 144278937, 171690478],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2623032, 2498338, 3175518, 5101459, 5101459, 5101459, 3015688, 5101459, 5101459, 5101459, 3015688, 5465286, 6813460, 4082911, 4082911, 2681610, 2216415]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 111702807295251755 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 111702807295251755 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 111702807295251755 ≤ 114095723663469214 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![0,43941112800,2101205520,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,917712515],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10692528456,0,266393866],
![0,0,0,0],
![214209976015,469739616859,63867510142,1754741364],
![5741764405349,0,0,0],
![40431193459757,0,0,0],
![0,991209268648,70037069022,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773070,421925588]
  | some i => match i.val with
    | 1 => ![449053924003,131298626201,17020104179,402137544]
    | 3 => ![414342916038,131298635088,17020104179,437540770]
    | 4 => ![414342916038,131298635088,17020104179,437540770]
    | 5 => ![1842475970507,116840544200,18233869987,543458285]
    | 7 => ![2032392774093,116494077173,20113360031,430148001]
    | 9 => ![1846204026438,117452761690,24183772894,476518729]
    | 10 => ![2029779504400,116457573223,20087497061,430716066]
    | 12 => ![1706725617109,117582986961,24678348031,517045734]
    | 13 => ![2017632727974,116287857945,19967288388,433355907]
    | 15 => ![2936342998656,116840453964,18233870108,543458285]
    | 16 => ![4177626160412,156144304985,46324174592,274012940]
    | 17 => ![2352126689869,115336736976,19293566280,448151805]
    | 18 => ![2436715054119,116410769331,20054354436,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260688,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92172986, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 4482679, 4314577, 2734895, 2239589]⟩,
⟨67524,131276526197,17016260688,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92172986, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4504210, 4314577, 2737165, 2239589]⟩,
⟨67524,131276526197,17016260688,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92172986, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4504210, 4314577, 2737165, 2239589]⟩,
⟨52162,116820783942,18229885806,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 93521077, 93521077, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6040864, 6040864, 6040864, 3805009, 6040864, 6040864, 6040864, 3805009, 6468886, 7893490, 4246458, 4246458, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066358,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 95608568, 95608568, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5514408, 5514408, 5514408, 3436829, 5514408, 5514408, 5514408, 3436829, 5907387, 7216670, 4148478, 4148478, 2684083, 2217346]⟩,
⟨51492,117432901981,24178825155,0,0,0,0,[122573641, 122573641, 122573641, 122573641, 122573641, 122573641, 103936881, 103936881, 124343192, 124343192, 103936881, 86145879, 86145879, 86145879, 103936881, 86145879, 86145879, 86145879, 103936881, 80596602, 51478946, 96101207, 100129448, 143612292, 171234403],[3198103, 3198103, 3198103, 3198103, 3198103, 3198103, 3796259, 3796259, 3148535, 3148535, 3796259, 4626501, 4626501, 4626501, 3796259, 4626501, 4626501, 4626501, 3796259, 4956690, 7878995, 4127643, 3957282, 2696256, 2221926]⟩,
⟨54930,116437875177,20083210304,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 95579843, 95579843, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5521159, 5521159, 5521159, 3441874, 5521159, 5521159, 5521159, 3441874, 5914589, 7224967, 4149693, 4149693, 2684254, 2217410]⟩,
⟨51440,117563106097,24673312602,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 94389068, 100678757, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4537224, 4537224, 4537224, 4123621, 4537224, 4537224, 4537224, 4123621, 4866456, 8453916, 4202598, 3934051, 2705374, 2225357]⟩,
⟨59598,116268187467,19962982579,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 95446331, 95446331, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5552534, 5552534, 5552534, 3465322, 5552534, 5552534, 5552534, 3465322, 5948060, 7263528, 4155339, 4155339, 2685048, 2217709]⟩,
⟨49350,116820693720,18229897858,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 93521077, 93521077, 146856330, 171308597],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 2854212, 2854212, 3766996, 6040864, 6040864, 6040864, 3116830, 6040864, 6040864, 6040864, 3116830, 6468886, 5109052, 4246458, 4246458, 2624985, 2221030]⟩,
⟨29424,156118160059,46315725050,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 247582839, 202924353, 233322484, 170456466, 250671240, 250671240, 202924353, 158708451, 158708451, 158708451, 202924353, 158708451, 158708451, 115173298, 202924353, 148484898, 108985077, 124720097, 124720097, 150550143, 175980826],[1839006, 1839006, 1839006, 1839006, 1471080, 1839006, 1588566, 2231326, 1445636, 1445636, 1839006, 2427052, 2427052, 2427052, 1839006, 2427052, 2427052, 3405396, 1839006, 2597381, 3620656, 3137977, 3137977, 2562973, 2164573]⟩,
⟨50208,115317221003,19289414566,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 94698049, 94698049, 145117818, 172264385],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2698024, 2698024, 3577062, 5728384, 5728384, 5728384, 2951072, 5728384, 5728384, 5728384, 2951072, 6135652, 6304014, 4186985, 4186985, 2663180, 2209480]⟩,
⟨47855,116391078887,20050088680,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 95543032, 95543032, 145369536, 172436594],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2594868, 2594868, 3440702, 5529809, 5529809, 5529809, 2847938, 5529809, 5529809, 5529809, 2847938, 5923817, 6095482, 4151249, 4151249, 2657650, 2207400]⟩,
⟨60285,117002883127,20483356308,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 96024417, 96024417, 144278937, 171690478],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2792830, 2792830, 3371895, 5416682, 5416682, 5416682, 3371895, 5416682, 5416682, 5416682, 3371895, 5803135, 7096564, 4130891, 4130891, 2681610, 2216415]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 110484676213270113 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 110484676213270113 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 110484676213270113 ≤ 112877592581487572 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14606560943,0,200583871],
![0,0,0,0],
![229140693853,69765526673,3420150472,9141577],
![0,0,0,0],
![0,0,0,0],
![0,0,0,984285088],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7182673252,0,238341939],
![0,0,0,0],
![78139656496,447105117939,63570022366,1844610232],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,992264267652,68978279920,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481876874,115349693342,19302738193,447950012]
  | some i => match i.val with
    | 1 => ![449053936078,131133641802,17057436263,402137460]
    | 3 => ![414342916038,131133650690,17057436263,437540770]
    | 4 => ![414342916038,131133650690,17057436263,437540770]
    | 5 => ![1842475970507,117624383916,18233869991,544342423]
    | 7 => ![2032392774093,116494077173,20113360378,430148001]
    | 9 => ![1880039993983,115735387739,23689248768,467142746]
    | 10 => ![2029779504400,116457573223,20087497062,430716066]
    | 12 => ![1706725617109,116831594873,24678348000,517045734]
    | 13 => ![2017632727974,116287857945,19967288196,433355907]
    | 15 => ![2455378271727,115336727963,19293566388,448151721]
    | 16 => ![3252330643422,142939354673,45241773711,332468804]
    | 17 => ![2086403142376,115336727963,19293566069,448151721]
    | 18 => ![2057753670156,116410769331,20054354483,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131111559713,17053586708,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 93348950, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3949347, 3949347, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4434699, 4255156, 2734895, 2239589]⟩,
⟨67524,131111568599,17053586708,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93348950, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4456230, 4255156, 2737165, 2239589]⟩,
⟨67524,131111568599,17053586708,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93348950, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4456230, 4255156, 2737165, 2239589]⟩,
⟨52162,117604496328,18229885810,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111574116, 70968441, 70968441, 70968441, 116446479, 70968441, 70968441, 70968441, 116446479, 66396854, 53682636, 94655578, 94655578, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2790801, 2790801, 3530595, 5660718, 5660718, 5660718, 3369733, 5660718, 5660718, 5660718, 3369733, 6063468, 7547527, 4189131, 4189131, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066705,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121258351, 77128249, 77128249, 77128249, 126986184, 77128249, 77128249, 77128249, 126986184, 72159865, 58367065, 96743069, 96743069, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2540186, 2540186, 3234946, 5194847, 5194847, 5194847, 3074501, 5194847, 5194847, 5194847, 3074501, 5565833, 6921207, 4100498, 4100498, 2684083, 2217346]⟩,
⟨51492,115715807007,23684381362,0,0,0,0,[124820081, 124820081, 124820081, 124820081, 124820081, 124820081, 105814651, 105814651, 141802799, 141802799, 118531142, 88847805, 88847805, 88847805, 118531142, 88847805, 88847805, 88847805, 118531142, 83124480, 54609176, 97466080, 100714696, 143712981, 171303288],[3135177, 3135177, 3135177, 3135177, 3135177, 3135177, 3730940, 3730940, 2736010, 2736010, 3311338, 4482600, 4482600, 4482600, 3311338, 4482600, 4482600, 4482600, 3311338, 4806278, 7415215, 4069920, 3932531, 2694044, 2221094]⟩,
⟨54930,116437875177,20083210305,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121125090, 77043486, 77043486, 77043486, 126841151, 77043486, 77043486, 77043486, 126841151, 72080562, 58302604, 96714343, 96714343, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2543077, 2543077, 3238678, 5200713, 5200713, 5200713, 3078564, 5200713, 5200713, 5200713, 3078564, 5572149, 6929504, 4101713, 4101713, 2684254, 2217410]⟩,
⟨51440,116811836068,24673312571,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86157319, 50334258, 95338595, 101813257, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2988809, 2988809, 3623170, 4463866, 4463866, 4463866, 3623170, 4463866, 4463866, 4463866, 3623170, 4625820, 8059435, 4159895, 3886071, 2705374, 2225357]⟩,
⟨59598,116268187467,19962982387,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120505703, 76649516, 76649516, 76649516, 126167050, 76649516, 76649516, 76649516, 126167050, 71711970, 58002996, 96580831, 96580831, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2556513, 2556513, 3256028, 5227977, 5227977, 5227977, 3097446, 5227977, 5227977, 5227977, 3097446, 5601503, 6968065, 4107359, 4107359, 2685048, 2217709]⟩,
⟨49350,115317211992,19289421998,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 129133695, 152380239, 117034292, 74441470, 74441470, 74441470, 140152176, 74441470, 74441470, 74441470, 140152176, 69646161, 68800294, 95832549, 95832549, 145425074, 172444105],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3353872, 3353872, 3014346, 2532483, 3353267, 5384125, 5384125, 5384125, 2772273, 5384125, 5384125, 5384125, 2772273, 5768404, 5845216, 4139005, 4139005, 2656429, 2207309]⟩,
⟨29424,142915354814,45233499999,0,0,0,0,[170456466, 215929553, 215929553, 202924353, 202924353, 170456466, 181971891, 181971891, 202924353, 232912271, 194688382, 159483679, 159483679, 159483679, 146945235, 159483679, 159483679, 159483679, 194688382, 149210191, 88457673, 114311352, 124652409, 147796647, 174097064],[2231326, 1731860, 1731860, 1839006, 1839006, 2231326, 2092181, 2092181, 1839006, 1591946, 1938524, 2414137, 2414137, 2414137, 2623032, 2414137, 2414137, 2414137, 1938524, 2585297, 4502313, 3435379, 3139873, 2608847, 2187336]⟩,
⟨50208,115317211992,19289414355,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 129983567, 74441470, 74441470, 74441470, 129983567, 69646161, 59699268, 95832549, 95832549, 144327077, 171723412],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3353872, 3353872, 2532483, 2532483, 3353267, 5384125, 5384125, 5384125, 2995675, 5384125, 5384125, 5384125, 2995675, 5768404, 6767437, 4139005, 4139005, 2680552, 2216017]⟩,
⟨47855,116391078887,20050088727,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120954320, 76934865, 76934865, 76934865, 128393623, 76934865, 76934865, 76934865, 128393623, 71978938, 58992609, 96677533, 96677533, 144241822, 171665086],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3391283, 3391283, 2512134, 2512134, 3243462, 5208230, 5208230, 5208230, 3035077, 5208230, 5208230, 5208230, 3035077, 5580242, 6848943, 4103269, 4103269, 2682425, 2216722]⟩,
⟨54277,115330175264,19298545482,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117081552, 74471531, 74471531, 74471531, 122440422, 74471531, 74471531, 74471531, 122440422, 69674285, 56346676, 95842736, 95842736, 143922602, 171446697],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2633262, 2633262, 3351944, 5381731, 5381731, 5381731, 3201834, 5381731, 5381731, 5381731, 3201834, 5765850, 7181243, 4138574, 4138574, 2689438, 2219361]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 109647135208818155 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 109647135208818155 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 109647135208818155 ≤ 111972790569929265 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14606560943,0,200583871],
![0,0,0,0],
![0,43807668874,2063873593,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920684457],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10715473624,0,266837950],
![0,0,0,0],
![214209976015,469685131218,63904842069,1751325339],
![5741764405349,0,0,0],
![40431193459757,0,0,0],
![0,992109311798,69999737096,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481876385,115349693342,19302738288,447950012]
  | some i => match i.val with
    | 1 => ![449053924003,131133641802,17057435854,402137544]
    | 3 => ![414342916038,131133650690,17057435854,437540770]
    | 4 => ![414342916038,131133650690,17057435854,437540770]
    | 5 => ![1842475970507,116863613961,18233869991,543874937]
    | 7 => ![2032392774093,116494077173,20113359973,430148001]
    | 9 => ![1826494998091,116027922790,24471828534,481980115]
    | 10 => ![2029779504400,116457573223,20087497118,430716066]
    | 12 => ![1706725617109,116831594873,24678347957,517045734]
    | 13 => ![2017632727974,116287857945,19967288388,433355907]
    | 15 => ![2487114823764,116863613961,18233869991,543874937]
    | 16 => ![2880871491675,165628353308,49946078641,332468804]
    | 17 => ![2048675080040,115336736976,19293566280,448151805]
    | 18 => ![2026920274658,116410769331,20054354495,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131111559713,17053586299,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92214449, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 4482679, 4312482, 2734895, 2239589]⟩,
⟨67524,131111568599,17053586299,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92214449, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4504210, 4312482, 2737165, 2239589]⟩,
⟨67524,131111568599,17053586299,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92214449, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4504210, 4312482, 2737165, 2239589]⟩,
⟨52162,116843849956,18229885810,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66523419, 66523419, 66523419, 103729988, 66523419, 66523419, 66523419, 103729988, 62238165, 51386991, 93521077, 93521077, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6051974, 6051974, 6051974, 3805009, 6051974, 6051974, 6051974, 3805009, 6480643, 7893490, 4246458, 4246458, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066300,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72683227, 72683227, 72683227, 114269693, 72683227, 72683227, 72683227, 114269693, 68001176, 56071420, 95608568, 95608568, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5524152, 5524152, 5524152, 3436829, 5524152, 5524152, 5524152, 3436829, 5917782, 7216670, 4148478, 4148478, 2684083, 2217346]⟩,
⟨51492,116008294538,24466834003,0,0,0,0,[121265112, 121265112, 121265112, 121265112, 121265112, 121265112, 102843098, 102843098, 123034663, 123034663, 102843098, 86967597, 86967597, 86967597, 102843098, 86967597, 86967597, 86967597, 102843098, 81365387, 50992808, 95859272, 100449382, 143553642, 171194278],[3234756, 3234756, 3234756, 3234756, 3234756, 3234756, 3842517, 3842517, 3185189, 3185189, 3842517, 4577607, 4577607, 4577607, 3842517, 4577607, 4577607, 4577607, 3842517, 4910946, 7955626, 4137875, 3943752, 2697544, 2222411]⟩,
⟨54930,116437875177,20083210361,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72598464, 72598464, 72598464, 114124660, 72598464, 72598464, 72598464, 114124660, 67921874, 56006959, 95579843, 95579843, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5530903, 5530903, 5530903, 3441874, 5530903, 5530903, 5530903, 3441874, 5924983, 7224967, 4149693, 4149693, 2684254, 2217410]⟩,
⟨51440,116811836068,24673312528,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87644440, 87644440, 87644440, 96196324, 87644440, 87644440, 87644440, 96196324, 81998630, 48038613, 94389068, 100678757, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4543406, 4543406, 4543406, 4123621, 4543406, 4543406, 4543406, 4123621, 4873267, 8453916, 4202598, 3934051, 2705374, 2225357]⟩,
⟨59598,116268187467,19962982579,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72204494, 72204494, 72204494, 113450558, 72204494, 72204494, 72204494, 113450558, 67553281, 55707351, 95446331, 95446331, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5562279, 5562279, 5562279, 3465322, 5562279, 5562279, 5562279, 3465322, 5958455, 7263528, 4155339, 4155339, 2685048, 2217709]⟩,
⟨49350,116843849956,18229897742,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136172112, 136172112, 104585782, 66523419, 66523419, 66523419, 125244702, 66523419, 66523419, 66523419, 125244702, 62238165, 67287453, 93521077, 93521077, 145519516, 171267133],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 2859714, 2859714, 3773687, 6051974, 6051974, 6051974, 3123282, 6051974, 6051974, 6051974, 3123282, 6480643, 5982594, 4246458, 4246458, 2654355, 2221531]⟩,
⟨29424,165600667752,49937040741,0,0,0,0,[191267542, 170456466, 191267542, 170456466, 191267542, 191267542, 161357232, 161357232, 170456466, 170456466, 161357232, 170456466, 170456466, 170456466, 161357232, 170456466, 170456466, 170456466, 161357232, 159476139, 76999731, 108802054, 128742832, 146691258, 173340829],[1979859, 2231326, 1979859, 2231326, 1979859, 1979859, 2382923, 2382923, 2231326, 2231326, 2382923, 2231326, 2231326, 2231326, 2382923, 2231326, 2231326, 2231326, 2382923, 2414262, 5203741, 3627022, 3025295, 2628612, 2196473]⟩,
⟨50208,115317221003,19289414566,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110045958, 69996448, 69996448, 69996448, 115173298, 69996448, 69996448, 69996448, 115173298, 65487472, 56473032, 94698049, 94698049, 144214806, 171646603],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2824264, 2824264, 3583753, 5738128, 5738128, 5738128, 3405396, 5738128, 5738128, 5738128, 3405396, 6146912, 7164980, 4186985, 4186985, 2683019, 2216945]⟩,
⟨47855,116391078887,20050088739,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113965986, 113965986, 136341348, 136341348, 113965986, 72489843, 72489843, 72489843, 113965986, 72489843, 72489843, 72489843, 113965986, 67820250, 55936435, 95543032, 95543032, 144150068, 171602314],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3447393, 3447393, 2855996, 2855996, 3447393, 5539553, 5539553, 5539553, 3447393, 5539553, 5539553, 5539553, 3447393, 5934212, 7234043, 4151249, 4151249, 2684441, 2217481]⟩,
⟨54277,115330175264,19298545577,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70026509, 70026509, 70026509, 109723931, 70026509, 70026509, 70026509, 109723931, 65515597, 54051031, 94708236, 94708236, 143922602, 171446697],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2967491, 2967491, 3594955, 5735734, 5735734, 5735734, 3594955, 5735734, 5735734, 5735734, 3594955, 6144024, 7494919, 4186554, 4186554, 2689438, 2219361]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 108428597078788845 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 108428597078788845 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 108428597078788845 ≤ 110754252439899955 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14619354095,0,200583871],
![0,0,0,0],
![0,44320272327,2060978818,180713103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920914907],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10736710364,0,267248968],
![0,0,0,0],
![214209976015,469138497874,63907736844,1750683871],
![5741764405349,0,0,0],
![40431193459757,0,0,0],
![0,992127330306,69996842320,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1823403174499,116388859885,18202212401,546781041]
  | some i => match i.val with
    | 1 => ![449053924003,131120848652,17060330630,402137544]
    | 3 => ![414342916038,131120857538,17060330630,437540770]
    | 4 => ![414342916038,131120857538,17060330630,437540770]
    | 5 => ![1842475970507,116342468006,18233869874,543907406]
    | 7 => ![2032392774093,116494077173,20113360057,430148001]
    | 9 => ![1826296886353,116011052004,24474723310,482034969]
    | 10 => ![2029779504400,116457573223,20087497061,430716066]
    | 12 => ![1707127861572,116815054981,24673538658,516907258]
    | 13 => ![2017632727974,116287857945,19967288388,433355907]
    | 15 => ![2226311695603,116388885406,18202212401,546781041]
    | 16 => ![3110238935538,146059447117,42775191384,274012940]
    | 17 => ![1949555050491,115336846579,19293566280,448151805]
    | 18 => ![1884704510096,115691708531,19913959250,465850103]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131098768641,17056480605,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92217664, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 4482679, 4312320, 2734895, 2239589]⟩,
⟨67524,131098777525,17056480605,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92217664, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4504210, 4312320, 2737165, 2239589]⟩,
⟨67524,131098777525,17056480605,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92217664, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4504210, 4312320, 2737165, 2239589]⟩,
⟨52162,116322788658,18229885693,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66513931, 66513931, 66513931, 103729988, 66513931, 66513931, 66513931, 103729988, 62229289, 51386991, 93521077, 93521077, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6052836, 6052836, 6052836, 3805009, 6052836, 6052836, 6052836, 3805009, 6481555, 7893490, 4246458, 4246458, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066384,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114255102, 72673740, 72673740, 72673740, 114269693, 72673740, 72673740, 72673740, 114269693, 67992300, 56071420, 95608568, 95608568, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3437336, 5524908, 5524908, 5524908, 3436829, 5524908, 5524908, 5524908, 3436829, 5918588, 7216670, 4148478, 4148478, 2684083, 2217346]⟩,
⟨51492,115991426492,24469728308,0,0,0,0,[121251962, 121251962, 121251962, 121251962, 121251962, 121251962, 102832106, 102832106, 123021513, 123021513, 102832106, 86967597, 86967597, 86967597, 102832106, 86967597, 86967597, 86967597, 102832106, 81365387, 50987922, 95856841, 100452597, 143553052, 171193875],[3235125, 3235125, 3235125, 3235125, 3235125, 3235125, 3842982, 3842982, 3185557, 3185557, 3842982, 4577607, 4577607, 4577607, 3842982, 4577607, 4577607, 4577607, 3842982, 4910946, 7956396, 4137978, 3943616, 2697557, 2222416]⟩,
⟨54930,116437875177,20083210304,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114121840, 72588977, 72588977, 72588977, 114124660, 72588977, 72588977, 72588977, 114124660, 67912997, 56006959, 95579843, 95579843, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441972, 5531658, 5531658, 5531658, 3441874, 5531658, 5531658, 5531658, 3441874, 5925789, 7224967, 4149693, 4149693, 2684254, 2217410]⟩,
⟨51440,116795298863,24668504010,0,0,0,0,[113340054, 113340054, 113340054, 113340054, 113340054, 113340054, 96218644, 96218644, 115109605, 115109605, 96218644, 87619191, 87619191, 87619191, 96218644, 87619191, 87619191, 87619191, 96218644, 81975007, 48048533, 94394005, 100673415, 143198429, 170951265],[3469166, 3469166, 3469166, 3469166, 3469166, 3469166, 4122677, 4122677, 3407612, 3407612, 4122677, 4544682, 4544682, 4544682, 4122677, 4544682, 4544682, 4544682, 4122677, 4874673, 8452197, 4202349, 3934277, 2705348, 2225347]⟩,
⟨59598,116268187467,19962982579,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72195006, 72195006, 72195006, 113450558, 72195006, 72195006, 72195006, 113450558, 67544405, 55707351, 95446331, 95446331, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5563034, 5563034, 5563034, 3465322, 5563034, 5563034, 5563034, 3465322, 5959261, 7263528, 4155339, 4155339, 2685048, 2217709]⟩,
⟨49350,116369198517,18198245294,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 135940310, 135940310, 104407748, 66410177, 66410177, 66410177, 125031501, 66410177, 66410177, 66410177, 125031501, 62132219, 60854564, 93485916, 93485916, 144743417, 171053189],[3210985, 3210985, 3210985, 3210985, 3210985, 3210985, 3504842, 3504842, 2864807, 2864807, 3779880, 6062258, 6062258, 6062258, 3129254, 6062258, 6062258, 6062258, 3129254, 6491525, 6634184, 4248235, 4248235, 2671405, 2224116]⟩,
⟨29424,146034940417,42767318353,0,0,0,0,[206495767, 202924353, 202924353, 206495767, 202924353, 202924353, 174086311, 174086311, 170456466, 202924353, 170456466, 146945235, 146945235, 146945235, 174086311, 146945235, 146945235, 146945235, 170456466, 137479435, 82657239, 111617607, 120778353, 147373810, 173807787],[1809582, 1839006, 1839006, 1809582, 1839006, 1839006, 2187466, 2187466, 2231326, 1839006, 2231326, 2623032, 2623032, 2623032, 2187466, 2623032, 2623032, 2623032, 2231326, 2830993, 4834079, 3529082, 3248391, 2615892, 2190831]⟩,
⟨50208,115317330587,19289414566,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 131204901, 131204901, 109672495, 69986961, 69986961, 69986961, 109672495, 69986961, 69986961, 69986961, 109672495, 65478596, 54028170, 94698049, 94698049, 143919844, 171444810],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3596744, 3596744, 2968843, 2968843, 3596744, 5738883, 5738883, 5738883, 3596744, 5738883, 5738883, 5738883, 3596744, 6147824, 7498184, 4186985, 4186985, 2689499, 2219384]⟩,
⟨47855,115672134895,19909716300,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 126899327, 126899327, 106073521, 72020226, 72020226, 72020226, 106073521, 72020226, 72020226, 72020226, 106073521, 67380884, 52428587, 95387100, 95387100, 143726862, 171312784],[3126502, 3126502, 3126502, 3126502, 3126502, 3126502, 3721935, 3721935, 3076934, 3076934, 3721935, 5576954, 5576954, 5576954, 3721935, 5576954, 5576954, 5576954, 3721935, 5974110, 7729300, 4157844, 4157844, 2693739, 2220979]⟩,
⟨47901,116369173001,18198231946,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 122829393, 122829393, 102671516, 66410177, 66410177, 66410177, 102671516, 66410177, 66410177, 66410177, 102671516, 62132219, 50916547, 93485916, 93485916, 143544441, 171187984],[3240506, 3240506, 3240506, 3240506, 3240506, 3240506, 3849774, 3849774, 3190939, 3190939, 3849774, 6062258, 6062258, 6062258, 3849774, 6062258, 6062258, 6062258, 3849774, 6491525, 7967647, 4248235, 4248235, 2697746, 2222487]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 107141642325953078 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 107141642325953078 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 107141642325953078 ≤ 109421262856634542 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28616190650,0,191741614],
![0,0,0,0],
![719988198888,89514656769,4574145205,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,965006064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264529,0,237566247],
![0,0,0,0],
![0,422118919565,69936617982,1579885379],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,994526370178,60725966131,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,109114747012,26445175517,424417265]
  | some i => match i.val with
    | 1 => ![449053936078,127899869365,17789159384,402136969]
    | 3 => ![414342921272,121839235790,19160535748,437540770]
    | 4 => ![414342921272,127899869365,17789159384,437540770]
    | 5 => ![1380180884469,105744550665,18235437808,538200009]
    | 7 => ![1510947868519,105763286668,18249948401,477101677]
    | 9 => ![1354109265683,104612217431,20655888695,550380960]
    | 10 => ![1509746511832,105744550665,18235437808,477782965]
    | 12 => ![1289632427342,105858611289,20346444611,580506958]
    | 13 => ![1520035165734,105907372244,19207942105,474028096]
    | 15 => ![2541374518433,105738353322,18237260548,477638291]
    | 16 => ![3684894148177,133463688931,47435816615,274012940]
    | 17 => ![2998896945508,105738353322,18237260548,477638291]
    | 18 => ![2546940076324,111886812319,25286034992,390832998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127878312583,17785190965,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150029435, 150029435, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68571692, 47430497, 95998810, 102514535, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2571648, 2571648, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5865975, 8566579, 4131974, 3856413, 2734895, 2239589]⟩,
⟨67524,121818663524,19156344556,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104037680, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3792753, 2737165, 2239589]⟩,
⟨67524,127878312583,17785190965,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 150029435, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68571692, 46574327, 95572722, 102514535, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2623032, 2571648, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5865975, 8728814, 4149994, 3856413, 2737165, 2239589]⟩,
⟨52162,105726592887,18231453371,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 131230166, 74755646, 74755646, 74755646, 131230166, 69940099, 58325957, 101421118, 103010203, 143168014, 170456172],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521767, 2521767, 3339431, 5359104, 5359104, 5359104, 2968287, 5359104, 5359104, 5359104, 2968287, 5742615, 6926498, 3902655, 3835450, 2706016, 2231331]⟩,
⟨53724,105745325847,18245957428,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153120747, 153120747, 117603019, 74803203, 74803203, 74803203, 138487260, 74803203, 74803203, 74803203, 138487260, 69984592, 61551412, 103026319, 103026319, 143557151, 170472289],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2520146, 2520146, 3337336, 5355751, 5355751, 5355751, 2808851, 5355751, 5355751, 5355751, 2808851, 5739072, 6553808, 3834769, 3834769, 2697467, 2231135]⟩,
⟨51492,104594443593,20651514041,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169261567, 169261567, 129783285, 82688391, 82688391, 82688391, 129783285, 82688391, 82688391, 82688391, 129783285, 77361838, 57682883, 101101081, 104752875, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2251234, 2251234, 3000075, 4832226, 4832226, 4832226, 3000075, 4832226, 4832226, 4832226, 3000075, 5178682, 7009265, 3916190, 3767875, 2707721, 2226240]⟩,
⟨54930,105726592887,18231451907,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 138420589, 74755646, 74755646, 74755646, 138420589, 69940099, 61521779, 103010203, 103010203, 143553576, 170456172],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2521767, 2521767, 3339431, 5359104, 5359104, 5359104, 2810316, 5359104, 5359104, 5359104, 2810316, 5742615, 6557226, 3835450, 3835450, 2697546, 2231331]⟩,
⟨51440,105840634983,20342112875,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167185587, 167185587, 126205050, 81674223, 81674223, 81674223, 126205050, 81674223, 81674223, 81674223, 126205050, 76413000, 56092517, 100309609, 105354832, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2285820, 2285820, 3096382, 4892570, 4892570, 4892570, 3096382, 4892570, 4892570, 4892570, 3096382, 5244345, 7213955, 3949663, 3746935, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759648,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159547674, 159547674, 122539164, 77942915, 77942915, 77942915, 138991577, 77942915, 77942915, 77942915, 138991577, 72922053, 61775558, 103137870, 104090333, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2413071, 2413071, 3199068, 5138468, 5138468, 5138468, 2797771, 5138468, 5138468, 5138468, 2797771, 5505132, 6528157, 3830051, 3790921, 2696873, 2222158]⟩,
⟨49350,105720396550,18233287748,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 86967597, 103012227, 103012227, 146623497, 170458197],[3205614, 3205614, 3205614, 3205614, 3205614, 3205614, 3497319, 3497319, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4577607, 3835364, 3835364, 2630100, 2231305]⟩,
⟨29424,133441228339,47427186493,0,0,0,0,[205089584, 205089584, 205089584, 202924353, 202924353, 202924353, 170456466, 170456466, 250671240, 250671240, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 129712150, 135442147, 150026385, 175622505],[1821167, 1821167, 1821167, 1839006, 1839006, 1839006, 2231326, 2231326, 1445636, 1445636, 1445636, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2231326, 1839006, 2414262, 3405396, 3001638, 2875751, 2571699, 2168903]⟩,
⟨50208,105720396550,18233280424,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 98252706, 103012227, 103012227, 147984993, 170458197],[3205614, 3205614, 3205614, 3205614, 3205614, 3205614, 3497319, 3497319, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4036653, 3835364, 3835364, 2605709, 2231305]⟩,
⟨47855,111867856766,25280919379,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156024360, 156024360, 170456466, 200323997, 153857061, 97863152, 97863152, 97863152, 184248580, 97863152, 97863152, 97863152, 170456466, 91559083, 87104876, 110841080, 110841080, 146640059, 173305802],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2471770, 2471770, 2231326, 1870427, 2507878, 4053128, 4053128, 4053128, 2064671, 4053128, 4053128, 4053128, 2231326, 4345598, 4570671, 3556094, 3556094, 2629737, 2196897]⟩,
⟨67749,109096241765,26439751814,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 202924353, 202924353, 148247970, 100627164, 100627164, 100627164, 148247970, 100627164, 100627164, 100627164, 148247970, 95113313, 65889612, 105185297, 112128501, 144080535, 171554744],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3644793, 3644793, 1839006, 1839006, 2601328, 3936233, 3936233, 3936233, 2601328, 3936233, 3936233, 3936233, 2601328, 4169423, 6109529, 3752833, 3511311, 2685969, 2218055]⟩]  -- adjusted tangent
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 112393560971511626 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 112393560971511626 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 112393560971511626 ≤ 114870038617532313 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,384931182],
![0,0,0,0],
![0,40468009816,1768404278,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1010095463],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![293098829920,364285981869,52388651099,2326736423],
![2810445872771,0,0,0],
![40186333257628,0,0,0],
![0,1144133497559,72652087653,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,109114747012,26445175280,424417265]
  | some i => match i.val with
    | 1 => ![449053924003,127952967309,17777144661,402136946]
    | 3 => ![414342921044,120959148601,19359677907,437541413]
    | 4 => ![414342920156,127952967309,17777144661,437541413]
    | 5 => ![1380180871372,105744345085,18235438083,524693522]
    | 7 => ![1510947868519,105763286668,18249948650,477101402]
    | 9 => ![1354109258888,103732183936,20655888610,535643274]
    | 10 => ![1509746511832,105744345085,18235438083,477508455]
    | 12 => ![1289632427342,104978524100,20346444374,562722740]
    | 13 => ![1520035165734,105907372244,19207942381,474028096]
    | 15 => ![2274653507211,105744345085,18235438083,477508455]
    | 16 => ![3392039391441,154078295471,50241548243,332468804]
    | 17 => ![2968263779840,105744345085,18235438083,477508455]
    | 18 => ![2743560481200,111886812319,25286034755,390832998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127931401902,17773178193,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 75503834, 79894998, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6293712, 6293712, 6293712, 6030563, 6293712, 6293712, 6293712, 6030563, 6740623, 11067780, 5307264, 5003375, 2942546, 2395757]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 74895261, 81652668, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6219144, 11334972, 5349380, 4893853, 2944815, 2395757]⟩,
⟨67524,127931401902,17773178193,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 74895261, 79894998, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6293712, 6293712, 6293712, 6214145, 6293712, 6293712, 6293712, 6214145, 6740623, 11334972, 5349380, 5003375, 2944815, 2395757]⟩,
⟨52162,105726387340,18231453646,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161095917],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4968150, 4968149, 2913667, 2387276]⟩,
⟨53724,105745325847,18245957677,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 80420122, 80420127, 134105471, 161112033],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2900893, 2900893, 4024905, 6135125, 6135125, 6135125, 4024905, 6135125, 6135125, 6135125, 4024905, 6573409, 7951041, 4967191, 4967190, 2905118, 2387008]⟩,
⟨51492,103714553056,20651513956,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 82791310, 83092329, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5459667, 5459667, 5459667, 4433146, 5459667, 5459667, 5459667, 4433146, 5848990, 8619093, 4826102, 4808191, 2915372, 2380481]⟩,
⟨54930,105726387340,18231452182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 80404006, 80404010, 134101896, 161095917],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2903032, 2903032, 4027725, 6139443, 6139443, 6139443, 4027725, 6139443, 6139443, 6139443, 4027725, 6578541, 7955712, 4968150, 4968149, 2905196, 2387276]⟩,
⟨51440,104960690759,20342112638,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 81660865, 82748639, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5540435, 5540435, 5540435, 4620408, 5540435, 5540435, 5540435, 4620408, 5935153, 8924853, 4893365, 4828641, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759923,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 81484136, 81484140, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2759695, 2759695, 4003577, 5850013, 5850013, 5850013, 4003577, 5850013, 5850013, 5850013, 4003577, 6266930, 7915709, 4903880, 4903880, 2904524, 2374853]⟩,
⟨49350,105726387340,18231465579,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69859219, 80404006, 80404010, 136378108, 161095917],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5749057, 4968150, 4968149, 2855189, 2387276]⟩,
⟨29424,154052486155,50232462346,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 146945235, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 97420311, 115952188, 115952192, 139703227, 165652697],[1839006, 1839006, 1445636, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2623032, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4071856, 3383579, 3383578, 2782137, 2311359]⟩,
⟨50208,105726387340,18231458255,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 86967597, 80404006, 80404010, 138442155, 161095917],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4577607, 4968150, 4968149, 2809842, 2387276]⟩,
⟨47855,111867856766,25280919142,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156024360, 156024360, 146945235, 181501020, 139400239, 88667696, 88667696, 88667696, 146945235, 88667696, 88667696, 88667696, 166936088, 82955971, 81425132, 88234882, 88234887, 137773482, 164332492],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2471770, 2471770, 2623032, 2097871, 2788793, 4491701, 4491701, 4491701, 2623032, 4491701, 4491701, 4491701, 2289977, 4816304, 4907391, 4513571, 4513571, 2824533, 2333354]⟩,
⟨67749,109096241765,26439751577,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 158117784, 158117784, 108291193, 92466643, 92466643, 92466643, 108291193, 92466643, 92466643, 92466643, 108291193, 86510200, 55360091, 88624718, 89522308, 134628855, 162181144],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3644793, 3644793, 2436893, 2436893, 3644793, 4299739, 4299739, 4299739, 3644793, 4299739, 4299739, 4299739, 3644793, 4604823, 7308222, 4493873, 4448517, 2893619, 2369196]⟩]  -- adjusted tangent
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 106609012758232275 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 106609012758232275 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 106609012758232275 ≤ 109085490404252962 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42992153841,0,221477884],
![0,0,0,0],
![787420532709,84023988312,5987939465,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893491397],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566246],
![0,0,0,0],
![0,423007796986,68408527472,1644485272],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,994884876261,62025721865,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1319956038204,103354751093,27567932790,451473477]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700205,402136946]
    | 3 => ![414342921272,122973432010,18903891314,437540839]
    | 4 => ![414342921272,133138879075,16603700205,437540839]
    | 5 => ![1066035434027,96853279711,16823466074,568778589]
    | 7 => ![1159060991170,96861310114,16829096913,519178928]
    | 9 => ![1046604164656,94996409907,17796694212,579173247]
    | 10 => ![1158657780891,96854439413,16823242737,519434173]
    | 12 => ![1003826429521,95538221297,17362629208,605105194]
    | 13 => ![1180055722742,97238104648,21040211869,509640590]
    | 15 => ![2641796952095,96853279711,16823466074,519416623]
    | 16 => ![3327569744976,128697717398,46022022356,332468804]
    | 17 => ![2436506039767,96853279711,16823466074,519416623]
    | 18 => ![2459064669818,106446636448,26915761868,390832998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924357,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2546127, 2546127, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5802397, 8566579, 4131974, 3917465, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2289034, 2289034, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3809420, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924357,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 146945235, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2623032, 2546127, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5802397, 8728814, 4149994, 3917465, 2737165, 2239589]⟩,
⟨52162,96836766269,16819711004,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 3955171, 3907142, 2712630, 2235522]⟩,
⟨53724,96844795367,16825336749,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2520934, 2520934, 3338355, 5357351, 5357351, 5357351, 2978204, 5357351, 5357351, 5357351, 2978204, 5740795, 6952318, 3906878, 3906878, 2706548, 2235418]⟩,
⟨51492,94980198103,17792784018,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2412786, 2412786, 3198701, 5137891, 5137891, 5137891, 3143083, 5137891, 5137891, 5137891, 3143083, 5504510, 7309326, 3965259, 3861428, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486239,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2521589, 2521589, 3339200, 5358687, 5358687, 5358687, 2978696, 5358687, 5358687, 5358687, 2978696, 5742225, 6953598, 3907153, 3907153, 2706574, 2235527]⟩,
⟨51440,95521921479,17358782175,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2461301, 2461301, 3261350, 5236341, 5236341, 5236341, 3209582, 5236341, 5236341, 5236341, 3209582, 5610508, 7459884, 3987467, 3881816, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 170456466, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2231326, 2100002, 2952606, 4496056, 4496056, 4496056, 2952606, 4496056, 4496056, 4496056, 2952606, 4821102, 6889245, 3895978, 3724547, 2705176, 2225282]⟩,
⟨49350,96836766269,16819722937,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 3907142, 3907142, 2612854, 2235522]⟩,
⟨29424,128676031010,46013621896,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 207424264, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127940361, 133744945, 149596864, 175328655],[1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1801932, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3529239, 3047773, 2913038, 2578855, 2172454]⟩,
⟨50208,96836766269,16819715614,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 89634407, 101315025, 101315025, 146945235, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4442853, 3907142, 3907142, 2623032, 2235522]⟩,
⟨47855,106428564620,26910381515,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159225322, 159225322, 202924353, 202924353, 169539068, 107837936, 107837936, 107837936, 202924353, 107837936, 107837936, 107837936, 202924353, 100891321, 90190826, 112524221, 112524221, 147012364, 173560510],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2418441, 2418441, 1839006, 1839006, 2246610, 3660560, 3660560, 3660560, 1839006, 3660560, 3660560, 3660560, 1839006, 3925061, 4414737, 3497545, 3497545, 2621914, 2193819]⟩,
⟨67749,103337181525,27562326701,0,0,0,0,[128574374, 128574374, 128574374, 128574374, 128574374, 128574374, 96008860, 96008860, 202924353, 225117438, 139707891, 94830363, 94830363, 94830363, 139707891, 94830363, 94830363, 94830363, 139707891, 94830363, 62093928, 103296311, 113248567, 143622603, 171241457],[3030014, 3030014, 3030014, 3030014, 3030014, 3030014, 4131549, 4131549, 1839006, 1656165, 2782034, 4181389, 4181389, 4181389, 2782034, 4181389, 4181389, 4181389, 2782034, 4181389, 6495458, 3823350, 3472349, 2696029, 2221841]⟩]  -- adjusted tangent
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 109527609736574318 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 109527609736574318 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 109527609736574318 ≤ 112004087382595005 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28616190650,0,191741614],
![0,0,0,0],
![719988198888,89514656769,4574145205,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,965006064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264529,0,237566247],
![0,0,0,0],
![0,422118919565,69936617982,1579885379],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,994526370178,60725966131,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939715859,106619338475,21601405409,458841332]
  | some i => match i.val with
    | 1 => ![449053936078,127899869365,17789159384,402136969]
    | 3 => ![414342921272,121839235790,19160535748,437540770]
    | 4 => ![414342921272,127899869365,17789159384,437540770]
    | 5 => ![1380180884469,105744550665,18235437808,538200009]
    | 7 => ![1510947868519,105763286668,18249948401,477101677]
    | 9 => ![1354109265683,104612217431,20655888695,550380960]
    | 10 => ![1509746511832,105744550665,18235437808,477782965]
    | 12 => ![1289632427342,105858611289,20346444611,580506958]
    | 13 => ![1520035165734,105907372244,19207942105,474028096]
    | 15 => ![2541374518433,105738353322,18237260548,477638291]
    | 16 => ![3366659180600,132511820780,45437073497,332468804]
    | 17 => ![2176678920826,105738353322,18237260548,477638291]
    | 18 => ![2117304011593,108275414975,19911272019,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127878312583,17785190965,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150029435, 146945235, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68571692, 47430497, 95998810, 102514535, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2571648, 2623032, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5865975, 8566579, 4131974, 3856413, 2734895, 2239589]⟩,
⟨67524,121818663524,19156344556,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104037680, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3792753, 2737165, 2239589]⟩,
⟨67524,127878312583,17785190965,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 129133695, 150029435, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68571692, 46574327, 95572722, 102514535, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3014346, 2571648, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5865975, 8728814, 4149994, 3856413, 2737165, 2239589]⟩,
⟨52162,105726592887,18231453371,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 131230166, 74755646, 74755646, 74755646, 131230166, 69940099, 58325957, 101421118, 103010203, 143168014, 170456172],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521767, 2521767, 3339431, 5359104, 5359104, 5359104, 2968287, 5359104, 5359104, 5359104, 2968287, 5742615, 6926498, 3902655, 3835450, 2706016, 2231331]⟩,
⟨53724,105745325847,18245957428,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153120747, 146945235, 117603019, 74803203, 74803203, 74803203, 129133695, 74803203, 74803203, 74803203, 138487260, 69984592, 61551412, 103026319, 103026319, 143557151, 170472289],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2520146, 2623032, 3337336, 5355751, 5355751, 5355751, 3014346, 5355751, 5355751, 5355751, 2808851, 5739072, 6553808, 3834769, 3834769, 2697467, 2231135]⟩,
⟨51492,104594443593,20651514041,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 146945235, 146945235, 129783285, 82688391, 82688391, 82688391, 129783285, 82688391, 82688391, 82688391, 129783285, 77361838, 57682883, 101101081, 104752875, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2623032, 2623032, 3000075, 4832226, 4832226, 4832226, 3000075, 4832226, 4832226, 4832226, 3000075, 5178682, 7009265, 3916190, 3767875, 2707721, 2226240]⟩,
⟨54930,105726592887,18231451907,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 138420589, 74755646, 74755646, 74755646, 138420589, 69940099, 61521779, 103010203, 103010203, 143553576, 170456172],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2521767, 2521767, 3339431, 5359104, 5359104, 5359104, 2810316, 5359104, 5359104, 5359104, 2810316, 5742615, 6557226, 3835450, 3835450, 2697546, 2231331]⟩,
⟨51440,105840634983,20342112875,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167185587, 167185587, 126205050, 81674223, 81674223, 81674223, 126205050, 81674223, 81674223, 81674223, 126205050, 76413000, 56092517, 100309609, 105354832, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2285820, 2285820, 3096382, 4892570, 4892570, 4892570, 3096382, 4892570, 4892570, 4892570, 3096382, 5244345, 7213955, 3949663, 3746935, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759648,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159547674, 159547674, 122539164, 77942915, 77942915, 77942915, 138991577, 77942915, 77942915, 77942915, 138991577, 72922053, 61775558, 103137870, 104090333, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2413071, 2413071, 3199068, 5138468, 5138468, 5138468, 2797771, 5138468, 5138468, 5138468, 2797771, 5505132, 6528157, 3830051, 3790921, 2696873, 2222158]⟩,
⟨49350,105720396550,18233287748,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 86967597, 103012227, 103012227, 146623497, 170458197],[3205614, 3205614, 3205614, 3205614, 3205614, 3205614, 3497319, 3497319, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4577607, 3835364, 3835364, 2630100, 2231305]⟩,
⟨29424,132489514813,45428768059,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 201515843, 201515843, 202924353, 202924353, 170456466, 163905819, 163905819, 163905819, 202924353, 163905819, 163905819, 163905819, 202924353, 153347469, 107323812, 125805722, 133222206, 149079381, 174974626],[1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 1856025, 1856025, 1839006, 1839006, 2231326, 2340462, 2340462, 2340462, 1839006, 2340462, 2340462, 2340462, 1839006, 2516368, 3678444, 3107567, 2924523, 2587476, 2176732]⟩,
⟨50208,105720396550,18233280424,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77972128, 103012227, 103012227, 145538235, 170458197],[3205614, 3205614, 3205614, 3205614, 3205614, 3205614, 3497319, 3497319, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5136447, 3835364, 3835364, 2653943, 2231305]⟩,
⟨47855,108257046072,19907029505,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 164266129, 164266129, 126163131, 80247996, 80247996, 80247996, 151084244, 80247996, 80247996, 80247996, 151084244, 75078647, 76507608, 104871499, 104871499, 145361547, 172317469],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2334459, 2334459, 3097556, 4978946, 4978946, 4978946, 2554075, 4978946, 4978946, 4978946, 2554075, 5336689, 5237798, 3763748, 3763748, 2657825, 2208839]⟩,
⟨60285,106601238593,21596807744,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 175604790, 134871691, 85787211, 85787211, 85787211, 141483622, 85787211, 85787211, 85787211, 141483622, 80261041, 62883161, 103689087, 106748677, 143717820, 171306598],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2231326, 2169117, 2888284, 4647842, 4647842, 4647842, 2743022, 4647842, 4647842, 4647842, 2743022, 4978043, 6414397, 3806739, 3698450, 2693937, 2221054]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 108312513686991646 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 108312513686991646 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 108312513686991646 ≤ 110705430055209105 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,55776685184,0,1311619013],
![0,0,0,0],
![35129398005,33009346053,1824340808,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11035563279,0,272457529],
![0,0,0,0],
![398440730161,468497660695,64738776317,1649552641],
![5867034364496,0,0,0],
![40305923500610,0,0,0],
![0,993742570821,69165802847,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![881418092329,93102194474,24243853777,534667341]
  | some i => match i.val with
    | 1 => ![449053933100,130075052615,17296968896,402136946]
    | 3 => ![414342916128,120137187831,19545663933,437540770]
    | 4 => ![414342916038,129085018038,17520989197,437540770]
    | 5 => ![763265975467,89319865919,17296968896,662284064]
    | 7 => ![835987963020,87953564638,18149167536,564029692]
    | 9 => ![749996640143,89319865919,17296968896,662284064]
    | 10 => ![822792695960,86413396914,18526924752,574050208]
    | 12 => ![725767143630,89319865919,17296968896,662284064]
    | 13 => ![850368143758,87235338469,23154321773,554735543]
    | 15 => ![2101898163933,86922507584,18179501262,560915558]
    | 16 => ![2558009241469,124567304574,43011829033,274012940]
    | 17 => ![1752121568145,86922507584,18179501262,560915558]
    | 18 => ![1580556953780,100282175427,23008919661,393281894]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130053142488,17293080430,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 90383962, 93140674, 141853527, 169960505],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 3038266, 3038266, 6627431, 6436517, 6436517, 6436517, 6627431, 6436517, 6436517, 6436517, 6627431, 6890662, 11067780, 4404977, 4265680, 2734895, 2239589]⟩,
⟨67524,120116892053,19541410180,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 89957874, 95638229, 141750234, 169960505],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2939431, 2939431, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6740624, 11334972, 4426508, 4147223, 2737165, 2239589]⟩,
⟨67524,129063268736,17517064341,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 129782668, 129782668, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59317815, 36044806, 89957874, 93389486, 141750234, 169960505],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 3000089, 3000089, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6811434, 11334972, 4426508, 4253107, 2737165, 2239589]⟩,
⟨52162,89304576236,17293136908,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 93140674, 93140674, 142547760, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 3038266, 3038266, 5430432, 6436517, 6436517, 6436517, 5430432, 6436517, 6436517, 6436517, 5430432, 6890662, 9548010, 4265680, 4265680, 2719643, 2239589]⟩,
⟨53724,87938496903,18145192934,0,0,0,0,[104248380, 104248380, 104248380, 104248380, 104248380, 104248380, 75946282, 75946282, 133996951, 133996951, 77895838, 65460776, 65460776, 65460776, 77895838, 65460776, 65460776, 65460776, 77895838, 61243975, 44449042, 94087184, 94087184, 142764166, 170654171],[3785424, 3785424, 3785424, 3785424, 3785424, 3785424, 5276644, 5276644, 2907502, 2907502, 5141726, 6149654, 6149654, 6149654, 5141726, 6149654, 6149654, 6149654, 5141726, 6589269, 9154902, 4217852, 4217852, 2714889, 2228937]⟩,
⟨51492,89304576236,17293139879,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 115173298, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 93084814, 93140674, 142508273, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 3405396, 3038266, 5489079, 6436517, 6436517, 6436517, 5489079, 6436517, 6436517, 6436517, 5489079, 6890662, 9621415, 4268502, 4265680, 2720511, 2239589]⟩,
⟨54930,86398579370,18522891501,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 136531224, 136531224, 77163541, 66698831, 66698831, 66698831, 77163541, 66698831, 66698831, 66698831, 77163541, 62402278, 44123568, 93978406, 94506747, 142724900, 170627307],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2851825, 2851825, 5192405, 6036046, 6036046, 6036046, 5192405, 6036046, 6036046, 6036046, 5192405, 6463787, 9222117, 4223349, 4196652, 2715751, 2229262]⟩,
⟨51440,89304576236,17293132529,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 92787390, 93140674, 142436171, 169960505],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 3038266, 3038266, 5596167, 6436517, 6436517, 6436517, 5596167, 6436517, 6436517, 6436517, 5596167, 6890662, 9763989, 4283531, 4265680, 2722095, 2239589]⟩,
⟨59598,87220387406,23149498249,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 167575211, 167575211, 78693875, 81864582, 81864582, 81864582, 78693875, 81864582, 81864582, 81864582, 78693875, 76591094, 44803734, 94316901, 99646252, 142806958, 170683447],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2279329, 2279329, 5086498, 4881243, 4881243, 4881243, 5086498, 4881243, 4881243, 4881243, 5086498, 5232021, 9081652, 4206245, 3977717, 2713949, 2228583]⟩,
⟨49350,86907607338,18175537845,0,0,0,0,[104849243, 104849243, 104849243, 104849243, 104849243, 104849243, 112174339, 112174339, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 75673589, 94120875, 94120875, 146531265, 170456466],[3764522, 3764522, 3764522, 3764522, 3764522, 3764522, 3509716, 3509716, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5295516, 4216150, 4216150, 2632127, 2231326]⟩,
⟨29424,124546289149,43003917562,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 171512320, 170456466, 170456466, 170456466, 173461876, 146945235, 146945235, 146945235, 173461876, 146945235, 146945235, 146945235, 173461876, 137479435, 86923885, 115278700, 121701362, 147888561, 174159946],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2218568, 2231326, 2231326, 2231326, 2195011, 2623032, 2623032, 2623032, 2195011, 2623032, 2623032, 2623032, 2195011, 2830993, 4580208, 3402444, 3222536, 2607316, 2186576]⟩,
⟨50208,86907607338,18175530521,0,0,0,0,[104849243, 104849243, 104849243, 104849243, 104849243, 104849243, 112174339, 112174339, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67046107, 94120875, 94120875, 145490399, 170940706],[3764522, 3764522, 3764522, 3764522, 3764522, 3764522, 3509716, 3509716, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 6004510, 4216150, 4216150, 2654994, 2225475]⟩,
⟨47855,100265104980,23004173952,0,0,0,0,[146197159, 146197159, 146197159, 146197159, 146197159, 146197159, 117267202, 117267202, 166599748, 166599748, 119216758, 81388044, 81388044, 81388044, 119216758, 81388044, 81388044, 81388044, 119216758, 76145253, 62814348, 99484758, 99484758, 144979856, 172170001],[2639467, 2639467, 2639467, 2639467, 2639467, 2639467, 3346743, 3346743, 2295581, 2295581, 3292133, 4909598, 4909598, 4909598, 3292133, 4909598, 4909598, 4909598, 3292133, 5262875, 6421464, 3984547, 3984547, 2666211, 2210621]⟩,
⟨60285,93086290374,24238826861,0,0,0,0,[109913530, 109913530, 109913530, 109913530, 109913530, 109913530, 78467481, 78467481, 174884594, 174884594, 80417037, 85435395, 85435395, 85435395, 80417037, 85435395, 85435395, 85435395, 80417037, 79931885, 45569602, 94698049, 100856361, 142899357, 170746660],[3588359, 3588359, 3588359, 3588359, 3588359, 3588359, 5102166, 5102166, 2177820, 2177820, 4967374, 4668775, 4668775, 4668775, 4967374, 4668775, 4668775, 4668775, 4967374, 5000823, 8923489, 4186985, 3926540, 2711919, 2227820]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 100369840408383592 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 100369840408383592 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 100369840408383592 ≤ 102762756776601051 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42467041566,0,390316212],
![0,0,0,0],
![0,36387872933,3180515720,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962823508],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272075547],
![0,0,0,0],
![360531163741,469993309960,65254153702,1623902766],
![5784887057209,0,0,0],
![40388070807897,0,0,0],
![0,993054116965,68066165552,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218560525643,98174154356,23252343831,492695993]
  | some i => match i.val with
    | 1 => ![449053924003,133486447303,16525053737,402136946]
    | 3 => ![414342940797,123295182729,18831087013,437540925]
    | 4 => ![414342940797,133486447303,16525053737,437540925]
    | 5 => ![1066035406800,96853624323,16823326280,571110273]
    | 7 => ![1159061011271,96861310114,16829097212,519178491]
    | 9 => ![1046604164656,95427390461,17796694149,581957793]
    | 10 => ![1158657774096,96854294022,16823242491,519403581]
    | 12 => ![1003826429521,96063323408,17362629166,605838003]
    | 13 => ![1180055715947,97238104648,21040211979,509369085]
    | 15 => ![2385147766371,96853624323,16823326280,519395478]
    | 16 => ![2967260567671,134339115390,44742734654,274012940]
    | 17 => ![2042433131642,96853624323,16823326280,519395478]
    | 18 => ![1875847482909,105080746376,21258787040,404993190]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133463983015,16521290664,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582637, 64582637, 64582637, 63016956, 64582637, 64582637, 64582637, 63016956, 60422404, 36900977, 89375579, 94362006, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6239846, 6239846, 6239846, 6400655, 6239846, 6239846, 6239846, 6400655, 6684029, 11067780, 4455931, 4203966, 2734895, 2239589]⟩,
⟨67524,123274373952,18826949338,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88949492, 96923245, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 4477462, 4092878, 2737165, 2239589]⟩,
⟨67524,133463983015,16521290664,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582637, 64582637, 64582637, 61090620, 64582637, 64582637, 64582637, 61090620, 60422404, 36044806, 88949492, 94362006, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6239846, 6239846, 6239846, 6606957, 6239846, 6239846, 6239846, 6606957, 6684029, 11334972, 4477462, 4203966, 2737165, 2239589]⟩,
⟨52162,96837110824,16819571232,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93556132, 94693288, 142866985, 170291787],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4244687, 4187226, 2712630, 2234070]⟩,
⟨53724,96844795367,16825337048,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239150, 134239150, 87079766, 65568007, 65579103, 65579103, 87079766, 65579103, 65579103, 65579103, 87079766, 61354680, 47595822, 94698049, 94699698, 143143811, 170298196],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2902181, 2902181, 4571939, 6138734, 6137726, 6137726, 4571939, 6137726, 6137726, 6137726, 4571939, 6576500, 8535252, 4186985, 4186915, 2706548, 2233963]⟩,
⟨51492,95411108646,17792783955,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140730505, 140730505, 80838806, 68750290, 68750290, 68750290, 80838806, 68750290, 68750290, 68750290, 80838806, 64321588, 44821994, 93317607, 95774377, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2759568, 2759568, 4942278, 5849756, 5849756, 5849756, 4942278, 5849756, 5849756, 5849756, 4942278, 6266658, 9077882, 4256739, 4141465, 2713900, 2228565]⟩,
⟨54930,96837780415,16819485993,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134199874, 134199874, 87057389, 65559916, 65559916, 65559916, 87057389, 65559916, 65559916, 65559916, 87057389, 61336729, 47585877, 94693099, 94693195, 143142611, 170291694],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2903044, 2903044, 4573070, 6139472, 6139472, 6139472, 4573070, 6139472, 6139472, 6139472, 4573070, 6578570, 8537136, 4187235, 4187230, 2706574, 2234071]⟩,
⟨51440,96046938289,17358782133,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327693, 67327693, 67327693, 78464793, 67327693, 67327693, 67327693, 78464793, 62990630, 43766851, 92792497, 95292275, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5978940, 5978940, 5978940, 5102352, 5978940, 5978940, 5978940, 5102352, 6403359, 9298719, 4283273, 4161854, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731879,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380539, 79380539, 79380539, 88244898, 79380539, 79380539, 79380539, 88244898, 74267066, 48113672, 94955765, 99376851, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2490692, 2490692, 4513065, 5038978, 5038978, 5038978, 4513065, 5038978, 5038978, 5038978, 4513065, 5398015, 8440916, 4176086, 3989111, 2705176, 2225282]⟩,
⟨49350,96837110824,16819583165,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 77838095, 94693288, 94693288, 146792403, 170291787],[3485860, 3485860, 3485860, 3485860, 3485860, 3485860, 3801785, 3801785, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5145722, 4187226, 4187226, 2626390, 2234070]⟩,
⟨29424,134316512590,44734542007,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 187428383, 187428383, 170456466, 202924353, 170456466, 157062778, 157062778, 157062778, 187428383, 157062778, 157062778, 157062778, 187428383, 146945235, 92196308, 116894228, 125702499, 148524655, 174595120],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2026249, 2026249, 2231326, 1839006, 2231326, 2454470, 2454470, 2454470, 2026249, 2454470, 2454470, 2454470, 2026249, 2623032, 4313399, 3357191, 3110459, 2596718, 2181317]⟩,
⟨50208,96837110824,16819575842,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69384803, 94693288, 94693288, 145772552, 170291787],[3485860, 3485860, 3485860, 3485860, 3485860, 3485860, 3801785, 3801785, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5792138, 4187226, 4187226, 2648795, 2234070]⟩,
⟨47855,105062896429,21254325630,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 163956774, 163956774, 125925524, 80096893, 80096893, 80096893, 126858851, 80096893, 80096893, 80096893, 126858851, 74937275, 65275852, 99619615, 99619615, 145276826, 172373168],[2718066, 2718066, 2718066, 2718066, 2718066, 2718066, 3078068, 3078068, 2339613, 2339613, 3104212, 4989403, 4989403, 4989403, 3078068, 4989403, 4989403, 4989403, 3078068, 5346472, 6168647, 3978844, 3978844, 2659686, 2208166]⟩,
⟨60285,98157426345,23247477981,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 158639301, 158639301, 90381773, 86630542, 86630542, 86630542, 90381773, 86630542, 86630542, 86630542, 90381773, 81050045, 49063418, 95428422, 101833796, 143320870, 171035031],[3306675, 3306675, 3306675, 3306675, 3306675, 3306675, 4405088, 4405088, 2428204, 2428204, 4405088, 4597663, 4597663, 4597663, 4405088, 4597663, 4597663, 4597663, 4405088, 4929709, 8276425, 4156096, 3885202, 2702658, 2224335]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 103013634396343663 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 103013634396343663 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 103013634396343663 ≤ 105406550764561122 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42466705125,0,390316212],
![0,0,0,0],
![0,36387750125,3180599524,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962836427],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![360531163741,469968856507,65258439715,1623687336],
![5787366504086,0,0,0],
![40385591361020,0,0,0],
![0,993078693225,68061857128,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640266048,530344826]
  | some i => match i.val with
    | 1 => ![449053924003,133486718630,16524992626,402136946]
    | 3 => ![414342945708,123295433900,18831030600,437540925]
    | 4 => ![414342945708,133486718630,16524992626,437540925]
    | 5 => ![1066035406800,96854360016,16823242703,569929090]
    | 7 => ![1159060989081,96861310114,16829096853,519178177]
    | 9 => ![1046604164656,95427726902,17796694178,580776610]
    | 10 => ![1158657774096,96854360016,16823242703,519382060]
    | 12 => ![1003826429521,96063659849,17362629513,604657721]
    | 13 => ![1180055715947,97238104648,21040211889,508578566]
    | 15 => ![1661196158713,96854360016,16823242703,519382060]
    | 16 => ![2237787506835,128697717398,33352081075,274012940]
    | 17 => ![1380696968370,96854360016,16823242703,519382060]
    | 18 => ![1346749616376,97754648168,17446588976,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133464254297,16521229563,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582711, 64582711, 64582711, 63016956, 64582711, 64582711, 64582711, 63016956, 60422472, 36900977, 89406015, 94366792, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6239839, 6239839, 6239839, 6400655, 6239839, 6239839, 6239839, 6400655, 6684022, 11067780, 4454393, 4203724, 2734895, 2239589]⟩,
⟨67524,123274625082,18826892935,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88979928, 96928036, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 4475924, 4092675, 2737165, 2239589]⟩,
⟨67524,133464254297,16521229563,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582711, 64582711, 64582711, 61090620, 64582711, 64582711, 64582711, 61090620, 60422472, 36044806, 88979928, 94366792, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6239839, 6239839, 6239839, 6606957, 6239839, 6239839, 6239839, 6606957, 6684022, 11334972, 4475924, 4203724, 2737165, 2239589]⟩,
⟨52162,96837846398,16819487670,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93586568, 94698049, 142866985, 170291762],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4243149, 4186985, 2712630, 2234070]⟩,
⟨53724,96844795367,16825336689,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239712, 134239712, 87079766, 65579378, 65579378, 65579378, 87079766, 65579378, 65579378, 65579378, 87079766, 61354937, 47595822, 94704551, 94704551, 143143811, 170298264],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2902169, 2902169, 4571939, 6137701, 6137701, 6137701, 4571939, 6137701, 6137701, 6137701, 4571939, 6576470, 8535252, 4186710, 4186710, 2706548, 2233962]⟩,
⟨51492,95411445033,17792783984,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140731067, 140731067, 80838806, 68750564, 68750564, 68750564, 80838806, 68750564, 68750564, 68750564, 80838806, 64321845, 44821994, 93348042, 95779231, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2759555, 2759555, 4942278, 5849732, 5849732, 5849732, 4942278, 5849732, 5849732, 5849732, 4942278, 6266632, 9077882, 4255201, 4141260, 2713900, 2228565]⟩,
⟨54930,96837846398,16819486205,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134200436, 134200436, 87057389, 65560191, 65560191, 65560191, 87057389, 65560191, 65560191, 65560191, 87057389, 61336986, 47585877, 94698049, 94698049, 143142611, 170291762],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2903031, 2903031, 4573070, 6139443, 6139443, 6139443, 4573070, 6139443, 6139443, 6139443, 4573070, 6578541, 8537136, 4186985, 4186985, 2706574, 2234070]⟩,
⟨51440,96047274676,17358782480,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327967, 67327967, 67327967, 78464793, 67327967, 67327967, 67327967, 78464793, 62990887, 43766851, 92822933, 95297129, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5978915, 5978915, 5978915, 5102352, 5978915, 5978915, 5978915, 5102352, 6403332, 9298719, 4281735, 4161649, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731789,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380814, 79380814, 79380814, 88244898, 79380814, 79380814, 79380814, 88244898, 74267323, 48113672, 94986201, 99381704, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2490692, 2490692, 4513065, 5038959, 5038959, 5038959, 4513065, 5038959, 5038959, 5038959, 4513065, 5397994, 8440916, 4174799, 3988905, 2705176, 2225282]⟩,
⟨49350,96837846398,16819499603,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 114946476, 65560191, 65560191, 65560191, 114946476, 61336986, 59981333, 94698049, 94698049, 144638066, 170291762],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3413286, 6139443, 6139443, 6139443, 3413286, 6578541, 6734903, 4186985, 4186985, 2673720, 2234070]⟩,
⟨29424,128676031010,33345738775,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 146945235, 202924353, 245088060, 146945235, 119731522, 119731522, 119731522, 146945235, 119731522, 119731522, 119731522, 146945235, 112018753, 74203354, 107970169, 113056111, 146353888, 173110023],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2623032, 2623032, 1839006, 1491634, 2623032, 3277714, 3277714, 3277714, 2623032, 3277714, 3277714, 3277714, 2623032, 3515128, 5403089, 3655960, 3479043, 2636024, 2199262]⟩,
⟨50208,96837846398,16819492279,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 99379763, 99379763, 134200436, 134200436, 99379763, 65560191, 65560191, 65560191, 99379763, 65560191, 65560191, 65560191, 99379763, 61336986, 53062623, 94698049, 94698049, 143803356, 170291762],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3988988, 3988988, 2903031, 2903031, 3988988, 6139443, 6139443, 6139443, 3988988, 6139443, 6139443, 6139443, 3988988, 6578541, 7636067, 4186985, 4186985, 2692058, 2234070]⟩,
⟨47855,97737988304,17442746835,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 97495815, 97495815, 138382304, 138382304, 97495815, 67603136, 67603136, 67603136, 97495815, 67603136, 67603136, 67603136, 97495815, 63248330, 52225292, 95390380, 95390380, 143702335, 170456466],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 4068663, 4068663, 2811157, 2811157, 4068663, 5953927, 5953927, 5953927, 4068663, 5953927, 5953927, 5953927, 4068663, 6376891, 7761346, 4157705, 4157705, 2694277, 2231326]⟩,
⟨54277,104858438576,17636343396,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 139681632, 139681632, 85852361, 68237890, 68237890, 68237890, 85852361, 68237890, 68237890, 68237890, 85852361, 63842195, 47050296, 94456994, 95605491, 143077996, 170868873],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4643965, 4643965, 2782611, 2782611, 4643965, 5896287, 5896287, 5896287, 4643965, 5896287, 5896287, 5896287, 4643965, 6315896, 8638623, 4199166, 4148608, 2707994, 2226343]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 100077579485981077 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 100077579485981077 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 100077579485981077 ≤ 102403234847092187 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43456212697,0,390316212],
![0,0,0,0],
![0,36270068083,3885921299,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,938311278],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,276496063],
![0,0,0,0],
![360531163741,469896700576,64771049220,1643883995],
![5785123525760,0,0,0],
![40387834339346,0,0,0],
![0,992866424712,68601149950,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328739688,97901527928,15767768194,579856997]
  | some i => match i.val with
    | 1 => ![449053924003,136833188480,15767768174,402136946]
    | 3 => ![414342916038,126393326603,18130053349,437540925]
    | 4 => ![414342916038,136833188480,15767768174,437540925]
    | 5 => ![1066035406800,95982546933,16117920701,571088405]
    | 7 => ![1159060989081,96861310114,16829096853,519178232]
    | 9 => ![1046604164656,94996251605,17796694130,581935925]
    | 10 => ![1158657785005,96854076810,16823242421,519381792]
    | 12 => ![1003826429521,95074347210,17362629133,605816135]
    | 13 => ![1180055724398,115720409798,17133931746,509368825]
    | 15 => ![1379470460158,95982546933,16117920701,543907480]
    | 16 => ![1916838248388,121935134529,28787056595,303195632]
    | 17 => ![1128956791031,95982546933,16117920701,543907480]
    | 18 => ![1092526694959,95667208216,16695975850,556300016]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136810180533,15764128118,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64412607, 64412607, 64412607, 63016956, 64412607, 64412607, 64412607, 63016956, 60263326, 36900977, 89378482, 93767816, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6257310, 6257310, 6257310, 6400655, 6257310, 6257310, 6257310, 6400655, 6702378, 11067780, 4455785, 4233990, 2734895, 2239589]⟩,
⟨67524,126372014551,18126029553,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88952394, 96391532, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 4477315, 4115365, 2737165, 2239589]⟩,
⟨67524,136810180533,15764128118,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64412607, 64412607, 64412607, 61090620, 64412607, 64412607, 64412607, 61090620, 60263326, 36044806, 88952394, 93767816, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6257310, 6257310, 6257310, 6606957, 6257310, 6257310, 6257310, 6606957, 6702378, 11334972, 4477315, 4233990, 2737165, 2239589]⟩,
⟨52162,95966174936,16114280242,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93559035, 94156719, 142866985, 170349408],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4244540, 4214339, 2712630, 2233110]⟩,
⟨53724,96844795367,16825336689,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 138971530, 138971530, 87079766, 67890987, 67890987, 67890987, 87079766, 67890987, 67890987, 67890987, 87079766, 63517639, 47595822, 94700951, 94946600, 143143811, 170913899],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2798212, 2798212, 4571939, 5927788, 5927788, 5927788, 4571939, 5927788, 5927788, 5927788, 4571939, 6349231, 8535252, 4186862, 4176474, 2706548, 2225799]⟩,
⟨51492,94980039826,17792783936,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 141889357, 141889357, 80838806, 71062174, 71062174, 71062174, 80838806, 71062174, 71062174, 71062174, 80838806, 66484547, 44821994, 93320509, 96021280, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2734108, 2734108, 4942278, 5653253, 5653253, 5653253, 4942278, 5653253, 5653253, 5653253, 4942278, 6055504, 9077882, 4256593, 4131023, 2713900, 2228565]⟩,
⟨54930,96837563238,16819485923,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 138932254, 138932254, 87057389, 67871800, 67871800, 67871800, 87057389, 67871800, 67871800, 67871800, 87057389, 63499688, 47585877, 94696002, 94940098, 143142611, 170913078],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2799075, 2799075, 4573070, 5929530, 5929530, 5929530, 4573070, 5929530, 5929530, 5929530, 4573070, 6351074, 8537136, 4187089, 4176748, 2706574, 2225809]⟩,
⟨51440,95058122744,17358782100,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 69639577, 69639577, 69639577, 78464793, 69639577, 69639577, 69639577, 78464793, 65153589, 43766851, 92795400, 95539178, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5769002, 5769002, 5769002, 5102352, 5769002, 5769002, 5769002, 5102352, 6181205, 9298719, 4283127, 4151412, 2716697, 2229618]⟩,
⟨59598,115700831499,17130086199,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 141016586, 141016586, 88244898, 68890048, 68890048, 68890048, 88244898, 68890048, 68890048, 68890048, 88244898, 64452343, 48113672, 94958668, 95285171, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2753283, 2753283, 4513065, 5837065, 5837065, 5837065, 4513065, 5837065, 5837065, 5837065, 4513065, 6253229, 8440916, 4175963, 4162155, 2705176, 2225282]⟩,
⟨49350,95966174936,16114292175,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99311705, 99311705, 134200436, 134200436, 99311705, 65560191, 65560191, 65560191, 99311705, 65560191, 65560191, 65560191, 99311705, 61336986, 53032374, 94156719, 94156719, 143799706, 170349408],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3991866, 3991866, 2903031, 2903031, 3991866, 6139443, 6139443, 6139443, 3991866, 6139443, 6139443, 6139443, 3991866, 6578541, 7640387, 4214339, 4214339, 2692138, 2233110]⟩,
⟨29424,121914546684,28781455856,0,0,0,0,[186715529, 186715529, 186715529, 186715529, 186715529, 186715529, 129133695, 129133695, 202924353, 202924353, 129133695, 107081799, 107081799, 107081799, 129133695, 107081799, 107081799, 107081799, 129133695, 100183889, 66286919, 104002889, 108227931, 145398806, 172456619],[2034862, 2034862, 2034862, 2034862, 2034862, 2034862, 3014346, 3014346, 1839006, 1839006, 3014346, 3686862, 3686862, 3686862, 3014346, 3686862, 3686862, 3686862, 3014346, 3954980, 6073451, 3793963, 3646994, 2657007, 2207158]⟩,
⟨50208,95966174936,16114284851,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 134200436, 134200436, 85409088, 65560191, 65560191, 65560191, 85409088, 65560191, 65560191, 65560191, 85409088, 61336986, 46853281, 94156719, 94156719, 143054227, 170349408],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4670341, 4670341, 2903031, 2903031, 4670341, 6139443, 6139443, 6139443, 4670341, 6139443, 6139443, 6139443, 4670341, 6578541, 8675955, 4214339, 4214339, 2708516, 2233110]⟩,
⟨47855,95650887444,16692255642,0,0,0,0,[106420930, 106420930, 106420930, 106420930, 106420930, 106420930, 83387350, 83387350, 138078456, 138078456, 83387350, 67454699, 67454699, 67454699, 83387350, 67454699, 67454699, 67454699, 83387350, 63109455, 45954708, 93884223, 94798747, 142945818, 170778445],[3709851, 3709851, 3709851, 3709851, 3709851, 3709851, 4790637, 4790637, 2817832, 2817832, 4790637, 5967407, 5967407, 5967407, 4790637, 5967407, 5967407, 5967407, 4790637, 6391154, 8846225, 4228108, 4182726, 2710898, 2227436]⟩,
⟨47901,97884844203,15764183201,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 81045514, 81045514, 131851356, 131851356, 81045514, 64412607, 64412607, 64412607, 81045514, 64412607, 64412607, 64412607, 81045514, 60263326, 44913866, 93366231, 93767816, 142820245, 169960505],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4929979, 4929979, 2954640, 2954640, 4929979, 6257310, 6257310, 6257310, 4929979, 6257310, 6257310, 6257310, 4929979, 6702378, 9058909, 4254282, 4233990, 2713657, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 98831355014867149 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 98831355014867149 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 98831355014867149 ≤ 101110975545548613 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,27483900084,0,191741614],
![0,0,0,0],
![719988198888,90640848984,4575967849,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964929012],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566246],
![0,0,0,0],
![0,365795101973,62450862747,1896344463],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1070274564965,64666413383,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694646,107288573962,21470584343,458841332]
  | some i => match i.val with
    | 1 => ![449053909188,129575867843,17409921968,402136969]
    | 3 => ![414342921272,122971526356,18904326147,437540770]
    | 4 => ![414342921272,129575867843,17409921958,437540770]
    | 5 => ![1380180865694,105744472763,18235437949,524693522]
    | 7 => ![1510947868519,105763286668,18249948389,477102044]
    | 9 => ![1354109265683,105744472763,20655888621,535643274]
    | 10 => ![1509746511832,105744472763,18235437949,477715188]
    | 12 => ![1289632445769,106990901855,20346444371,562722740]
    | 13 => ![1520035165734,105907383611,19207942025,474028096]
    | 15 => ![2275272347469,105744472763,18235437949,477715188]
    | 16 => ![3355165574079,133719878889,45303147102,332468804]
    | 17 => ![2167778267712,105744472763,18235437949,477715188]
    | 18 => ![2118804476409,107778464585,19637119390,440606751]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129554038805,17406015153,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2613832, 2613832, 3699587, 5574098, 5574098, 5574098, 3699587, 5574098, 5574098, 5574098, 3699587, 5971063, 8566579, 4366723, 4233315, 2831419, 2312176]⟩,
⟨67524,122950770156,18900176575,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 95440962, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4392491, 4155566, 2833689, 2312176]⟩,
⟨67524,129554038805,17406015143,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147497459, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2613832, 2613832, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5971063, 8728814, 4392491, 4233315, 2833689, 2312176]⟩,
⟨52162,105726514997,18231453512,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 4186985, 4186985, 2802540, 2296900]⟩,
⟨53724,105745325847,18245957416,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 94714165, 94714165, 139163645, 166536651],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2519942, 2519942, 3337073, 5355337, 5355337, 5355337, 2808851, 5355337, 5355337, 5355337, 2808851, 5738627, 6553808, 4186304, 4186304, 2793991, 2296632]⟩,
⟨51492,105726514997,20651513967,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 94698049, 94698049, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2251030, 2251030, 3000075, 4831870, 4831870, 4831870, 3000075, 4831870, 4831870, 4831870, 3000075, 5178295, 7009265, 4186985, 4186985, 2804245, 2296900]⟩,
⟨54930,105726514997,18231452048,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 129133695, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 94698049, 94698049, 139160070, 166520534],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 3014346, 2521564, 3339168, 5358629, 5358629, 5358629, 2810316, 5358629, 5358629, 5358629, 2810316, 5742170, 6557226, 4186985, 4186985, 2794070, 2296900]⟩,
⟨51440,106972741615,20342112635,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 129133695, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 96300301, 97042677, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3014346, 2285617, 3096382, 4892215, 4892215, 4892215, 3096382, 4892215, 4892215, 4892215, 3096382, 5243959, 7213955, 4119223, 4087827, 2808460, 2299087]⟩,
⟨59598,105889399381,19203759568,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 95077608, 95077608, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2412867, 2412867, 3198805, 5138055, 5138055, 5138055, 2797771, 5138055, 5138055, 5138055, 2797771, 5504687, 6528157, 4170933, 4170933, 2793397, 2291272]⟩,
⟨49350,105726514997,18231465445,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 80404006, 94698049, 94698049, 141438123, 166520534],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4968150, 4186985, 4186985, 2744022, 2296900]⟩,
⟨29424,133697376681,45294863420,0,0,0,0,[170456466, 205672415, 202924353, 202924353, 170456466, 170456466, 200877996, 200877996, 202924353, 202924353, 202924353, 163472864, 163472864, 163472864, 202924353, 163472864, 163472864, 163472864, 240834773, 152942403, 107040317, 124761304, 124761304, 144651672, 170594382],[2231326, 1816365, 1839006, 1839006, 2231326, 2231326, 1863732, 1863732, 1839006, 1839006, 1839006, 2347676, 2347676, 2347676, 1839006, 2347676, 2347676, 2347676, 1526675, 2523117, 3688305, 3136823, 3136823, 2673421, 2229660]⟩,
⟨50208,105726514997,18231458121,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77752590, 94698049, 94698049, 141118242, 166520534],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5151640, 4186985, 4186985, 2751049, 2296900]⟩,
⟨47855,107760176410,19632921411,0,0,0,0,[131740177, 131740177, 131740177, 131740177, 131740177, 131740177, 121168399, 121168399, 162439140, 162439140, 124759929, 79355467, 79355467, 79355467, 149403865, 79355467, 79355467, 79355467, 149403865, 74243612, 76544618, 96254852, 96254852, 140972506, 168077338],[2957083, 2957083, 2957083, 2957083, 2957083, 2957083, 3237465, 3237465, 2364898, 2364898, 3136862, 5040713, 5040713, 5040713, 2582070, 5040713, 5040713, 5040713, 2582070, 5399883, 5235237, 4121145, 4121145, 2754251, 2270963]⟩,
⟨60285,107270365367,21466007928,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 146945235, 146945235, 134207015, 85364434, 85364434, 85364434, 141483622, 85364434, 85364434, 85364434, 141483622, 79865498, 62883161, 98291224, 98291224, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2623032, 2623032, 2902887, 4672998, 4672998, 4672998, 2743022, 4672998, 4672998, 4672998, 2743022, 5005417, 6414397, 4035024, 4035024, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 106671818683850010 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 106671818683850010 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 106671818683850010 ≤ 109064735052067469 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,27684745107,0,191741614],
![0,0,0,0],
![719988198888,90440003961,4575967849,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964809512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,316534100873,55914787920,2226482901],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1144488877833,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694646,106619361245,21601405473,458841332]
  | some i => match i.val with
    | 1 => ![449053909188,129413894529,17446572897,402136969]
    | 3 => ![414342921272,122770681333,18949772843,437540770]
    | 4 => ![414342921272,129413894529,17446572897,437540770]
    | 5 => ![1380180865694,105744603701,18235437873,524693522]
    | 7 => ![1510947868519,105763286668,18249948440,477101435]
    | 9 => ![1354109265683,105543716668,20655888621,535643274]
    | 10 => ![1509746511832,105744603701,18235437873,477834578]
    | 12 => ![1289632427342,106790056832,20346444677,562722740]
    | 13 => ![1520035165734,105907420964,19207942025,474028096]
    | 15 => ![2544734356557,105744603701,18235437873,477834578]
    | 16 => ![3366734496612,153500557459,45436117940,317128211]
    | 17 => ![2176743621875,105744603701,18235437873,477834578]
    | 18 => ![2117304243087,108275414975,19911272058,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129392091803,17442660129,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2609735, 2609735, 3699587, 5564531, 5564531, 5564531, 3699587, 5564531, 5564531, 5564531, 3699587, 5960858, 8566579, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,122749957759,18945615889,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 88232042, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4601712, 4513715, 2944815, 2395757]⟩,
⟨67524,129392091803,17442660129,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2609735, 2609735, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5960858, 8728814, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,105726645914,18231453436,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2623032, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 4553805, 4553805, 2913667, 2381159]⟩,
⟨53724,105745325847,18245957467,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 87454764, 87454769, 134105471, 161479189],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2519942, 2519942, 3337073, 5355337, 5355337, 5355337, 2808851, 5355337, 5355337, 5355337, 2808851, 5738627, 6553808, 4552991, 4552990, 2905118, 2380891]⟩,
⟨51492,105525791514,20651513967,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 86967597, 90126971, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2251030, 2251030, 3000075, 4831870, 4831870, 4831870, 3000075, 4831870, 4831870, 4831870, 3000075, 5178295, 7009265, 4577607, 4417963, 2915372, 2380481]⟩,
⟨54930,105726645914,18231451972,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 129133695, 69945687, 61521779, 87438648, 87438652, 134101896, 161463073],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2810316, 5358629, 5358629, 5358629, 3014346, 5742170, 6557226, 4553805, 4553805, 2905196, 2381159]⟩,
⟨51440,106771929218,20342112940,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 89783277, 89783281, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2285617, 2285617, 3096382, 4892215, 4892215, 4892215, 3096382, 4892215, 4892215, 4892215, 3096382, 5243959, 7213955, 4435330, 4435330, 2919587, 2382668]⟩,
⟨59598,105889436729,19203759568,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 87821242, 88518782, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2412867, 2412867, 3198805, 5138055, 5138055, 5138055, 2797771, 5138055, 5138055, 5138055, 2797771, 5504687, 6528157, 4534472, 4499226, 2904524, 2374853]⟩,
⟨49350,105726645914,18231465369,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 87050472, 87438648, 87438652, 137181815, 161463073],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4573420, 4553805, 4553805, 2837531, 2381159]⟩,
⟨29424,153474841994,45427812658,0,0,0,0,[202924353, 178977036, 250671240, 250671240, 250671240, 250671240, 201520030, 170456466, 202924353, 202924353, 146945235, 163908661, 163908661, 129133695, 202924353, 163908661, 163908661, 163908661, 202924353, 153350128, 107325673, 117649589, 117649594, 139627925, 165601180],[1839006, 2128369, 1445636, 1445636, 1445636, 1445636, 1855974, 2231326, 1839006, 1839006, 2623032, 2340415, 2340415, 3014346, 1839006, 2340415, 2340415, 2340415, 1839006, 2516324, 3678379, 3336032, 3336032, 2783791, 2312217]⟩,
⟨50208,105726645914,18231458045,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77973727, 87438648, 87438652, 136086747, 161463073],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2623032, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5136336, 4553805, 4553805, 2861590, 2381159]⟩,
⟨47855,108257046072,19907029544,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 146945235, 164278356, 126172523, 80253970, 80253970, 80253970, 151095490, 80253970, 80253970, 80253970, 151095490, 75084235, 76507608, 89299944, 89299949, 135909867, 163057529],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2623032, 2334256, 3097293, 4978533, 4978533, 4978533, 2553887, 4978533, 4978533, 4978533, 2553887, 5336302, 5237798, 4459753, 4459753, 2865476, 2354595]⟩,
⟨60285,106601261359,21596807808,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 175617018, 175617018, 134881082, 85793184, 85793184, 85793184, 141483622, 85793184, 85793184, 85793184, 141483622, 80266630, 62883161, 89491051, 91177127, 134266140, 161932998],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2168969, 2168969, 2888078, 4647487, 4647487, 4647487, 2743022, 4647487, 4647487, 4647487, 2743022, 4977657, 6414397, 4450096, 4364898, 2901588, 2373330]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 104787513120595983 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 104787513120595983 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 104787513120595983 ≤ 107180429488813442 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28460079591,0,191741614],
![0,0,0,0],
![719988198888,90640848984,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,365795101973,62450862747,1896344463],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1070274564964,64666413383,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828356346,105063777730,17717054098,492022691]
  | some i => match i.val with
    | 1 => ![449053909188,132862376114,16666265703,402136969]
    | 3 => ![414342921272,122717467802,18961809740,437540770]
    | 4 => ![414342921272,132862376114,16666265693,437540770]
    | 5 => ![1380180865694,104768293256,17491781684,524693522]
    | 7 => ![1510947868519,105763286668,18249948422,477101402]
    | 9 => ![1354109265683,104768293256,20655888621,535643274]
    | 10 => ![1509746511832,105744241752,18235437666,477507738]
    | 12 => ![1289632445769,106014782138,20346444295,562722740]
    | 13 => ![1520035165734,105907372244,19207941957,474028096]
    | 15 => ![1956093155436,104768293256,17491781684,498330630]
    | 16 => ![2676938751548,132511820780,36764073830,332468804]
    | 17 => ![1551809789956,104768293256,17491781684,498330630]
    | 18 => ![1612869430078,105673852309,18181817798,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132840013202,16662479691,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2613832, 2613832, 3699587, 5574098, 5574098, 5574098, 3699587, 5574098, 5574098, 5574098, 3699587, 5971063, 8566579, 4366723, 4233315, 2831419, 2312176]⟩,
⟨67524,122696752872,18957650830,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96330763, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2623032, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4392491, 4117935, 2833689, 2312176]⟩,
⟨67524,132840013202,16662479681,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147497459, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2613832, 2613832, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5971063, 8728814, 4392491, 4233315, 2833689, 2312176]⟩,
⟨52162,104750494066,17487918050,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 4186985, 4186985, 2802540, 2296900]⟩,
⟨53724,105745325847,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 95540121, 95540121, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2436823, 2436823, 3229741, 5186669, 5186669, 5186669, 2808851, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 4151372, 4151372, 2793991, 2291581]⟩,
⟨51492,104750494066,20651513967,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 146945235, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 94698049, 94698049, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2185333, 2623032, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 4186985, 4186985, 2804245, 2296900]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 95524004, 95524004, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 4152054, 4152054, 2794070, 2291621]⟩,
⟨51440,105996780462,20342112559,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 96300301, 97598695, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2231326, 2231326, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 4119223, 4064312, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 96604134, 96604134, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 4106374, 4106374, 2793397, 2291272]⟩,
⟨49350,104750494066,17487929982,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 94698049, 94698049, 140488309, 166520534],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5536257, 4186985, 4186985, 2764889, 2296900]⟩,
⟨29424,132489514813,36757177270,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 163238826, 163238826, 250671240, 170456466, 202924353, 137924299, 137924299, 137924299, 202924353, 137924299, 137924299, 137924299, 203195603, 129039605, 90311385, 116103179, 116103179, 142633403, 169213615],[1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 2351575, 2351575, 1445636, 2231326, 1839006, 2821219, 2821219, 2821219, 1839006, 2821219, 2821219, 2821219, 1836771, 3016982, 4408645, 3379349, 3379349, 2717762, 2252033]⟩,
⟨50208,104750494066,17487922659,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 94698049, 94698049, 139285242, 166520534],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3929000, 3929000, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 6447660, 4186985, 4186985, 2791320, 2296900]⟩,
⟨47855,105655906016,18177856224,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 95464450, 95464450, 139466943, 167047331],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2444438, 2444438, 3239574, 5202121, 5202121, 5202121, 2684584, 5202121, 5202121, 5202121, 2684584, 5573665, 6292973, 4154573, 4154573, 2787328, 2288124]⟩,
⟨54277,105045930540,17713118972,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 94948252, 94948252, 139032354, 166750013],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2496385, 2496385, 3306654, 5307535, 5307535, 5307535, 2862643, 5307535, 5307535, 5307535, 2862643, 5687159, 6679327, 4176404, 4176404, 2796876, 2293077]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 104071700221810913 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 104071700221810913 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 104071700221810913 ≤ 106397355582922023 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28660924614,0,191741614],
![0,0,0,0],
![719988198888,90440003961,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,316534100873,55914787920,2226482901],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1144488877833,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828356346,105063777730,17717054022,492022691]
  | some i => match i.val with
    | 1 => ![449053909188,132700402799,16702916632,402136969]
    | 3 => ![414342921272,122567525931,18995738243,437540770]
    | 4 => ![414342921272,132700402799,16702916632,437540770]
    | 5 => ![1380180865694,104768424194,17491781607,524693522]
    | 7 => ![1510947868519,105763286668,18249948346,477101402]
    | 9 => ![1354109265683,104567537161,20655888694,535643274]
    | 10 => ![1509746511832,105744241752,18235437666,477507738]
    | 12 => ![1289632427342,105813881310,20346444458,562722740]
    | 13 => ![1520035165734,105907372244,19207941957,474028096]
    | 15 => ![1956093155436,104768424194,17491781607,498330519]
    | 16 => ![2676938751548,132511820780,36764073754,332468804]
    | 17 => ![1551809789956,104768424194,17491781607,498330519]
    | 18 => ![1607533080889,105425937877,17992956299,484297243]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132678066199,16699124666,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2609735, 2609735, 3699587, 5564531, 5564531, 5564531, 3699587, 5564531, 5564531, 5564531, 3699587, 5960858, 8566579, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,122546835358,18991573821,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89109050, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4601712, 4469399, 2944815, 2395757]⟩,
⟨67524,132678066199,16699124666,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2609735, 2609735, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5960858, 8728814, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,104750624982,17487917974,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 4553805, 4553805, 2913667, 2381159]⟩,
⟨53724,105745325847,18245957373,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 146945235, 158121969, 121444163, 77246423, 77246423, 77246423, 129133695, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 88280720, 88280724, 134105471, 161823079],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2623032, 2436823, 3229741, 5186669, 5186669, 5186669, 3014346, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 4511255, 4511255, 2905118, 2375162]⟩,
⟨51492,104549770582,20651514040,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 146945235, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 86967597, 90952927, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2185333, 2623032, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 4577607, 4376227, 2915372, 2380481]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 88264603, 88264608, 134101896, 161820633],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 4512069, 4512069, 2905196, 2375202]⟩,
⟨51440,105795912270,20342112722,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 89891439, 90609237, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2210418, 2210418, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 4429865, 4393594, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 89344733, 89344738, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 4457490, 4457490, 2904524, 2374853]⟩,
⟨49350,104750624982,17487929906,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 87438648, 87438652, 135430135, 161463073],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5536257, 4553805, 4553805, 2876015, 2381159]⟩,
⟨29424,132489514813,36757177194,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 163238826, 163238826, 170456466, 202924353, 202924353, 137924299, 137924299, 137924299, 203195603, 137924299, 137924299, 137924299, 170456466, 129039605, 90311385, 108843778, 108843782, 137575229, 164196860],[2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 2351575, 2351575, 2231326, 1839006, 1839006, 2821219, 2821219, 2821219, 1836771, 2821219, 2821219, 2821219, 2231326, 3016982, 4408645, 3625571, 3625571, 2828888, 2335614]⟩,
⟨50208,104750624982,17487922583,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 87438648, 87438652, 134227068, 161463073],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3929000, 3929000, 2623032, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 6447660, 4553805, 4553805, 2902446, 2381159]⟩,
⟨47855,105408031856,17989025405,0,0,0,0,[120709918, 120709918, 120709918, 120709918, 120709918, 120709918, 103890616, 103890616, 156397875, 146945235, 120119988, 76404161, 76404161, 76404161, 143847393, 76404161, 76404161, 76404161, 143847393, 71482420, 63933752, 87995287, 87995291, 134392889, 162019712],[3250308, 3250308, 3250308, 3250308, 3250308, 3250308, 3798216, 3798216, 2465547, 2623032, 3266833, 5244957, 5244957, 5244957, 2691091, 5244957, 5244957, 5244957, 2691091, 5619785, 6306492, 4525678, 4525678, 2898803, 2371886]⟩,
⟨54277,105045930540,17713118896,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 87688851, 87688855, 133974180, 161713276],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2496385, 2496385, 3306654, 5307535, 5307535, 5307535, 2862643, 5307535, 5307535, 5307535, 2862643, 5687159, 6679327, 4541162, 4541162, 2908002, 2376991]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 102187406895754093 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 102187406895754093 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 102187406895754093 ≤ 104513062256865203 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28660924614,0,191741614],
![0,0,0,0],
![719988198888,90440003961,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,244110858],
![0,0,0,0],
![0,316534100873,55914787920,2219938290],
![3049016345776,0,0,0],
![39520873415654,0,0,0],
![0,1144488877833,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707538461,108135426600,16877331004,547246075]
  | some i => match i.val with
    | 1 => ![449053909188,132700402799,16702916632,402136969]
    | 3 => ![414342921272,122567525931,18995738243,437540770]
    | 4 => ![414342921272,132700402799,16702916632,437540770]
    | 5 => ![1380180865694,104768424194,17491781607,524693522]
    | 7 => ![1510947868519,105763286668,18249948346,477101402]
    | 9 => ![1354109265683,104567537161,20655888694,535643274]
    | 10 => ![1509746511832,105744241752,18235437666,477507738]
    | 12 => ![1289632427342,105813881310,20346444458,562722740]
    | 13 => ![1520035165734,105907372244,19207941957,474028096]
    | 15 => ![1741009573080,104768424194,17491781607,498330519]
    | 16 => ![2423245433465,129937038248,33848166200,332468804]
    | 17 => ![1448177608129,104768424194,17491781607,498330519]
    | 18 => ![1413433326136,104651847081,18133505360,510728206]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132678066199,16699124666,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2609735, 2609735, 3699587, 5564531, 5564531, 5564531, 3699587, 5564531, 5564531, 5564531, 3699587, 5960858, 8566579, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,122546835358,18991573821,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89109050, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2623032, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4601712, 4469399, 2944815, 2395757]⟩,
⟨67524,132678066199,16699124666,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2609735, 2609735, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5960858, 8728814, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,104750624982,17487917974,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 4553805, 4553805, 2913667, 2381159]⟩,
⟨53724,105745325847,18245957373,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 88280720, 88280724, 134105471, 161823079],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2436823, 2436823, 3229741, 5186669, 5186669, 5186669, 2808851, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 4511255, 4511255, 2905118, 2375162]⟩,
⟨51492,104549770582,20651514040,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 86967597, 90952927, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2231326, 2185333, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 4577607, 4376227, 2915372, 2380481]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 88264603, 88264608, 134101896, 161820633],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 4512069, 4512069, 2905196, 2375202]⟩,
⟨51440,105795912270,20342112722,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 89891439, 90609237, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2210418, 2231326, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 4429865, 4393594, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 89344733, 89344738, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 4457490, 4457490, 2904524, 2374853]⟩,
⟨49350,104750624982,17487929906,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 87438648, 87438652, 134790089, 161463073],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5988170, 4553805, 4553805, 2890077, 2381159]⟩,
⟨29424,129915150541,33841743313,0,0,0,0,[170456466, 196358639, 170456466, 170456466, 196358639, 196358639, 149159741, 149159741, 202924353, 146945235, 170456466, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 105605171, 105605175, 136820288, 163680379],[2231326, 1918341, 2231326, 2231326, 1918341, 1918341, 2586137, 2586137, 1839006, 2623032, 2231326, 3035801, 3035801, 3035801, 2005850, 3035801, 3035801, 3035801, 2005850, 3267430, 4750979, 3738227, 3738227, 2845474, 2344218]⟩,
⟨50208,104750624982,17487922583,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 87438648, 87438652, 133918679, 161463073],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2885383, 5358629, 5358629, 5358629, 2885383, 5742170, 6732387, 4553805, 4553805, 2909222, 2381159]⟩,
⟨47855,104634066806,18129551635,0,0,0,0,[114532288, 114532288, 114532288, 114532288, 114532288, 114532288, 93118776, 93118776, 157340783, 157340783, 120844180, 76864794, 76864794, 76864794, 133075553, 76864794, 76864794, 76864794, 133075553, 71913381, 59146149, 87166038, 88151395, 133815287, 161624554],[3427694, 3427694, 3427694, 3427694, 3427694, 3427694, 4266786, 4266786, 2449838, 2449838, 3246547, 5213079, 5213079, 5213079, 2927745, 5213079, 5213079, 5213079, 2927745, 5585463, 6831234, 4567580, 4517790, 2911493, 2378469]⟩,
⟨47901,108117080438,16873565769,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 148913440, 148913440, 114371633, 72747830, 72747830, 72747830, 130260459, 72747830, 72747830, 72747830, 130260459, 68061620, 57894965, 86756197, 86756201, 133664337, 160780622],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2590241, 2590241, 3433283, 5519007, 5519007, 5519007, 2989592, 5519007, 5519007, 5519007, 2989592, 5912293, 6981969, 4590186, 4590186, 2914809, 2392529]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 100887865503635698 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 100887865503635698 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 100887865503635698 ≤ 103167486034317162 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28460079591,0,191741614],
![0,0,0,0],
![719988198888,90640848984,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,244110858],
![0,0,0,0],
![0,365795101973,62450862747,1889799852],
![4280771940887,0,0,0],
![39988885977660,0,0,0],
![0,1070274564964,64666413383,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707538461,108135295662,16877331080,547246075]
  | some i => match i.val with
    | 1 => ![449053909188,132862376114,16666265703,402136969]
    | 3 => ![414342921272,122717467802,18961809740,437540770]
    | 4 => ![414342921272,132862376114,16666265693,437540770]
    | 5 => ![1380180865694,104768293256,17491781684,524693522]
    | 7 => ![1510947868519,105763286668,18249948422,477101402]
    | 9 => ![1354109265683,104768293256,20655888621,535643274]
    | 10 => ![1509746511832,105744241752,18235437666,477507738]
    | 12 => ![1289632445769,106014782138,20346444295,562722740]
    | 13 => ![1520035165734,105907372244,19207941957,474028096]
    | 15 => ![1741009573080,104768293256,17491781684,498330630]
    | 16 => ![2423245433465,129937038248,33848166276,332468804]
    | 17 => ![1448177608129,104768293256,17491781684,498330630]
    | 18 => ![1414327907299,104768086928,18110540810,510352074]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132840013202,16662479691,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2613832, 2613832, 3699587, 5574098, 5574098, 5574098, 3699587, 5574098, 5574098, 5574098, 3699587, 5971063, 8566579, 4366723, 4233315, 2831419, 2312176]⟩,
⟨67524,122696752872,18957650830,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96330763, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4392491, 4117935, 2833689, 2312176]⟩,
⟨67524,132840013202,16662479681,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 129133695, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3014346, 2613832, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5971063, 8728814, 4392491, 4233315, 2833689, 2312176]⟩,
⟨52162,104750494066,17487918050,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 4186985, 4186985, 2802540, 2296900]⟩,
⟨53724,105745325847,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 95540121, 95540121, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2436823, 2436823, 3229741, 5186669, 5186669, 5186669, 2808851, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 4151372, 4151372, 2793991, 2291581]⟩,
⟨51492,104750494066,20651513967,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 94698049, 94698049, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2185333, 2185333, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 4186985, 4186985, 2804245, 2296900]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 95524004, 95524004, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 4152054, 4152054, 2794070, 2291621]⟩,
⟨51440,105996780462,20342112559,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 96300301, 97598695, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2210418, 2231326, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 4119223, 4064312, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 96604134, 96604134, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 4106374, 4106374, 2793397, 2291272]⟩,
⟨49350,104750494066,17487929982,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 94698049, 94698049, 139848263, 166520534],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5988170, 4186985, 4186985, 2778950, 2296900]⟩,
⟨29424,129915150541,33841743389,0,0,0,0,[196358639, 196358639, 196358639, 170456466, 170456466, 196358639, 149159741, 149159741, 170456466, 202924353, 189116518, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 112864572, 112864572, 141878462, 168697134],[1918341, 1918341, 1918341, 2231326, 2231326, 1918341, 2586137, 2586137, 2231326, 1839006, 2005850, 3035801, 3035801, 3035801, 2005850, 3035801, 3035801, 3035801, 2005850, 3267430, 4750979, 3485706, 3485706, 2734347, 2260637]⟩,
⟨50208,104750494066,17487922659,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 94698049, 94698049, 138976853, 166520534],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2885383, 5358629, 5358629, 5358629, 2885383, 5742170, 6732387, 4186985, 4186985, 2798095, 2296900]⟩,
⟨47855,104750287771,18106590814,0,0,0,0,[114604786, 114604786, 114604786, 114604786, 114604786, 114604786, 93168428, 93168428, 157186721, 157186721, 120725854, 76789531, 76789531, 76789531, 133125205, 76789531, 76789531, 76789531, 133125205, 71842966, 59168217, 94698049, 94698049, 138876123, 166643130],[3425172, 3425172, 3425172, 3425172, 3425172, 3425172, 4264277, 4264277, 2452405, 2452405, 3249862, 5218288, 5218288, 5218288, 2926654, 5218288, 5218288, 5218288, 2926654, 5591071, 6828688, 4186985, 4186985, 2800308, 2294858]⟩,
⟨47901,108116949522,16873565845,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 148913440, 148913440, 114371633, 72747830, 72747830, 72747830, 130260459, 72747830, 72747830, 72747830, 130260459, 68061620, 57894965, 94015598, 94015598, 138722511, 165838083],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2590241, 2590241, 3433283, 5519007, 5519007, 5519007, 2989592, 5519007, 5519007, 5519007, 2989592, 5912293, 6981969, 4221470, 4221470, 2803683, 2308270]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 102772155132113026 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 102772155132113026 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 102772155132113026 ≤ 105051775662794490 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![719988198888,89604650736,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,422028925596,69443476709,1600732884],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,994621014258,61217549038,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828356346,105063777730,17717054120,497560376]
  | some i => match i.val with
    | 1 => ![449053936078,131187545581,17045238971,402136969]
    | 3 => ![414342921272,121167044365,19312632655,437540770]
    | 4 => ![414342921272,131187545581,17045238971,437540770]
    | 5 => ![1380180884469,104768317828,17491781706,538044999]
    | 7 => ![1510947868519,105763286668,18249948444,477101402]
    | 9 => ![1354109265683,103731911599,20655888621,550225950]
    | 10 => ![1509746511832,105744241752,18235437666,477508490]
    | 12 => ![1289632427342,104978524100,20346444295,580351947]
    | 13 => ![1520035165734,105907372244,19207941957,474028096]
    | 15 => ![1956093155436,104768317828,17491781706,498331083]
    | 16 => ![2676938751548,132511820780,36764073852,332468804]
    | 17 => ![1551809789956,104768317828,17491781706,498331083]
    | 18 => ![1612869289672,105673852309,18181818090,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391397,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150039890, 150039890, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68576470, 47430497, 95998810, 101968550, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2571474, 2571474, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5865541, 8566579, 4131974, 3879503, 2734895, 2239589]⟩,
⟨67524,121146581292,19308416756,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104486873, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3777128, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391397,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 150039890, 150039890, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68576470, 46574327, 95572722, 101968550, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2571474, 2571474, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5865541, 8728814, 4149994, 3879503, 2737165, 2239589]⟩,
⟨52162,104750518634,17487918072,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 101421118, 102464511, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 3902655, 3858528, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957471,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 103026319, 103306583, 143557151, 170456466],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2436823, 2436823, 3229741, 5186669, 5186669, 5186669, 2808851, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 3834769, 3822916, 2697467, 2231326]⟩,
⟨51492,103714280762,20651513967,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 101101081, 104752875, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2185333, 2185333, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 3916190, 3767875, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 103011572, 103290466, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 3835392, 3823597, 2697546, 2222411]⟩,
⟨51440,104960690759,20342112559,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 100309609, 105635095, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2210418, 2231326, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 3949663, 3737186, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 103137870, 104370596, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 3830051, 3781172, 2696873, 2222158]⟩,
⟨49350,104750518634,17487930004,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 102464511, 102464511, 144881815, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5536257, 3858528, 3858528, 2668365, 2231326]⟩,
⟨29424,132489514813,36757177292,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 163238826, 163238826, 250671240, 170456466, 170456466, 137924299, 137924299, 129133695, 202924353, 137924299, 137924299, 137924299, 170456466, 129039605, 90311385, 117339202, 123869641, 147026909, 173570460],[1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 2351575, 2351575, 1445636, 2231326, 2231326, 2821219, 2821219, 3014346, 1839006, 2821219, 2821219, 2821219, 2231326, 3016982, 4408645, 3344726, 3161800, 2621671, 2193699]⟩,
⟨50208,104750518634,17487922681,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 102464511, 102464511, 143678748, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3929000, 3929000, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 6447660, 3858528, 3858528, 2694796, 2231326]⟩,
⟨47855,105655906016,18177856516,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 103230912, 103230912, 143860449, 171222868],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2444438, 2444438, 3239574, 5202121, 5202121, 5202121, 2684584, 5202121, 5202121, 5202121, 2684584, 5573665, 6292973, 3826116, 3826116, 2690804, 2222065]⟩,
⟨54277,105045930540,17713118994,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 102484741, 102714714, 143425860, 170706669],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2496385, 2496385, 3306654, 5307535, 5307535, 5307535, 2862643, 5307535, 5307535, 5307535, 2862643, 5687159, 6679327, 3857673, 3847947, 2700352, 2228303]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 105714041709120803 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 105714041709120803 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 105714041709120803 ≤ 108039697070231913 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![719988198888,89604650736,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,240729994],
![0,0,0,0],
![0,422028925596,69255560247,1605513288],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,994526370178,61437183061,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707576084,107310203071,17013521288,538264648]
  | some i => match i.val with
    | 1 => ![449053936078,131327717902,17013521288,402136969]
    | 3 => ![414342921272,121296804629,19283270994,437540770]
    | 4 => ![414342921272,131327717902,17013521288,437540770]
    | 5 => ![1380180884469,104892196921,17454685182,530100847]
    | 7 => ![1510947868519,105763286668,18249948369,477101402]
    | 9 => ![1354109265683,103732130242,20655888621,542281798]
    | 10 => ![1509746511832,105744241752,18235437666,477507738]
    | 12 => ![1289632427342,104978524100,20346444295,572407796]
    | 13 => ![1520035165734,105907372244,19207941957,474028096]
    | 15 => ![1741009573080,104768080487,17491781756,498330795]
    | 16 => ![2504272255352,132511820780,32822009559,274012940]
    | 17 => ![1448177625776,104768080487,17491781756,498330795]
    | 18 => ![1411545095863,104253597850,18181969496,515446611]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131305604287,17009678867,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 149827105, 149827105, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68479216, 47430497, 95998810, 101724609, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2575019, 2575019, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5874372, 8566579, 4131974, 3889820, 2734895, 2239589]⟩,
⟨67524,121276320477,19279059865,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104245549, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3785522, 2737165, 2239589]⟩,
⟨67524,131305604287,17009678867,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 149827105, 149827105, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68479216, 46574327, 95572722, 101724609, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2575019, 2575019, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5874372, 8728814, 4149994, 3889820, 2737165, 2239589]⟩,
⟨52162,104874377603,17450827574,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 152786757, 152786757, 117346500, 74640041, 74640041, 74640041, 131230166, 74640041, 74640041, 74640041, 131230166, 69831940, 58325957, 101421118, 102214596, 143168014, 170450492],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2525710, 2525710, 3344522, 5368311, 5368311, 5368311, 2968287, 5368311, 5368311, 5368311, 2968287, 5751534, 6926498, 3902655, 3869098, 2706016, 2231426]⟩,
⟨53724,105745325847,18245957396,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 103026319, 103097870, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2436823, 2436823, 3229741, 5186669, 5186669, 5186669, 2808851, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 3834769, 3831743, 2697467, 2222382]⟩,
⟨51492,103714499370,20651513967,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 101101081, 104752875, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2185333, 2185333, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 3916190, 3767875, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 103011572, 103081753, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 3835392, 3832424, 2697546, 2222411]⟩,
⟨51440,104960690759,20342112559,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 100309609, 105426382, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2231326, 2210418, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 3949663, 3744446, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 103137870, 104161883, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 3830051, 3788433, 2696873, 2222158]⟩,
⟨49350,104750281331,17487930054,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 102255798, 102255798, 144241769, 170491694],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5988170, 3867355, 3867355, 2682426, 2230901]⟩,
⟨29424,132489514813,32815753365,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153656446, 153656446, 250671240, 202924353, 193613223, 125004645, 125004645, 125004645, 193613223, 125004645, 125004645, 125004645, 193613223, 116952198, 86052444, 115219669, 119282601, 146513088, 173218937],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2511221, 2511221, 1445636, 1839006, 1951515, 3130007, 3130007, 3130007, 1951515, 3130007, 3130007, 3130007, 1951515, 3355567, 4632060, 3404097, 3290289, 2632526, 2197946]⟩,
⟨50208,104750281331,17487922731,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 102255798, 102255798, 143370359, 170491694],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2885383, 5358629, 5358629, 5358629, 2885383, 5742170, 6732387, 3867355, 3867355, 2701571, 2230901]⟩,
⟨47855,104235882269,18178007898,0,0,0,0,[114379288, 114379288, 114379288, 114379288, 114379288, 114379288, 93013990, 93013990, 157665916, 157665916, 121093896, 77023630, 77023630, 77023630, 132970767, 77023630, 77023630, 77023630, 132970767, 72061985, 59099576, 101806122, 103022368, 143261348, 170994310],[3433016, 3433016, 3433016, 3433016, 3433016, 3433016, 4272081, 4272081, 2444421, 2444421, 3239552, 5202087, 5202087, 5202087, 2930047, 5202087, 5202087, 5202087, 2930047, 5573628, 6836606, 3886373, 3834936, 2703966, 2224827]⟩,
⟨47901,107291990962,17009733930,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 146945235, 149827105, 115073366, 73194178, 73194178, 73194178, 130260459, 73194178, 73194178, 73194178, 130260459, 68479216, 57894965, 101206628, 101724609, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2623032, 2575019, 3408873, 5483460, 5483460, 5483460, 2989592, 5483460, 5483460, 5483460, 2989592, 5874372, 6981969, 3911726, 3889820, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 104415417005681057 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 104415417005681057 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 104415417005681057 ≤ 106695037536362521 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![308029547759,65788055355,3866929480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1021483076],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6976202257,0,245166739],
![0,0,0,0],
![78139656496,392564737912,60137876596,1984942102],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1069796784928,67321215290,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405743,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,127952967309,17777144594,402137103]
    | 3 => ![414342916038,120959148601,19359677907,437540770]
    | 4 => ![414342916038,127952967309,17777144594,437540770]
    | 5 => ![1380180872380,105744256156,18235437844,524693522]
    | 7 => ![1510947868519,105763286668,18249948420,477101405]
    | 9 => ![1354109285683,103732095008,20655888793,535643274]
    | 10 => ![1509746511832,105744256156,18235437844,477606183]
    | 12 => ![1289632445769,104978524100,20346444557,562722740]
    | 13 => ![1520035165734,105907372244,19207942051,474028096]
    | 15 => ![2544734374954,105744256156,18235437844,477606183]
    | 16 => ![3165526617537,153500557459,47984293712,274012940]
    | 17 => ![2176743615081,105744256156,18235437844,477606183]
    | 18 => ![2071261723443,108275414975,19911271765,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127931401902,17773178126,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 66366356, 39196622, 84937980, 90832569, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6066237, 10405782, 4698372, 4382309, 2831419, 2312176]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92590239, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4728715, 4293493, 2833689, 2312176]⟩,
⟨67524,127931401902,17773178126,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 66366356, 38340451, 84428028, 90832569, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6066237, 10645157, 4728715, 4382309, 2833689, 2312176]⟩,
⟨52162,105726298426,18231453407,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 91341581, 91341581, 138774508, 166112672],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2600813, 2600813, 3642124, 5543694, 5543694, 5543694, 3642124, 5543694, 5543694, 5543694, 3642124, 5938629, 8098266, 4356589, 4356589, 2802540, 2303695]⟩,
⟨53724,105745325847,18245957447,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 91357697, 91357697, 139163645, 166128788],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2599191, 2599191, 3447635, 5539907, 5539907, 5539907, 3392743, 5539907, 5539907, 5539907, 3392743, 5934589, 7599665, 4355774, 4355774, 2793991, 2303427]⟩,
⟨51492,103714464142,20651514139,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 91044509, 94029900, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4970462, 4970462, 4970462, 3692454, 4970462, 4970462, 4970462, 3692454, 5328751, 8209643, 4371600, 4220747, 2804245, 2296900]⟩,
⟨54930,105726298426,18231451943,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 91341581, 91341581, 139160070, 166112672],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2623032, 2600813, 3450236, 5543694, 5543694, 5543694, 3394610, 5543694, 5543694, 5543694, 3394610, 5938629, 7603896, 4356589, 4356589, 2794070, 2303695]⟩,
⟨51440,104960690759,20342112821,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 90097255, 93686210, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5040647, 5040647, 5040647, 3821383, 5040647, 5040647, 5040647, 3821383, 5399812, 8485451, 4419465, 4238114, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759594,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 92421711, 92421711, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2492116, 2492116, 3378616, 5298871, 5298871, 5298871, 3378616, 5298871, 5298871, 5298871, 3378616, 5677831, 7567656, 4302009, 4302009, 2793397, 2291272]⟩,
⟨49350,105726298426,18231465340,0,0,0,0,[122336664, 122336664, 122313122, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 91341581, 91341581, 142239989, 166112672],[3204741, 3204741, 3205400, 3204741, 3204741, 3204741, 3497710, 3497710, 2600813, 2600813, 3450236, 5543694, 5543694, 5543694, 2855149, 5543694, 5543694, 5543694, 2855149, 5938629, 5078006, 4356589, 4356589, 2726405, 2303695]⟩,
⟨29424,153474841994,47975574492,0,0,0,0,[250671240, 202924353, 202924353, 250671240, 202924353, 202924353, 190353710, 146945235, 250671240, 202924353, 170456466, 169936233, 169936233, 169936233, 207448251, 169936233, 169936233, 169936233, 202924353, 158989421, 94128866, 117656736, 124382701, 144087344, 170208306],[1445636, 1839006, 1839006, 1445636, 1839006, 1839006, 1990901, 2623032, 1445636, 1839006, 2231326, 2239993, 2239993, 2239993, 1801735, 2239993, 2239993, 2239993, 1839006, 2422371, 4215746, 3335832, 3147428, 2685819, 2235461]⟩,
⟨50208,105726298426,18231458016,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122313122, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 91341581, 91341581, 141144921, 166112672],[3204741, 3204741, 3204741, 3204741, 3204741, 3205400, 3497710, 3497710, 2600813, 2600813, 3450236, 5543694, 5543694, 5543694, 2855149, 5543694, 5543694, 5543694, 2855149, 5938629, 5759896, 4356589, 4356589, 2750463, 2303695]⟩,
⟨47855,108257046072,19907029251,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 159521605, 159521605, 122519141, 77930194, 77930194, 77930194, 146720453, 77930194, 77930194, 77930194, 146720453, 72910151, 67138067, 93202877, 93202877, 140831028, 167973968],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2413505, 2413505, 3199629, 5139349, 5139349, 5139349, 2627970, 5139349, 5139349, 5139349, 2627970, 5506080, 5996159, 4262537, 4262537, 2757359, 2272686]⟩,
⟨60285,106601238593,21596808078,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170860266, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 94141899, 95080056, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2226447, 2226447, 3308811, 4785754, 4785754, 4785754, 3308811, 4785754, 4785754, 4785754, 3308811, 5128113, 7409487, 4215088, 4170829, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 105514263494029688 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 105514263494029688 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 105514263494029688 ≤ 107907179862247147 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,27506207374,0,191741614],
![0,0,0,0],
![308029547759,67778125820,3866929480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1021124575],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6976202257,0,245166739],
![0,0,0,0],
![78139656496,340635041288,55963685853,2197897642],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1144488877833,67341679631,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619345978,21601405586,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,129557877925,17413992758,402137230]
    | 3 => ![414342916038,122949219066,18909373990,437540770]
    | 4 => ![414342916038,129557877925,17413992758,437540770]
    | 5 => ![1380180872380,105744417583,18235437756,524693522]
    | 7 => ![1510947868519,105763286668,18249948676,477102109]
    | 9 => ![1354109258888,105722254401,20655888636,535643274]
    | 10 => ![1509746511832,105744417583,18235437756,477964653]
    | 12 => ![1289632427342,106968594565,20346444400,562722740]
    | 13 => ![1520035165734,105907402390,19207941937,474028096]
    | 15 => ![2544734374954,105744417583,18235437756,477964653]
    | 16 => ![3165526617537,139613039445,47984293911,332468804]
    | 17 => ![2176743615081,105744417583,18235437756,477964653]
    | 18 => ![2087201380445,107074189987,20054633299,449138909]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129536051809,17410085282,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 65252836, 39196622, 80968007, 85793102, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6171011, 10405782, 4934591, 4647491, 2942546, 2395757]⟩,
⟨67524,122928466489,18905223598,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87453975, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4971234, 4553031, 2944815, 2395757]⟩,
⟨67524,129536051809,17410085282,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 65252836, 38340451, 80359434, 85793102, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6171011, 10645157, 4971234, 4647491, 2944815, 2395757]⟩,
⟨52162,105726459826,18231453319,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 86705450, 86705455, 133716334, 161499258],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2600813, 2600813, 3642124, 5543694, 5543694, 5543694, 3642124, 5543694, 5543694, 5543694, 3642124, 5938629, 8098266, 4593206, 4593205, 2913667, 2380557]⟩,
⟨53724,105745325847,18245957703,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 86721567, 86721572, 134105471, 161515375],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2599191, 2599191, 3447635, 5539907, 5539907, 5539907, 3392743, 5539907, 5539907, 5539907, 3392743, 5934589, 7599665, 4592247, 4592246, 2905118, 2380288]⟩,
⟨51492,105704300245,20651513982,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 86967597, 89393774, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4970462, 4970462, 4970462, 3692454, 4970462, 4970462, 4970462, 3692454, 5328751, 8209643, 4577607, 4455012, 2915372, 2380481]⟩,
⟨54930,105726459826,18231451855,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 86705450, 86705455, 134101896, 161499258],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2623032, 2600813, 3450236, 5543694, 5543694, 5543694, 3394610, 5543694, 5543694, 5543694, 3394610, 5938629, 7603896, 4593206, 4593205, 2905196, 2380557]⟩,
⟨51440,106950437948,20342112664,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 87125038, 89050084, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5040647, 5040647, 5040647, 3821383, 5040647, 5040647, 5040647, 3821383, 5399812, 8485451, 4569652, 4472379, 2919587, 2382668]⟩,
⟨59598,105889418158,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 87402509, 87785585, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2492116, 2492116, 3378616, 5298871, 5298871, 5298871, 3378616, 5298871, 5298871, 5298871, 3378616, 5677831, 7567656, 4555631, 4536274, 2904524, 2374853]⟩,
⟨49350,105726459826,18231465252,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 146945235, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 86705450, 86705455, 137181815, 161499258],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2600813, 2623032, 3450236, 5543694, 5543694, 5543694, 2855149, 5543694, 5543694, 5543694, 2855149, 5938629, 5078006, 4593206, 4593205, 2837531, 2380557]⟩,
⟨29424,139589579926,47975574691,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 169936233, 169936233, 169936233, 202924353, 169936233, 169936233, 169936233, 202924353, 158989421, 94128866, 119522557, 119746576, 139029170, 165191551],[1839006, 2231326, 1839006, 2231326, 2231326, 1839006, 2231326, 2231326, 1839006, 2231326, 1839006, 2239993, 2239993, 2239993, 1839006, 2239993, 2239993, 2239993, 1839006, 2422371, 4215746, 3283568, 3277293, 2796946, 2319042]⟩,
⟨50208,105726459826,18231457928,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 86705450, 86705455, 136086747, 161499258],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2623032, 2600813, 3450236, 5543694, 5543694, 5543694, 2855149, 5543694, 5543694, 5543694, 2855149, 5938629, 5759896, 4593206, 4593205, 2861590, 2380557]⟩,
⟨47855,107056016217,20050367497,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 123744618, 123744618, 160483377, 160483377, 123257822, 78400044, 78400044, 78400044, 147605046, 78400044, 78400044, 78400044, 147605046, 73349734, 67531230, 88725974, 88725978, 135820287, 162996244],[3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3165302, 3165302, 2397482, 2397482, 3178938, 5106833, 5106833, 5106833, 2612039, 5106833, 5106833, 5106833, 2612039, 5471071, 5960457, 4488756, 4488756, 2867444, 2355616]⟩,
⟨60285,106601246094,21596807921,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170860266, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 89072319, 90443930, 134266140, 161932998],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2226447, 2226447, 3308811, 4785754, 4785754, 4785754, 3308811, 4785754, 4785754, 4785754, 3308811, 5128113, 7409487, 4471255, 4401947, 2901588, 2373330]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 103675979595517228 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 103675979595517228 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 103675979595517228 ≤ 106068895963734687 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,384931182],
![0,0,0,0],
![0,40468009816,1768404278,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1010095463],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![293098829920,364285981869,52388651099,2326736423],
![2810445872771,0,0,0],
![40186333257628,0,0,0],
![0,1144133497559,72652087653,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405560,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,127952967309,17777144661,402136946]
    | 3 => ![414342921044,120959148601,19359677907,437541413]
    | 4 => ![414342920156,127952967309,17777144661,437541413]
    | 5 => ![1380180871372,105744345085,18235438083,524693522]
    | 7 => ![1510947868519,105763286668,18249948650,477101402]
    | 9 => ![1354109258888,103732183936,20655888610,535643274]
    | 10 => ![1509746511832,105744345085,18235438083,477508455]
    | 12 => ![1289632427342,104978524100,20346444374,562722740]
    | 13 => ![1520035165734,105907372244,19207942381,474028096]
    | 15 => ![2544734374954,105744345085,18235438083,477508455]
    | 16 => ![3130557298796,149261828774,48427159555,332468804]
    | 17 => ![2176743615081,105744345085,18235438083,477508455]
    | 18 => ![2117304008824,108275414975,19911271880,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127931401902,17773178193,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 75503834, 79894998, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6293712, 6293712, 6293712, 6030563, 6293712, 6293712, 6293712, 6030563, 6740623, 11067780, 5307264, 5003375, 2942546, 2395757]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 74895261, 81652668, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6219144, 11334972, 5349380, 4893853, 2944815, 2395757]⟩,
⟨67524,127931401902,17773178193,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 74895261, 79894998, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6293712, 6293712, 6293712, 6214145, 6293712, 6293712, 6293712, 6214145, 6740623, 11334972, 5349380, 5003375, 2944815, 2395757]⟩,
⟨52162,105726387340,18231453646,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 129133695, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161095917],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 3014346, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4968150, 4968149, 2913667, 2387276]⟩,
⟨53724,105745325847,18245957677,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 80420122, 80420127, 134105471, 161112033],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2900893, 2900893, 4024905, 6135125, 6135125, 6135125, 4024905, 6135125, 6135125, 6135125, 4024905, 6573409, 7951041, 4967191, 4967190, 2905118, 2387008]⟩,
⟨51492,103714553056,20651513956,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 82791310, 83092329, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5459667, 5459667, 5459667, 4433146, 5459667, 5459667, 5459667, 4433146, 5848990, 8619093, 4826102, 4808191, 2915372, 2380481]⟩,
⟨54930,105726387340,18231452182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 80404006, 80404010, 134101896, 161095917],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2903032, 2903032, 4027725, 6139443, 6139443, 6139443, 4027725, 6139443, 6139443, 6139443, 4027725, 6578541, 7955712, 4968150, 4968149, 2905196, 2387276]⟩,
⟨51440,104960690759,20342112638,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 81660865, 82748639, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5540435, 5540435, 5540435, 4620408, 5540435, 5540435, 5540435, 4620408, 5935153, 8924853, 4893365, 4828641, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759923,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 81484136, 81484140, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2759695, 2759695, 4003577, 5850013, 5850013, 5850013, 4003577, 5850013, 5850013, 5850013, 4003577, 6266930, 7915709, 4903880, 4903880, 2904524, 2374853]⟩,
⟨49350,105726387340,18231465579,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 80404006, 80404010, 137181815, 161095917],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5236875, 4968150, 4968149, 2837531, 2387276]⟩,
⟨29424,149236801866,48418368395,0,0,0,0,[202924353, 170456466, 202924353, 241028609, 202924353, 170456466, 188413036, 188413036, 170456466, 170456466, 188413036, 164510019, 164510019, 164510019, 188413036, 164510019, 164510019, 164510019, 170456466, 153912746, 90970678, 113937003, 113937008, 138925108, 165120359],[1839006, 2231326, 1839006, 1525078, 1839006, 2231326, 2014351, 2014351, 2231326, 2231326, 2014351, 2330396, 2330396, 2330396, 2014351, 2330396, 2330396, 2330396, 2231326, 2506951, 4375330, 3448401, 3448401, 2799232, 2320228]⟩,
⟨50208,105726387340,18231458255,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67444206, 80404006, 80404010, 136086747, 161095917],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5968359, 4968150, 4968149, 2861590, 2387276]⟩,
⟨47855,108257046072,19907029366,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 82265302, 82265306, 135909867, 162957213],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2656032, 2656032, 3525997, 5654020, 5654020, 5654020, 2947396, 5654020, 5654020, 5654020, 2947396, 6056323, 6101495, 4857400, 4857400, 2865476, 2356266]⟩,
⟨60285,106601238593,21596807895,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 84142480, 84142485, 134266140, 161932998],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2601443, 2601443, 3898184, 5231975, 5231975, 5231975, 3898184, 5231975, 5231975, 5231975, 3898184, 5605807, 7741114, 4745706, 4745705, 2901588, 2373330]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 102527965191502983 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 102527965191502983 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 102527965191502983 ≤ 104920881559720442 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,384931182],
![0,0,0,0],
![0,40468009816,1768404278,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1010095463],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![293098829920,414356222425,58298247802,1975247929],
![4032476257603,0,0,0],
![40664071029912,0,0,0],
![0,1069310790257,71259369286,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939713289,106619338475,21601405778,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,127952967309,17777144661,402137728]
    | 3 => ![414342921044,120959148601,19359677907,437540916]
    | 4 => ![414342920156,127952967309,17777144661,437540916]
    | 5 => ![1380180871372,105744256156,18235437844,524693522]
    | 7 => ![1510947868519,105763286668,18249948385,477101402]
    | 9 => ![1354109266906,103732095008,20655888828,535643274]
    | 10 => ![1509746511832,105744256156,18235437844,477507928]
    | 12 => ![1289632427342,104978524100,20346444592,562722740]
    | 13 => ![1520035165734,105907372244,19207942086,474028096]
    | 15 => ![2544734374954,105744256156,18235437844,477507928]
    | 16 => ![3376545608077,140991987627,45311868082,274012940]
    | 17 => ![2176743615081,105744256156,18235437844,477507928]
    | 18 => ![2117304008824,108275414975,19911271868,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127931401902,17773178193,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 81221624, 86458585, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6293712, 6293712, 6293712, 6030563, 6293712, 6293712, 6293712, 6030563, 6740623, 11067780, 4919500, 4607894, 2831419, 2312176]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 80711671, 88216255, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6219144, 11334972, 4949843, 4514512, 2833689, 2312176]⟩,
⟨67524,127931401902,17773178193,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 80711671, 86458585, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6293712, 6293712, 6293712, 6214145, 6293712, 6293712, 6293712, 6214145, 6740623, 11334972, 4949843, 4607894, 2833689, 2312176]⟩,
⟨52162,105726298426,18231453407,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166112672],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4577607, 4577607, 2802540, 2303695]⟩,
⟨53724,105745325847,18245957412,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 86983713, 86983713, 139163645, 166128788],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2900893, 2900893, 4024905, 6135125, 6135125, 6135125, 4024905, 6135125, 6135125, 6135125, 4024905, 6573409, 7951041, 4576793, 4576793, 2793991, 2303427]⟩,
⟨51492,103714464142,20651514174,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 87328152, 89655916, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5459667, 5459667, 5459667, 4433146, 5459667, 5459667, 5459667, 4433146, 5848990, 8619093, 4559388, 4441766, 2804245, 2296900]⟩,
⟨54930,105726298426,18231451943,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 86967597, 86967597, 139160070, 166112672],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2903032, 2903032, 4027725, 6139443, 6139443, 6139443, 4027725, 6139443, 6139443, 6139443, 4027725, 6578541, 7955712, 4577607, 4577607, 2794070, 2303695]⟩,
⟨51440,104960690759,20342112856,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 86380898, 89312226, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5540435, 5540435, 5540435, 4620408, 5540435, 5540435, 5540435, 4620408, 5935153, 8924853, 4612517, 4459133, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759629,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 88047727, 88047727, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2759695, 2759695, 4003577, 5850013, 5850013, 5850013, 4003577, 5850013, 5850013, 5850013, 4003577, 6266930, 7915709, 4523028, 4523028, 2793397, 2291272]⟩,
⟨49350,105726298426,18231465340,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 86967597, 86967597, 142239989, 166112672],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5236875, 4577607, 4577607, 2726405, 2303695]⟩,
⟨29424,140968304106,45303582983,0,0,0,0,[222215699, 202924353, 202924353, 202924353, 222215699, 202924353, 202064503, 170456466, 250671240, 202924353, 202064503, 154300018, 154300018, 154300018, 202064503, 154300018, 154300018, 154300018, 202064503, 144360443, 97038146, 117040538, 117040538, 144715295, 170637909],[1680071, 1839006, 1839006, 1839006, 1680071, 1839006, 1849395, 2231326, 1445636, 1839006, 1849395, 2500499, 2500499, 2500499, 1849395, 2500499, 2500499, 2500499, 1849395, 2679819, 4088018, 3353092, 3353092, 2672023, 2229134]⟩,
⟨50208,105726298426,18231458016,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67444206, 86967597, 86967597, 141144921, 166112672],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5968359, 4577607, 4577607, 2750463, 2303695]⟩,
⟨47855,108257046072,19907029354,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 88828893, 88828893, 140968041, 167973968],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2656032, 2656032, 3525997, 5654020, 5654020, 5654020, 2947396, 5654020, 5654020, 5654020, 2947396, 6056323, 6101495, 4483556, 4483556, 2754349, 2272686]⟩,
⟨60285,106601238593,21596808113,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 90425543, 90706072, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2601443, 2601443, 3898184, 5231975, 5231975, 5231975, 3898184, 5231975, 5231975, 5231975, 3898184, 5605807, 7741114, 4402876, 4388701, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 104314751229417950 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 104314751229417950 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 104314751229417950 ≤ 106707667597635409 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![308029547759,68050907869,4014572480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1048206535],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7250676076,0,251820333],
![0,0,0,0],
![78139656496,390027411580,60323590848,1951565048],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1069796784928,67909649442,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717054116,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,132026724514,16855353345,402137103]
    | 3 => ![414342916038,121943888744,19136852047,437540770]
    | 4 => ![414342916038,132026724514,16855353345,437540770]
    | 5 => ![1380180872380,104768533582,17491781702,524693522]
    | 7 => ![1510947868519,105763286668,18249948440,477101402]
    | 9 => ![1354109285683,103732095008,20655888720,535643274]
    | 10 => ![1509746511832,105744241752,18235437713,477507738]
    | 12 => ![1289632445769,104978524100,20346444296,562722740]
    | 13 => ![1520035165734,105907372244,19207941937,474028096]
    | 15 => ![1818665955296,104768533582,17491781702,498330637]
    | 16 => ![2515070524598,132511820780,38814039320,332468804]
    | 17 => ![1644777445352,104768533582,17491781702,498330637]
    | 18 => ![1612869430078,105673852309,18181817875,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132004497349,16851536617,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68398662, 68398662, 68398662, 83853751, 68398662, 68398662, 68398662, 83853751, 63992613, 39196622, 84937980, 90179014, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5881687, 5881687, 5881687, 4762885, 5881687, 5881687, 5881687, 4762885, 6300447, 10405782, 4698372, 4415333, 2831419, 2312176]⟩,
⟨67524,121923299477,19132664703,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92713003, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4728715, 4287290, 2833689, 2312176]⟩,
⟨67524,132004497349,16851536617,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63992613, 38340451, 84428028, 90179014, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6300447, 10645157, 4728715, 4415333, 2833689, 2312176]⟩,
⟨52162,104750734352,17487918068,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 129133695, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 90885875, 90885875, 138774508, 166310521],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 3014346, 2681578, 3642124, 5699261, 5699261, 5699261, 3642124, 5699261, 5699261, 5699261, 3642124, 6104584, 8098266, 4379616, 4379616, 2802540, 2300399]⟩,
⟨53724,105745325847,18245957467,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 91727947, 91727947, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2582689, 2582689, 3421172, 5501371, 5501371, 5501371, 3392743, 5501371, 5501371, 5501371, 3392743, 5893479, 7599665, 4337065, 4337065, 2793991, 2291581]⟩,
⟨51492,103714464142,20651514066,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 91044509, 94400149, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4941346, 4941346, 4941346, 3692454, 4941346, 4941346, 4941346, 3692454, 5297422, 8209643, 4371600, 4202038, 2804245, 2296900]⟩,
⟨54930,105726284024,18231451812,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 91711830, 91711830, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2584311, 2584311, 3423773, 5505158, 5505158, 5505158, 3394610, 5505158, 5505158, 5505158, 3394610, 5897519, 7603896, 4337880, 4337880, 2794070, 2291621]⟩,
⟨51440,104960690759,20342112560,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 90097255, 94056459, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5007160, 5007160, 5007160, 3821383, 5007160, 5007160, 5007160, 3821383, 5363758, 8485451, 4419465, 4219405, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 92791960, 92791960, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2475614, 2475614, 3378616, 5265384, 5265384, 5265384, 3378616, 5265384, 5265384, 5265384, 3378616, 5641777, 7567656, 4283300, 4283300, 2793397, 2291272]⟩,
⟨49350,104750734352,17487930000,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 132702289, 70484481, 70484481, 70484481, 132702289, 65944070, 60907618, 90885875, 90885875, 140079353, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 2935945, 5699261, 5699261, 5699261, 2935945, 6104584, 6628064, 4379616, 4379616, 2773873, 2300399]⟩,
⟨29424,132489514813,38806809755,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 154255705, 154255705, 250191361, 202924353, 170456466, 140365682, 140365682, 140365682, 171350246, 140365682, 140365682, 140365682, 170456466, 131323721, 78084912, 108100633, 114567837, 142151715, 168884076],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 2501237, 2501237, 1449589, 1839006, 2231326, 2767583, 2767583, 2767583, 2220526, 2767583, 2767583, 2767583, 2231326, 2966232, 5128642, 3651422, 3426458, 2728344, 2257523]⟩,
⟨50208,104750734352,17487922677,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 123052097, 70484481, 70484481, 70484481, 123052097, 65944070, 56618538, 90885875, 90885875, 139561895, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3725969, 3725969, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3184700, 5699261, 5699261, 5699261, 3184700, 6104584, 7146253, 4379616, 4379616, 2785242, 2300399]⟩,
⟨47855,105655906016,18177856301,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 146945235, 148909651, 114368723, 72745994, 72745994, 72745994, 121281302, 72745994, 72745994, 72745994, 121281302, 68059903, 55831499, 91652276, 91652276, 139466943, 167047331],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2623032, 2590304, 3433384, 5519153, 5519153, 5519153, 3234303, 5519153, 5519153, 5519153, 3234303, 5912449, 7247549, 4340889, 4340889, 2787328, 2288124]⟩,
⟨54277,105045930540,17713118990,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 145791673, 145791673, 111973988, 71222785, 71222785, 71222785, 113176557, 71222785, 71222785, 71222785, 113176557, 66634814, 52229301, 91136078, 91136078, 139032354, 166560724],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2648375, 2648375, 3516686, 5640462, 5640462, 5640462, 3474854, 5640462, 5640462, 5640462, 3474854, 6041859, 7760714, 4366973, 4366973, 2796876, 2296231]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 102913241023006452 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 102913241023006452 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 102913241023006452 ≤ 105238896384117562 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28514748875,0,191741614],
![0,0,0,0],
![308029547759,69032436832,4014572480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1048206535],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7250676076,0,259770080],
![0,0,0,0],
![78139656496,339106256457,56217288056,2156212340],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1144488877833,67678185215,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,108135617571,16877330966,551975759]
  | some i => match i.val with
    | 1 => ![449053924003,132818287567,16676242144,402137230]
    | 3 => ![414342916038,122676654170,18971044865,437540770]
    | 4 => ![414342916038,132818287567,16676242144,437540770]
    | 5 => ![1380180872380,104768123969,17491781530,524693522]
    | 7 => ![1510947868519,105763286668,18249948364,477101402]
    | 9 => ![1354109258888,104713712900,20655888720,535643274]
    | 10 => ![1509746511832,105744241752,18235438090,477507738]
    | 12 => ![1289632427342,105960053064,20346444296,562722740]
    | 13 => ![1520035165734,105907372244,19207941999,474028096]
    | 15 => ![1741009576057,104768123969,17491781530,498330764]
    | 16 => ![2343858397760,127414378152,34853555117,332468804]
    | 17 => ![1448177618683,104768123969,17491781530,498330764]
    | 18 => ![1414077651707,104735570054,18116968010,510457310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132795931817,16672454511,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 67811646, 67811646, 67811646, 83853751, 67811646, 67811646, 67811646, 83853751, 63443411, 39196622, 80968007, 85419356, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5934993, 5934993, 5934993, 4762885, 5934993, 5934993, 5934993, 4762885, 6356854, 10405782, 4934591, 4669730, 2942546, 2395757]⟩,
⟨67524,122655945870,18966884455,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87968121, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4971234, 4527051, 2944815, 2395757]⟩,
⟨67524,132795931817,16672454511,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63443411, 38340451, 80359434, 85419356, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6356854, 10645157, 4971234, 4669730, 2944815, 2395757]⟩,
⟨52162,104750324806,17487917897,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 86325145, 86325150, 133716334, 161492699],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2681578, 2681578, 3642124, 5699261, 5699261, 5699261, 3642124, 5699261, 5699261, 5699261, 3642124, 6104584, 8098266, 4615834, 4615834, 2913667, 2380666]⟩,
⟨53724,105745325847,18245957391,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 87167217, 87167222, 134105471, 161823079],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2582689, 2582689, 3421172, 5501371, 5501371, 5501371, 3392743, 5501371, 5501371, 5501371, 3392743, 5893479, 7599665, 4567521, 4567520, 2905118, 2375162]⟩,
⟨51492,104695922575,20651514066,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 86967597, 89839424, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4941346, 4941346, 4941346, 3692454, 4941346, 4941346, 4941346, 3692454, 5297422, 8209643, 4577607, 4432493, 2915372, 2380481]⟩,
⟨54930,105726284024,18231452189,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 87151101, 87151106, 134101896, 161820633],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2584311, 2584311, 3423773, 5505158, 5505158, 5505158, 3394610, 5505158, 5505158, 5505158, 3394610, 5897519, 7603896, 4568335, 4568335, 2905196, 2375202]⟩,
⟨51440,105942060279,20342112560,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 87125038, 89495734, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5007160, 5007160, 5007160, 3821383, 5007160, 5007160, 5007160, 3821383, 5363758, 8485451, 4569652, 4449860, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759542,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 88231231, 88231235, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2475614, 2475614, 3378616, 5265384, 5265384, 5265384, 3378616, 5265384, 5265384, 5265384, 3378616, 5641777, 7567656, 4513756, 4513755, 2904524, 2374853]⟩,
⟨49350,104750324806,17487929829,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 86325145, 86325150, 134790089, 161492699],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3035104, 5699261, 5699261, 5699261, 3035104, 6104584, 6848994, 4615834, 4615834, 2890077, 2380666]⟩,
⟨29424,127392900236,34846968910,0,0,0,0,[170456466, 170456466, 189925806, 189925806, 189925806, 189925806, 144754044, 144754044, 170456466, 170456466, 161848585, 127385659, 127385659, 127385659, 161848585, 127385659, 127385659, 127385659, 161848585, 119179834, 73861847, 105608322, 105608327, 136584047, 163518759],[2231326, 2231326, 1996071, 1996071, 1996071, 1996071, 2671172, 2671172, 2231326, 2231326, 2374737, 3063311, 3063311, 3063311, 2374737, 3063311, 3063311, 3063311, 2374737, 3293168, 5430287, 3738118, 3738117, 2850664, 2346911]⟩,
⟨50208,104750324806,17487922506,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 86325145, 86325150, 133918679, 161492699],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3510858, 5699261, 5699261, 5699261, 3510858, 6104584, 7833230, 4615834, 4615834, 2909222, 2380666]⟩,
⟨47855,104717776179,18113016970,0,0,0,0,[114584496, 114584496, 114584496, 114584496, 114584496, 114584496, 93154532, 93154532, 148474590, 148474590, 110249073, 72533456, 72533456, 72533456, 110249073, 72533456, 72533456, 72533456, 110249073, 67861056, 50928165, 87019520, 87019525, 133817204, 161625866],[3425878, 3425878, 3425878, 3425878, 3425878, 3425878, 4264980, 4264980, 2597552, 2597552, 3576687, 5536080, 5536080, 5536080, 3576687, 5536080, 5536080, 5536080, 3576687, 5930506, 7965816, 4574984, 4574983, 2911451, 2378447]⟩,
⟨47901,108117271378,16873565731,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 140158192, 140158192, 107398223, 68470691, 68470691, 68470691, 107398223, 68470691, 68470691, 68470691, 107398223, 64060003, 49661089, 85642694, 85642699, 133664337, 160810248],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2772141, 2772141, 3675855, 5875146, 5875146, 5875146, 3675855, 5875146, 5875146, 5875146, 3675855, 6293525, 8172912, 4656441, 4656441, 2914809, 2392036]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 99774829425064413 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 99774829425064413 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 99774829425064413 ≤ 102054449955745877 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![308029547759,68050907869,4014572480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1048206535],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7250676076,0,259770080],
![0,0,0,0],
![78139656496,390027411580,60323590848,1943615301],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1069796784928,67909649442,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,108135535988,16877331098,551975759]
  | some i => match i.val with
    | 1 => ![449053924003,132026724514,16855353345,402137103]
    | 3 => ![414342916038,121943888744,19136852047,437540770]
    | 4 => ![414342916038,132026724514,16855353345,437540770]
    | 5 => ![1380180872380,104768533582,17491781702,524693522]
    | 7 => ![1510947868519,105763286668,18249948440,477101402]
    | 9 => ![1354109285683,103732095008,20655888720,535643274]
    | 10 => ![1509746511832,105744241752,18235437713,477507738]
    | 12 => ![1289632445769,104978524100,20346444296,562722740]
    | 13 => ![1520035165734,105907372244,19207941937,474028096]
    | 15 => ![1741009576057,104768533582,17491781702,498330637]
    | 16 => ![2284105924474,125515632936,35610283306,332468804]
    | 17 => ![1448177618683,104768533582,17491781702,498330637]
    | 18 => ![1410279554804,104242100651,18214454670,512052394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132004497349,16851536617,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68398662, 68398662, 68398662, 83853751, 68398662, 68398662, 68398662, 83853751, 63992613, 39196622, 84937980, 90179014, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5881687, 5881687, 5881687, 4762885, 5881687, 5881687, 5881687, 4762885, 6300447, 10405782, 4698372, 4415333, 2831419, 2312176]⟩,
⟨67524,121923299477,19132664703,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92713003, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4728715, 4287290, 2833689, 2312176]⟩,
⟨67524,132004497349,16851536617,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63992613, 38340451, 84428028, 90179014, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6300447, 10645157, 4728715, 4415333, 2833689, 2312176]⟩,
⟨52162,104750734352,17487918068,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 90885875, 90885875, 138774508, 166310521],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2681578, 2681578, 3642124, 5699261, 5699261, 5699261, 3642124, 5699261, 5699261, 5699261, 3642124, 6104584, 8098266, 4379616, 4379616, 2802540, 2300399]⟩,
⟨53724,105745325847,18245957467,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 91727947, 91727947, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2582689, 2582689, 3421172, 5501371, 5501371, 5501371, 3392743, 5501371, 5501371, 5501371, 3392743, 5893479, 7599665, 4337065, 4337065, 2793991, 2291581]⟩,
⟨51492,103714464142,20651514066,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 91044509, 94400149, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4941346, 4941346, 4941346, 3692454, 4941346, 4941346, 4941346, 3692454, 5297422, 8209643, 4371600, 4202038, 2804245, 2296900]⟩,
⟨54930,105726284024,18231451812,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 146945235, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 91711830, 91711830, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2584311, 2623032, 3423773, 5505158, 5505158, 5505158, 3394610, 5505158, 5505158, 5505158, 3394610, 5897519, 7603896, 4337880, 4337880, 2794070, 2291621]⟩,
⟨51440,104960690759,20342112560,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 146945235, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 90097255, 94056459, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2623032, 2557268, 3821383, 5007160, 5007160, 5007160, 3821383, 5007160, 5007160, 5007160, 3821383, 5363758, 8485451, 4419465, 4219405, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 92791960, 92791960, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2475614, 2475614, 3378616, 5265384, 5265384, 5265384, 3378616, 5265384, 5265384, 5265384, 3378616, 5641777, 7567656, 4283300, 4283300, 2793397, 2291272]⟩,
⟨49350,104750734352,17487930000,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 129133695, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 90885875, 90885875, 139848263, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 3014346, 2681578, 3557062, 5699261, 5699261, 5699261, 3035104, 5699261, 5699261, 5699261, 3035104, 6104584, 6848994, 4379616, 4379616, 2778950, 2300399]⟩,
⟨29424,125494463460,35603574174,0,0,0,0,[170456466, 185083989, 185083989, 170456466, 185083989, 170456466, 141437996, 141437996, 202924353, 231476010, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 104707444, 111009526, 141464410, 168413867],[2231326, 2054577, 2054577, 2231326, 2054577, 2231326, 2744024, 2744024, 1839006, 1603779, 2429983, 2998263, 2998263, 2998263, 2429983, 2998263, 2998263, 2998263, 2429983, 3228172, 5547663, 3769455, 3550235, 2743444, 2265357]⟩,
⟨50208,104750734352,17487922677,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 90885875, 90885875, 138976853, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3510858, 5699261, 5699261, 5699261, 3510858, 6104584, 7833230, 4379616, 4379616, 2798095, 2300399]⟩,
⟨47855,104224386938,18210487795,0,0,0,0,[114276732, 114276732, 114276732, 114276732, 114276732, 114276732, 92943752, 92943752, 149128604, 149128604, 110038293, 72852958, 72852958, 72852958, 110038293, 72852958, 72852958, 72852958, 110038293, 68159976, 50834483, 91688525, 91688525, 138864076, 166634888],[3436584, 3436584, 3436584, 3436584, 3436584, 3436584, 4275630, 4275630, 2586656, 2586656, 3584019, 5510635, 5510635, 5510635, 3584019, 5510635, 5510635, 5510635, 3584019, 5903362, 7980583, 4339057, 4339057, 2800573, 2294995]⟩,
⟨47901,108117189808,16873565863,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 140158192, 129133695, 107398223, 68470691, 68470691, 68470691, 107398223, 68470691, 68470691, 68470691, 107398223, 64060003, 49661089, 90203424, 90203424, 138722511, 165628070],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2772141, 3014346, 3675855, 5875146, 5875146, 5875146, 3675855, 5875146, 5875146, 5875146, 3675855, 6293525, 8172912, 4414100, 4414100, 2803683, 2311769]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 101613960809566802 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 101613960809566802 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 101613960809566802 ≤ 103893581340248266 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,384931182],
![0,0,0,0],
![0,41444189323,2512060544,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989272887],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![293098829920,363281353857,52388651099,2326736423],
![2829514127370,0,0,0],
![40167265003028,0,0,0],
![0,1144161946063,72830222791,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717054232,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,132026724514,16855353204,402136946]
    | 3 => ![414342921044,121943888746,19136851719,437541396]
    | 4 => ![414342920156,132026724514,16855353204,437541396]
    | 5 => ![1380180871372,104768131315,17491781818,524693522]
    | 7 => ![1510947868519,105763286668,18249948556,477101402]
    | 9 => ![1354109258888,103732183936,20655888904,535643274]
    | 10 => ![1509746511832,105744241752,18235437865,477507738]
    | 12 => ![1289632427342,104978524100,20346444668,562722740]
    | 13 => ![1520035165734,105907372244,19207942162,474028096]
    | 15 => ![1956093151690,104768131315,17491781818,498331031]
    | 16 => ![2667040796520,132511820780,36889425485,332468804]
    | 17 => ![1592771852453,104768131315,17491781818,498331031]
    | 18 => ![1505307061487,105673852309,18181817911,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132004497349,16851536476,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 75838149, 79697149, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6353674, 6353674, 6353674, 6030563, 6353674, 6353674, 6353674, 6030563, 6803624, 11067780, 5284128, 5017067, 2942546, 2395757]⟩,
⟨67524,121923299479,19132664375,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 75229576, 82231138, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6111175, 11334972, 5326244, 4859433, 2944815, 2395757]⟩,
⟨67524,132004497349,16851536476,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 75229576, 79697149, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6353674, 6353674, 6353674, 6214145, 6353674, 6353674, 6353674, 6214145, 6803624, 11334972, 5326244, 5017067, 2944815, 2395757]⟩,
⟨52162,104750332151,17487918184,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161293766],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4968150, 4968149, 2913667, 2383980]⟩,
⟨53724,105745325847,18245957583,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 81246078, 81246082, 134105471, 161823079],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2791286, 2791286, 4024905, 5913803, 5913803, 5913803, 4024905, 5913803, 5913803, 5913803, 4024905, 6334432, 7951041, 4918045, 4918045, 2905118, 2375162]⟩,
⟨51492,103714553056,20651514250,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 83125625, 83918285, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5277759, 5277759, 5277759, 4433146, 5277759, 5277759, 5277759, 4433146, 5655101, 8619093, 4806210, 4759045, 2915372, 2380481]⟩,
⟨54930,105726284024,18231451964,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 81229961, 81229966, 134101896, 161820633],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2793425, 2793425, 4027725, 5918122, 5918122, 5918122, 4027725, 5918122, 5918122, 5918122, 4027725, 6339002, 7955712, 4919004, 4919004, 2905196, 2375202]⟩,
⟨51440,104960690759,20342112932,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 81995181, 83574595, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5347944, 5347944, 5347944, 4620408, 5347944, 5347944, 5347944, 4620408, 5730667, 8924853, 4873473, 4779495, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759705,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 82310091, 82310096, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2674504, 2674504, 4003577, 5643495, 5643495, 5643495, 4003577, 5643495, 5643495, 5643495, 4003577, 6045094, 7915709, 4854735, 4854735, 2904524, 2374853]⟩,
⟨49350,104750332151,17487930116,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 80404006, 80404010, 135430135, 161293766],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3179592, 6139443, 6139443, 6139443, 3179592, 6578541, 6504929, 4968150, 4968149, 2876015, 2383980]⟩,
⟨29424,132489514813,36882508563,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 162689524, 162689524, 202924353, 237545697, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 101948360, 101948364, 137545775, 164176709],[1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2360726, 2360726, 1839006, 1553773, 2360726, 3014346, 3014346, 3014346, 2360726, 3014346, 3014346, 3014346, 2360726, 3247357, 5028100, 3880357, 3880357, 2829535, 2335949]⟩,
⟨50208,104750332151,17487922793,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 80404006, 80404010, 134348963, 161293766],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3832861, 3832861, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3832861, 6139443, 6139443, 6139443, 3832861, 6578541, 7639278, 4968150, 4968149, 2899768, 2383980]⟩,
⟨47855,105655906016,18177856337,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 98217447, 98217447, 138829695, 138829695, 98217447, 67821704, 67821704, 67821704, 98217447, 67821704, 67821704, 67821704, 98217447, 63452819, 50882760, 81170407, 81170412, 134088685, 161811595],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 4038144, 4038144, 2801328, 2801328, 4038144, 5934080, 5934080, 5934080, 4038144, 5934080, 5934080, 5934080, 4038144, 6355888, 7972973, 4922548, 4922547, 2905487, 2375353]⟩,
⟨54277,105045930540,17713119106,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 80654209, 80654213, 133974180, 161543969],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2869829, 2869829, 4128455, 6072399, 6072399, 6072399, 4128455, 6072399, 6072399, 6072399, 4128455, 6502257, 8125705, 4953262, 4953262, 2908002, 2379812]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 99930236790481177 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 99930236790481177 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 99930236790481177 ≤ 102255892151592287 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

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
def p_24_16_0_0_0 : Profile := ⟨HS44, ML96, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_24_16_0_0_0_seedTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 0) i k = p_24_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = (6825855712629565630890951441933565219810083674683 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
theorem p_24_16_0_0_0_valid : p_24_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_0_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0

section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS45, ML99, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = (6805257078644331298217739137483052719641302233308 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
theorem p_24_16_16_0_0_valid : p_24_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_16_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0

section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS46, ML102, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (1834890793300467874198514897887240176511096541 / 1611726898266594980557927504125509025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0

section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS47, ML105, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = (12888540933919149264052621622983293084090093437 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ML107.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
theorem p_24_24_8_0_0_valid : p_24_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_8_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0

section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS48, ML108, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = (12929890346357348661202065416036076375936373787 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
theorem p_24_8_8_0_0_valid : p_24_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_8_8_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0

section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS49, ML111, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = (6765196607656448390441797252368685976320183830283 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
theorem p_25_16_0_0_0_valid : p_25_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_16_0_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0

section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS50, ML112, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = (6699549215874562652247581887177488080530230569308 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
theorem p_25_17_16_0_0_valid : p_25_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_16_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0

section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS51, ML113, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = (6720147849859796984920794191628000580699012010683 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
theorem p_25_17_1_0_0_valid : p_25_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_1_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0

section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS52, ML114, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = (6741128367122751875410575368828102454570981803833 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ML116.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
theorem p_25_1_0_0_0_valid : p_25_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_1_0_0_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0

section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS53, ML117, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = (5618632769838852962525354284624766004733432079 / 4867491212933746218048608621832337725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
theorem p_25_24_16_0_0_valid : p_25_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_16_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0

section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS54, ML120, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = (1817812238820414982615491497028844500662297741 / 1611726898266594980557927504125509025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
theorem p_25_24_24_0_0_valid : p_25_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_24_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0

section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS55, ML121, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = (12768991052558779022971457816974523353148501837 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ML107.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
theorem p_25_24_8_0_0_valid : p_25_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_8_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0

section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS56, ML122, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ML123.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = (5599443011678855204985459204179494121931769829 / 4867491212933746218048608621832337725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ML124.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
theorem p_25_25_0_0_0_valid : p_25_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_0_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0

section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS57, ML125, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = (1805128773335228792615130653230258856896168541 / 1611726898266594980557927504125509025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
theorem p_25_25_24_0_0_valid : p_25_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0

section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS58, ML126, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = (12680206794162475692968931910384423846785597437 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ML107.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
theorem p_25_25_8_0_0_valid : p_25_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_8_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0

section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS59, ML127, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = (5655587271777847671625161840369300321656998079 / 4867491212933746218048608621832337725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ML129.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
theorem p_25_8_0_0_0_valid : p_25_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0

section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS60, ML130, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = (12810340464996978420120901610027306644994782187 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
theorem p_25_8_8_0_0_valid : p_25_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_8_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0

section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS61, ML131, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = (5617282608087560110967182931403094201918163279 / 4867491212933746218048608621832337725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ML129.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
theorem p_25_9_0_0_0_valid : p_25_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0

section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS62, ML132, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (12721556206600675090118375703437207138631877787 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_8_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0

section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS63, ML132, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = (12721556206600675090118375703437207138631877787 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
theorem p_25_9_9_0_0_valid : p_25_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_9_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0

section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS64, ML133, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = (6184658348956819544743046147487700360878148164217 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
theorem p_26_0_0_0_0_valid : p_26_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_0_0_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0

section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS65, ML136, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (1652408097747067415012359763805475377084362909 / 1543092080381314889160652018760621025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W49 (by decide +kernel)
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
def p_26_2_0_0_0 : Profile := ⟨HS66, ML139, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_26_2_0_0_0_seedTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 0) i k = p_26_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = (837625582250315262206013316440839863018259436143 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
theorem p_26_2_0_0_0_valid : p_26_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_2_0_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0

section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS67, ML142, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = (6126582390438223618508274117490987038375430527817 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
theorem p_27_0_0_0_0_valid : p_27_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_0_0_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0

section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS68, ML143, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = (1960843537060908293360265197859113190676511 / 2065986952547655213665651133727425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
theorem p_27_10_10_0_0_valid : p_27_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_10_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0

section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS69, ML146, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = (1557601862335384824610788634205705169896844427 / 1538376006819258083428400898142837290 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
theorem p_27_10_8_0_0_valid : p_27_10_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_8_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0

section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS70, ML149, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = (1545495630810232754954345834478580889557236907 / 1538376006819258083428400898142837290 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
theorem p_27_11_8_0_0_valid : p_27_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_8_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_8_0_0

section Prof_p_27_11_9_0_0
def p_27_11_9_0_0 : Profile := ⟨HS71, ML149, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = (1545495630810232754954345834478580889557236907 / 1538376006819258083428400898142837290 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
theorem p_27_11_9_0_0_valid : p_27_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_9_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0

section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS72, ML150, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ML151.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = (6106495321055942923546967724322285186004926542667 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
theorem p_27_16_0_0_0_valid : p_27_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_0_0_0

section Prof_p_27_16_16_0_0
def p_27_16_16_0_0 : Profile := ⟨HS73, ML153, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = (6086773872587549327030807798278298397111916341292 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ML155.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
theorem p_27_16_16_0_0_valid : p_27_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_16_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_16_0_0

section Prof_p_27_17_0_0_0
def p_27_17_0_0_0 : Profile := ⟨HS74, ML156, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ML151.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = (6063364948620146759484062052602334967773424995067 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
theorem p_27_17_0_0_0_valid : p_27_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_0_0_0

section Prof_p_27_17_16_0_0
def p_27_17_16_0_0 : Profile := ⟨HS75, ML157, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = (6043643500151753162967902126558348178880414793692 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ML155.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
theorem p_27_17_16_0_0_valid : p_27_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_16_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_16_0_0

section Prof_p_27_17_17_0_0
def p_27_17_17_0_0 : Profile := ⟨HS76, ML157, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = (6043643500151753162967902126558348178880414793692 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ML155.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
theorem p_27_17_17_0_0_valid : p_27_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_17_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_17_0_0

section Prof_p_27_17_1_0_0
def p_27_17_1_0_0 : Profile := ⟨HS77, ML156, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ML151.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = (6063364948620146759484062052602334967773424995067 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
theorem p_27_17_1_0_0_valid : p_27_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_1_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_1_0_0

section Prof_p_27_1_0_0_0
def p_27_1_0_0_0 : Profile := ⟨HS78, ML158, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = (6083452018002427454445368445771036820143928980217 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
theorem p_27_1_0_0_0_valid : p_27_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_0_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0

section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS79, ML158, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = (6083452018002427454445368445771036820143928980217 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
theorem p_27_1_1_0_0_valid : p_27_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_1_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0

section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS80, ML159, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = (5082540815019430759651893747213537092124396821 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
theorem p_27_24_0_0_0_valid : p_27_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_0_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0

section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS81, ML162, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ML163.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = (5064239910956372637123129091391022320246440271 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
theorem p_27_24_16_0_0_valid : p_27_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_16_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0

section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS82, ML165, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = (1636056827447568277718781377613015732115180109 / 1543092080381314889160652018760621025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
theorem p_27_24_24_0_0_valid : p_27_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_24_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0

section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS83, ML166, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = (11494816444032863921241709298868454961853030413 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
theorem p_27_24_8_0_0_valid : p_27_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_8_0_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0

section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS84, ML169, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = (5045867341836273967481146258921233390156698021 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
theorem p_27_25_0_0_0_valid : p_27_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_0_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0

section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS85, ML170, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ML163.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = (5027566437773215844952381603098718618278741471 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
theorem p_27_25_17_0_0_valid : p_27_25_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_17_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0

section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS86, ML169, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = (5045867341836273967481146258921233390156698021 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
theorem p_27_25_1_0_0_valid : p_27_25_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_1_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0

section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS87, ML171, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = (1623913482838112484774310296479203250086394909 / 1543092080381314889160652018760621025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
theorem p_27_25_24_0_0_valid : p_27_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_24_0_0 W58 (by decide +kernel)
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

namespace p_24_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,0,12174120376,0],
![0,0,0,0],
![0,6678063783,0,0],
![0,78760130046,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,258479481],
![0,0,0,0],
![0,442906777279,75684301141,613737244],
![6637350673965,0,0,1140151472],
![0,0,0,0],
![40299213726966,947322328716,60183893502,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675724420,121560601292,23117290482,411117931]
  | some i => match i.val with
    | 1 => ![379917954010,113882559641,9823266326,451680169]
    | 3 => ![375235384581,113882559641,9823266326,457173568]
    | 4 => ![375235384581,113882559641,9823266326,457173568]
    | 5 => ![1838612350030,116470141219,19114180457,513506236]
    | 7 => ![1947406324389,117434659960,20245200987,474155466]
    | 9 => ![1840376549350,116485811634,19716810520,508079076]
    | 10 => ![1991907575122,118081361381,20707834570,463814667]
    | 12 => ![1830169028850,116395561153,19273596527,514025406]
    | 13 => ![2019924139360,118499045230,20999092762,457414562]
    | 15 => ![4032368155175,115426856958,17270246437,577660401]
    | 16 => ![5000992036850,272420741353,57719559630,362725483]
    | 17 => ![3205537967140,117084804004,19834942377,488428781]
    | 18 => ![3135105858989,116935430921,19659785227,494522756]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628226, 145831568, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 179818017, 151845879, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 129133695, 90428535, 67009122, 110852349, 110852365, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 2118631, 2541893, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 3014949, 4403605, 6009069, 3556413, 3556412, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 157929197, 93697380, 69693672, 112024391, 112024407, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2440523, 4238396, 5765241, 3515635, 3515634, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 179934841, 179934841, 151944530, 98733447, 98733447, 98733447, 146945235, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 111013983, 111476852, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2117219, 2117219, 2540249, 4017124, 4017124, 4017124, 2623556, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3550789, 3534685, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 170456466, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 146945235, 95034472, 70791763, 112503804, 112503820, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 2231772, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 2623556, 4173591, 5675923, 3498955, 3498954, 2601476, 2120529]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 179258935, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 151373766, 90889275, 66800780, 110836874, 111017563, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2125388, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 2549760, 4380319, 6027992, 3556951, 3550664, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 161984089, 95876259, 71483083, 112805626, 112805642, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2372953, 4137983, 5620855, 3488454, 3488453, 2600086, 2119839]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 187543638, 187543638, 161782134, 91158944, 91158944, 91158944, 171188072, 91158944, 91158944, 91158944, 171188072, 85099245, 121141183, 108941537, 108941552, 154344710, 183680077],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2025261, 2025261, 2376318, 4366690, 4366690, 4366690, 2222930, 4366690, 4366690, 4366690, 2222930, 4689714, 3238875, 3622894, 3622894, 2500253, 2071955]⟩,
⟨0,272419961010,0,0,0,0,0,[202924353, 170456466, 250671239, 202924353, 202924353, 202924353, 170456466, 202924353, 115173298, 170456466, 327800809, 216389017, 216389017, 216389017, 250671239, 216389017, 216389017, 216389017, 170456466, 202004776, 145042472, 149376275, 150857939, 157228291, 185789438],[1839373, 2231772, 1445925, 1839373, 1839373, 1839373, 2231772, 1839373, 3406077, 2231772, 1050459, 1728420, 1728420, 1728420, 1445925, 1728420, 1728420, 1728420, 2231772, 1850487, 2665368, 2583046, 2558356, 2452202, 2046461]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 203879281, 203879281, 175873870, 99099179, 99099179, 99099179, 170456466, 99099179, 99099179, 99099179, 186099095, 92511661, 100738717, 111599253, 111599268, 151883247, 182132708],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1831504, 1831504, 2166299, 4001653, 4001653, 4001653, 2231772, 4001653, 4001653, 4001653, 2042719, 4298323, 3932301, 3530426, 3530426, 2541271, 2090656]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 146945235, 202763632, 174911469, 98556898, 98556898, 98556898, 129133695, 98556898, 98556898, 98556898, 146945235, 92005428, 99000772, 111417743, 111417758, 146945235, 181989262],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2623556, 1841315, 2177930, 4024592, 4024592, 4024592, 3014949, 4024592, 4024592, 4024592, 2623556, 4323908, 4005816, 3536741, 3536741, 2623556, 2092389]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 128886273, 128886273, 146945235, 129133695, 173377050, 109261248, 109261248, 109261248, 173377050, 109261248, 109261248, 109261248, 173377050, 101998217, 76510762, 115000650, 115000665, 148960255, 180132989],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3021881, 3021881, 2623556, 3014949, 2196475, 3611771, 3611771, 3611771, 2196475, 3611771, 3611771, 3611771, 2196475, 3879024, 5238626, 3412084, 3412083, 2589978, 2114824]⟩]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 110396451244591198 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 110396451244591198 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 110396451244591198 ≤ 112818212456014376 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,0,12174120375,0],
![0,0,0,0],
![0,6678063783,0,0],
![0,78760130046,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258479481],
![0,8805534598,0,0],
![0,442906777279,9684276634,613737244],
![6637350673965,0,66000024507,1140151472],
![0,0,0,0],
![38171647123566,963316265611,54830986001,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675724420,121560601292,23117290483,411117931]
  | some i => match i.val with
    | 1 => ![379917954010,113882559641,9823265889,451680169]
    | 3 => ![375235384581,113882559641,9823265889,457173568]
    | 4 => ![375235384581,113882559641,9823265889,457173568]
    | 5 => ![1838612350030,116470141219,19114180627,513506236]
    | 7 => ![1947406324389,117434659960,20245200702,474155466]
    | 9 => ![1840376549350,116485811634,19716810582,508079076]
    | 10 => ![1991907575122,118081361381,20707834702,463814667]
    | 12 => ![1830169028850,116395480883,19273596697,514025406]
    | 13 => ![2019924139360,118499045230,20999092932,457414562]
    | 15 => ![4032368155175,115426856958,17270246438,577660401]
    | 16 => ![5061686019850,191475750563,56988824867,411899006]
    | 17 => ![3205537967140,117084804004,19834942378,488428781]
    | 18 => ![3135105858989,116935831693,19659785228,494522756]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628244, 139497828, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 179818017, 179818017, 151845879, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 129133695, 90428535, 67009122, 110852349, 110852384, 141480186, 173401071],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2118631, 2118631, 2541893, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 3014949, 4403605, 6009069, 3556413, 3556411, 2743646, 2196184]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 157929197, 93697380, 69693672, 112024391, 112024425, 141804064, 173622647],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2440523, 4238396, 5765241, 3515635, 3515633, 2736529, 2193506]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 146945235, 179934841, 151944530, 98733447, 98733447, 98733447, 151944530, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 111013983, 111476871, 141485438, 173404664],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2623556, 2117219, 2540249, 4017124, 4017124, 4017124, 2540249, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3550789, 3534684, 2743530, 2196141]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 189968681, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 160417525, 95034472, 70791763, 112503804, 112503839, 141936544, 173713281],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 1995952, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 2399058, 4173591, 5675923, 3498955, 3498953, 2733618, 2192411]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 179258935, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 151373766, 90889275, 66800780, 110836874, 111017582, 141455050, 173383875],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2125388, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 2549760, 4380319, 6027992, 3556951, 3550664, 2744198, 2196392]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 146945235, 95876259, 71483083, 112805626, 112805661, 142019949, 173770341],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2623556, 4137983, 5620855, 3488454, 3488452, 2731785, 2191721]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 187543638, 187543638, 161782134, 91158944, 91158944, 91158944, 171188072, 91158944, 91158944, 91158944, 170456466, 85099245, 121141183, 108941537, 108941571, 148010970, 177732402],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2025261, 2025261, 2376318, 4366690, 4366690, 4366690, 2222930, 4366690, 4366690, 4366690, 2231772, 4689714, 3238875, 3622894, 3622893, 2605797, 2143837]⟩,
⟨0,191474958269,0,0,0,0,0,[146945235, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 146945235, 327800809, 214126680, 214126680, 214126680, 146945235, 214126680, 202924353, 202924353, 202924353, 170456466, 146540127, 150100685, 150100720, 151075237, 179965376],[2623556, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 2231772, 2623556, 1050459, 1747063, 1747063, 1747063, 2623556, 1747063, 1839373, 1839373, 1839373, 2231772, 2632458, 2570975, 2570974, 2554735, 2116850]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 203879281, 203879281, 175873870, 99099179, 99099179, 99099179, 186099095, 99099179, 99099179, 99099179, 186099095, 92511661, 100738717, 111599253, 111599287, 145549507, 176185033],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1831504, 1831504, 2166299, 4001653, 4001653, 4001653, 2042719, 4001653, 4001653, 4001653, 2042719, 4298323, 3932301, 3530426, 3530425, 2654226, 2162538]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 202763632, 202763632, 170456466, 98556898, 98556898, 98556898, 146945235, 98556898, 98556898, 98556898, 115173298, 92005428, 99000772, 111417743, 111417777, 145339831, 173183013],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 1841315, 1841315, 2231772, 4024592, 4024592, 4024592, 2623556, 4024592, 4024592, 4024592, 3406077, 4323908, 4005816, 3536741, 3536740, 2658833, 2198820]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 128886273, 128886273, 146945235, 115173298, 173377050, 109261248, 109261248, 109261248, 173377050, 109261248, 109261248, 109261248, 146945235, 101998217, 76510762, 115000650, 115000684, 142626515, 174185314],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3021881, 3021881, 2623556, 3406077, 2196475, 3611771, 3611771, 3611771, 2196475, 3611771, 3611771, 3611771, 2623556, 3879024, 5238626, 3412084, 3412082, 2718456, 2186706]⟩]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 108500205300613859 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 108500205300613859 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 108500205300613859 ≤ 110921966512037037 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,425412838],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,683837461,0,0],
![0,0,0,58604380],
![0,32912886088,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,0],
![0,0,0,296384793],
![351501806738,496228781392,63962798630,1115361991],
![5790673600102,0,0,982690574],
![0,0,0,0],
![39488882833686,964848721054,69638134012,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675724422,121560601292,23117290554,411117931]
  | some i => match i.val with
    | 1 => ![379918035612,113882554988,9823265974,451680681]
    | 3 => ![375235368612,114033971249,9789374935,457173630]
    | 4 => ![375235368612,114033971249,9789374935,457173630]
    | 5 => ![1838612350032,116485776558,19114180698,516137199]
    | 7 => ![1947406319536,117434663362,20245200619,474154687]
    | 9 => ![1840376549352,116485783341,19716810653,509968621]
    | 10 => ![1991907584812,118081361381,20707834773,463814667]
    | 12 => ![1830169028852,116485976304,19273596768,513384197]
    | 13 => ![2019924139362,118499045230,20999093003,457414562]
    | 15 => ![4032368179732,116485776558,17270246509,603010359]
    | 16 => ![5076526494852,277978897404,56810148890,342444749]
    | 17 => ![3205537967142,117084803874,19834942449,485648989]
    | 18 => ![3135105843020,116935430921,19659785299,493058259]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 87962293, 88319170, 139497828, 172044872],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4528250, 4510213, 2787206, 2212575]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 88284050, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4511988, 2787512, 2212690]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 88284050, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4511988, 2787512, 2212690]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 95492830, 95492865, 141480186, 173401071],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4154202, 4154201, 2743646, 2196184]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 96664872, 96664906, 141804064, 173622647],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4104625, 4104623, 2736529, 2193506]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 95931095, 96117352, 141485438, 173404664],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4135664, 4127785, 2743530, 2196141]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 97144285, 97144320, 141936544, 173713281],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4084346, 4084344, 2733618, 2192411]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 95658028, 95658063, 141455050, 173383875],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4147215, 4147213, 2744198, 2196392]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 97446107, 97446142, 142019949, 173770341],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 4071579, 4071577, 2731785, 2191721]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 146945235, 74761620, 109529906, 93582018, 93582052, 148010970, 177715971],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2623556, 5359699, 3602424, 4244226, 4244225, 2605797, 2144035]⟩,
⟨0,277978117061,0,0,0,0,0,[202924353, 202924353, 250671239, 202924353, 202924353, 250671239, 202924353, 202924353, 129133695, 170456466, 250671239, 170456466, 202924353, 203974671, 170456466, 203974671, 203974671, 203974671, 170456466, 170456466, 135295050, 134556010, 134556044, 151119417, 179995601],[1839373, 1839373, 1445925, 1839373, 1839373, 1445925, 1839373, 1839373, 3014949, 2231772, 1445925, 2231772, 1839373, 1830718, 2231772, 1830718, 1830718, 1830718, 2231772, 2231772, 2879558, 2895798, 2895797, 2553999, 2116484]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 184131298, 184131298, 158838522, 84497166, 84497166, 84497166, 168073319, 84497166, 84497166, 84497166, 146945235, 82309647, 89127440, 96239734, 96239768, 145549507, 176185033],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2066501, 2066501, 2425370, 4725545, 4725545, 4725545, 2271484, 4725545, 4725545, 4725545, 2623556, 4855732, 4469363, 4122608, 4122607, 2654226, 2162538]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 183015649, 183015649, 157876121, 83476488, 83476488, 83476488, 146945235, 83476488, 83476488, 83476488, 146945235, 81567780, 87389494, 96058224, 96058258, 145339831, 176041587],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2079985, 2079985, 2441407, 4786289, 4786289, 4786289, 2623556, 4786289, 4786289, 4786289, 2623556, 4899882, 4557199, 4130286, 4130285, 2658833, 2164272]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 127410799, 127410799, 150881653, 150881653, 127410799, 98866983, 98866983, 98866983, 127410799, 98866983, 98866983, 98866983, 127410799, 93037457, 64899484, 99641131, 99641165, 142626515, 174185314],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3063219, 3063219, 2557961, 2557961, 3063219, 4011475, 4011475, 4011475, 3063219, 4011475, 4011475, 4011475, 3063219, 4271749, 6208544, 3978729, 3978727, 2718456, 2186706]⟩]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 105479375738794884 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 105479375738794884 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 105479375738794884 ≤ 107901136950218062 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,425412838],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024613,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,0,0,58604380],
![0,683837460,0,0],
![0,32912886088,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,296384793],
![0,0,0,0],
![351501806738,496085646654,9034267362,1115361991],
![5790673600102,0,55720077481,982690574],
![0,0,0,0],
![41616449437086,948997918897,57844704626,0],
![38408058643611,0,16354790673,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675724421,121560601292,23117290416,411117931]
  | some i => match i.val with
    | 1 => ![379918035610,113882606564,9823265974,451680681]
    | 3 => ![375235368612,114033971249,9789374628,457173630]
    | 4 => ![375235368612,114033971249,9789374628,457173630]
    | 5 => ![1838612350031,116485776559,19114180391,510558925]
    | 7 => ![1947406319535,117434663363,20245200921,474154687]
    | 9 => ![1840376549351,116485783341,19716810346,509968621]
    | 10 => ![1991907587939,118081361381,20707834532,463814667]
    | 12 => ![1830169028850,116486056575,19273596461,513384197]
    | 13 => ![2019924139361,118499045230,20999092696,457414562]
    | 15 => ![4032368179731,116485776559,17270246371,563005383]
    | 16 => ![4826831431751,263761489971,59816392376,350388918]
    | 17 => ![3205537967141,117084803875,19834942311,485648814]
    | 18 => ![3135105843019,116935430921,19659785172,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 87962293, 89139406, 145831568, 177992547],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4528250, 4468758, 2648028, 2140693]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 89104286, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4470533, 2648334, 2140808]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 89104286, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4470533, 2648334, 2140808]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 95910038, 96313101, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4136554, 4119505, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 97208544, 97485143, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4081627, 4069927, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 95931095, 96937588, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4135664, 4093089, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 97739687, 97964556, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4059160, 4049648, 2601476, 2120529]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 95809264, 96478299, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4140817, 4112517, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 98074076, 98266378, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 4045015, 4036881, 2600086, 2119839]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 146945235, 74761620, 109529906, 94402273, 94402288, 154344710, 183663646],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2623556, 5359699, 3602424, 4202770, 4202770, 2500253, 2072153]⟩,
⟨0,263760709628,0,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 250671239, 202924353, 250671239, 202924353, 146945235, 146945235, 272968595, 213281926, 202924353, 213281926, 170456466, 213281926, 213281926, 213281926, 250671239, 199104226, 129133695, 131575786, 138491559, 156709818, 185434732],[2231772, 1839373, 2231772, 2231772, 1445925, 1839373, 1445925, 1839373, 2623556, 2623556, 1331600, 1754024, 1839373, 1754024, 2231772, 1754024, 1754024, 1754024, 1445925, 1885542, 3014949, 2961286, 2809318, 2460842, 2050748]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 184131298, 184131298, 158838522, 84497166, 84497166, 84497166, 168073319, 84497166, 84497166, 84497166, 146945235, 82309647, 89127440, 97059989, 97060004, 151883247, 182132708],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2066501, 2066501, 2425370, 4725545, 4725545, 4725545, 2271484, 4725545, 4725545, 4725545, 2623556, 4855732, 4469363, 4087911, 4087911, 2541271, 2090656]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 183015649, 183015649, 157876121, 83476488, 83476488, 83476488, 129133695, 83476488, 83476488, 83476488, 146945235, 81567780, 87389494, 96878479, 96878494, 151673571, 181989262],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2079985, 2079985, 2441407, 4786289, 4786289, 4786289, 3014949, 4786289, 4786289, 4786289, 2623556, 4899882, 4557199, 4095589, 4095589, 2544764, 2092389]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 127410799, 127410799, 150881653, 150881653, 127410799, 98866983, 98866983, 98866983, 127410799, 98866983, 98866983, 98866983, 127410799, 93037457, 64899484, 100461386, 100461401, 148960255, 180132989],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3063219, 3063219, 2557961, 2557961, 3063219, 4011475, 4011475, 4011475, 3063219, 4011475, 4011475, 4011475, 3063219, 4271749, 6208544, 3944032, 3944031, 2589978, 2114824]⟩]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 107429645169334137 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 107429645169334137 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 107429645169334137 ≤ 109851406380757315 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,438689412],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,0,0,45327807],
![0,33596723548,0,0],
![0,0,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,296384793],
![0,0,0,0],
![351501806738,504229451746,9034267362,1115361991],
![6029120474122,0,56873543524,944823480],
![43345917861666,926061535645,0,0],
![0,0,62344652483,0],
![39141097520010,0,15652209273,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675754148,121560601292,23117290302,411117931]
  | some i => match i.val with
    | 1 => ![379918035612,113882565182,9823266364,451680246]
    | 3 => ![375235368612,114033971249,9789374599,457173629]
    | 4 => ![375235368612,114033971249,9789374599,457173629]
    | 5 => ![1838612350032,116485776559,19114180362,525951846]
    | 7 => ![1947406319536,117434663363,20245200892,474155471]
    | 9 => ![1840376549352,116485783341,19716810317,525111331]
    | 10 => ![1991907592216,118081361381,20707834532,463814667]
    | 12 => ![1830169028852,116485983360,19273596432,529971071]
    | 13 => ![2019924139362,118499045230,20999092667,457414562]
    | 15 => ![4032368179732,116485776559,17270246178,563005916]
    | 16 => ![4826831431752,258652534501,59816392376,411899006]
    | 17 => ![3205537967142,117084803875,19834942090,485648814]
    | 18 => ![3135105843020,116935430921,19659785572,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 88738711, 90334691, 151690028, 183493472],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4489009, 4408348, 2544490, 2074210]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 90299570, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4410123, 2544723, 2074325]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 90299570, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4410123, 2544723, 2074325]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 96505324, 97508385, 153672386, 184849671],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4111374, 4068944, 2511457, 2057819]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 97774237, 98680427, 153996264, 185071247],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4057699, 4019367, 2506060, 2055141]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 96525901, 98132872, 153677638, 184853264],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4110503, 4042528, 2511369, 2057776]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 98293275, 99159840, 154128744, 185161881],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4035743, 3999087, 2503852, 2054046]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 96406847, 97673583, 153647250, 184832475],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4115539, 4061956, 2511876, 2058027]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 115173298, 86915498, 59871806, 98620043, 99461662, 154212149, 185218941],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3406077, 4581623, 6748884, 4021921, 3986320, 2502462, 2053356]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 153162296, 74761620, 109529906, 95597572, 95597572, 160203170, 189164571],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2519957, 5359699, 3602424, 4149772, 4149772, 2402630, 2005670]⟩,
⟨0,258651754158,0,0,0,0,0,[202924353, 250671239, 146945235, 202924353, 202924353, 202924353, 170456466, 250671239, 146945235, 129133695, 250671239, 202924353, 202924353, 213281926, 202924353, 213281926, 213281926, 170456466, 250671239, 199104226, 129133695, 131358237, 139686843, 162568278, 190935657],[1839373, 1445925, 2623556, 1839373, 1839373, 1839373, 2231772, 1445925, 2623556, 3014949, 1445925, 1839373, 1839373, 1754024, 1839373, 1754024, 1754024, 2231772, 1445925, 1885542, 3014949, 2966066, 2783053, 2363218, 1984265]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 184131298, 184131298, 158838522, 84497166, 84497166, 84497166, 146945235, 84497166, 84497166, 84497166, 168073319, 82309647, 89127440, 98255288, 98255288, 157741707, 187633633],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2066501, 2066501, 2425370, 4725545, 4725545, 4725545, 2623556, 4725545, 4725545, 4725545, 2271484, 4855732, 4469363, 4037350, 4037350, 2443647, 2024173]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 183015649, 183015649, 157876121, 83476488, 83476488, 83476488, 103936881, 83476488, 83476488, 83476488, 103936881, 81567780, 87389494, 98073779, 98073779, 157532031, 187490187],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2079985, 2079985, 2441407, 4786289, 4786289, 4786289, 3797018, 4786289, 4786289, 4786289, 3797018, 4899882, 4557199, 4045028, 4045028, 2447141, 2025907]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 127410799, 127410799, 150881653, 150881653, 127410799, 98866983, 98866983, 98866983, 127410799, 98866983, 98866983, 98866983, 115173298, 93037457, 64899484, 100996489, 101656685, 154818715, 185633914],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3063219, 3063219, 2557961, 2557961, 3063219, 4011475, 4011475, 4011475, 3063219, 4011475, 4011475, 4011475, 3406077, 4271749, 6208544, 3921397, 3893470, 2492355, 2048341]⟩]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 109256946797261686 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 109256946797261686 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 109256946797261686 ≤ 111678708008684864 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,0,12174120376,0],
![0,0,0,0],
![0,6678063783,0,0],
![0,78760130046,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,258479481],
![0,0,0,0],
![0,442906777279,75684301141,613737244],
![6637350673965,0,0,1144117864],
![0,0,0,0],
![40299213726966,947322328716,60183893502,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536330,119150907392,21453650747,447426065]
  | some i => match i.val with
    | 1 => ![379917954010,113882559641,9823266326,451680169]
    | 3 => ![375235384581,113882559641,9823266326,457173568]
    | 4 => ![375235384581,113882559641,9823266326,457173568]
    | 5 => ![1838612350030,116470141219,19114180457,509539844]
    | 7 => ![1947406324389,117434659960,20245200987,474154687]
    | 9 => ![1840376549350,116485811634,19716810520,505328607]
    | 10 => ![1991907575122,118081361381,20707834570,463814667]
    | 12 => ![1830169028850,116395561153,19273596527,510059014]
    | 13 => ![2019924139360,118499045230,20999092762,457414562]
    | 15 => ![3320552207500,115426856958,17270246437,573694009]
    | 16 => ![4228570011280,264479056955,48534892982,362725483]
    | 17 => ![2603231936125,117084804004,19834942377,485648814]
    | 18 => ![2541925927990,116935430921,19659785227,490556364]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628226, 145831568, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 179818017, 151845879, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 129133695, 90428535, 67009122, 110852349, 110852365, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 2118631, 2541893, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 3014949, 4403605, 6009069, 3556413, 3556412, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 157929197, 93697380, 69693672, 112024391, 112024407, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2440523, 4238396, 5765241, 3515635, 3515634, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 179934841, 179934841, 151944530, 98733447, 98733447, 98733447, 146945235, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 111013983, 111476852, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2117219, 2117219, 2540249, 4017124, 4017124, 4017124, 2623556, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3550789, 3534685, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 170456466, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 146945235, 95034472, 70791763, 112503804, 112503820, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 2231772, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 2623556, 4173591, 5675923, 3498955, 3498954, 2601476, 2120529]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 179258935, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 151373766, 90889275, 66800780, 110836874, 111017563, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2125388, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 2549760, 4380319, 6027992, 3556951, 3550664, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 161984089, 95876259, 71483083, 112805626, 112805642, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2372953, 4137983, 5620855, 3488454, 3488453, 2600086, 2119839]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 187543638, 187543638, 161782134, 91158944, 91158944, 91158944, 171188072, 91158944, 91158944, 91158944, 171188072, 85099245, 103576754, 108941537, 108941552, 152225643, 182366953],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2025261, 2025261, 2376318, 4366690, 4366690, 4366690, 2222930, 4366690, 4366690, 4366690, 2222930, 4689714, 3812251, 3622894, 3622894, 2535565, 2087825]⟩,
⟨0,264478276612,0,0,0,0,0,[202924353, 170456466, 250671239, 202924353, 202924353, 202924353, 170456466, 202924353, 115173298, 170456466, 285482517, 187953516, 187953516, 187953516, 250671239, 187953516, 187953516, 187953516, 170456466, 175459496, 125982562, 140157070, 141340150, 154928801, 184216277],[1839373, 2231772, 1445925, 1839373, 1839373, 1839373, 2231772, 1839373, 3406077, 2231772, 1267437, 2020307, 2020307, 2020307, 1445925, 2020307, 2020307, 2020307, 2231772, 2171307, 3103234, 2772720, 2746723, 2490520, 2065474]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 203879281, 203879281, 175873870, 99099179, 99099179, 99099179, 170456466, 99099179, 99099179, 99099179, 186099095, 92511661, 85876508, 111599253, 111599268, 150090189, 180906016],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1831504, 1831504, 2166299, 4001653, 4001653, 4001653, 2231772, 4001653, 4001653, 4001653, 2042719, 4298323, 4643456, 3530426, 3530426, 2571149, 2105481]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 146945235, 202763632, 174911469, 98556898, 98556898, 98556898, 129133695, 98556898, 98556898, 98556898, 146945235, 92005428, 84363748, 111417743, 111417758, 149907682, 180781156],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2623556, 1841315, 2177930, 4024592, 4024592, 4024592, 3014949, 4024592, 4024592, 4024592, 2623556, 4323908, 4733485, 3536741, 3536741, 2574191, 2106990]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 146945235, 129133695, 164428978, 104110660, 104110660, 104110660, 164428978, 104110660, 104110660, 104110660, 164428978, 97190009, 72562005, 113276671, 113276686, 148483856, 179807068],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 2623556, 3014949, 2332212, 3790972, 3790972, 3790972, 2332212, 3790972, 3790972, 3790972, 2332212, 4082412, 5534912, 3472065, 3472064, 2597917, 2118763]⟩]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 107360693666405091 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 107360693666405091 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 107360693666405091 ≤ 109698309820000417 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,0,11763025601,0],
![0,0,411094775,0],
![0,85438193828,0,0],
![0,0,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258479481],
![0,8805534598,0,0],
![0,143979634342,0,613737244],
![6637350673965,298927142937,75684301141,1144117864],
![38171647123566,0,0,0],
![0,731553786251,54830986001,0],
![37615316822010,231762479360,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939850,117342590206,20137234417,477179606]
  | some i => match i.val with
    | 1 => ![379917954010,113882559642,9823265889,451680169]
    | 3 => ![375235384581,113882568085,9823265889,457173568]
    | 4 => ![375235384581,113882568085,9823265889,457173568]
    | 5 => ![1838612350030,116470141219,19114180626,509539844]
    | 7 => ![1947406324389,117434659960,20245200701,474154687]
    | 9 => ![1840376549350,116485811635,19716810581,505328607]
    | 10 => ![1991907575122,118081361381,20707834701,463814667]
    | 12 => ![1830169028850,116395480884,19273596696,510059014]
    | 13 => ![2019924139360,118499045230,20999092931,457414562]
    | 15 => ![2799618297935,115426856959,17270246437,573694009]
    | 16 => ![3663282524140,229416335264,41813207869,362725483]
    | 17 => ![2162441985850,117084789098,19834942377,485648814]
    | 18 => ![2107814319040,116935430921,19659785227,490556364]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628244, 139497828, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 170456466, 151845879, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 129133695, 90428535, 67009122, 110852349, 110852384, 141480186, 173401071],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 2231772, 2541893, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 3014949, 4403605, 6009069, 3556413, 3556411, 2743646, 2196184]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 157929197, 93697380, 69693672, 112024391, 112024425, 141804064, 173622647],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2440523, 4238396, 5765241, 3515635, 3515633, 2736529, 2193506]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 170456466, 179934841, 151944530, 98733447, 98733447, 98733447, 146945235, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 111013983, 111476871, 141485438, 173404664],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2231772, 2117219, 2540249, 4017124, 4017124, 4017124, 2623556, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3550789, 3534684, 2743530, 2196141]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 189968681, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 160417525, 95034472, 70791763, 112503804, 112503839, 141936544, 173713281],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 1995952, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 2399058, 4173591, 5675923, 3498955, 3498953, 2733618, 2192411]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 179258935, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 151373766, 90889275, 66800780, 110836874, 111017582, 141455050, 173383875],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2125388, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 2549760, 4380319, 6027992, 3556951, 3550664, 2744198, 2196392]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 161984089, 95876259, 71483083, 112805626, 112805661, 142019949, 173770341],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2372953, 4137983, 5620855, 3488454, 3488452, 2731785, 2191721]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 170456466, 187543638, 161782134, 91158944, 91158944, 91158944, 171188072, 91158944, 91158944, 91158944, 171188072, 85099245, 90722443, 108941537, 108941571, 144341089, 175358313],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2231772, 2025261, 2376318, 4366690, 4366690, 4366690, 2222930, 4366690, 4366690, 4366690, 2222930, 4689714, 4388751, 3622894, 3622893, 2680780, 2172530]⟩,
⟨0,229415554921,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 242569355, 202924353, 202924353, 129133695, 115173298, 250671239, 167143346, 167143346, 167143346, 202924353, 167143346, 167143346, 167143346, 202924353, 156032661, 112033801, 133410108, 134374692, 146912207, 177117303],[1839373, 1839373, 1839373, 1839373, 1839373, 1512687, 1839373, 1839373, 3014949, 3406077, 1445925, 2286981, 2286981, 2286981, 1839373, 2286981, 2286981, 2286981, 1839373, 2472126, 3515307, 2920978, 2899782, 2624282, 2151271]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 201260843, 201260843, 169953100, 99099179, 99099179, 99099179, 169953100, 99099179, 99099179, 99099179, 169953100, 92511661, 74999783, 111599253, 111599287, 142444222, 174060602],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1859478, 1859478, 2240160, 4001653, 4001653, 4001653, 2240160, 4001653, 4001653, 4001653, 2240160, 4298323, 5343214, 3530426, 3530425, 2722462, 2188213]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 170456466, 197643607, 166898555, 98556898, 98556898, 98556898, 115173298, 98556898, 98556898, 98556898, 129133695, 92005428, 73651822, 111417743, 111417777, 142281597, 173949344],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2231772, 1903195, 2291060, 4024592, 4024592, 4024592, 3406077, 4024592, 4024592, 4024592, 3014949, 4323908, 5448101, 3536741, 3536740, 2726035, 2189558]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 112857711, 112857711, 129133695, 129133695, 157348488, 100035068, 100035068, 100035068, 157348488, 100035068, 100035068, 100035068, 115173298, 93385338, 69437407, 111912509, 111912543, 141773147, 173601496],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3486641, 3486641, 3014949, 3014949, 2450199, 3962065, 3962065, 3962065, 2450199, 3962065, 3962065, 3962065, 3406077, 4254167, 5788517, 3519527, 3519526, 2737208, 2193762]⟩]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 103307013083096312 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 103307013083096312 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 103307013083096312 ≤ 105582138530118370 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,0,9491434346,0],
![0,0,2682686030,0],
![0,3341042612,0,0],
![0,82097151216,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258479481],
![0,8805534598,0,0],
![0,442906777279,0,613737244],
![6637350673965,0,75684301141,1144117864],
![40299213726966,0,0,0],
![0,947322328716,40726492391,0],
![38408058643610,0,19457401111,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1793045009850,116598983949,18640464412,526021079]
  | some i => match i.val with
    | 1 => ![379917954010,113882559642,9823266327,451680169]
    | 3 => ![375235384581,113882559642,9823266327,457173568]
    | 4 => ![375235384581,113882559642,9823266327,457173568]
    | 5 => ![1838612350030,116470141219,19114180457,509539844]
    | 7 => ![1947406324389,117434659960,20245200987,474154687]
    | 9 => ![1840376549350,116485811635,19716810520,505328607]
    | 10 => ![1991907575122,118081361381,20707834570,463814667]
    | 12 => ![1830169028850,116395561154,19273596527,510059014]
    | 13 => ![2019924139360,118499045230,20999092762,457414562]
    | 15 => ![2539554739300,115426856959,17270246437,573694009]
    | 16 => ![3381076227585,211369858175,38457568014,350388918]
    | 17 => ![1942388060850,117084789098,19834942377,485648814]
    | 18 => ![1891094763850,116935430921,19659785227,490556364]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 103628210, 103628226, 145831568, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 179818017, 179818017, 151845879, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 146945235, 90428535, 67009122, 110852349, 110852365, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2118631, 2118631, 2541893, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 2623556, 4403605, 6009069, 3556413, 3556412, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 157929197, 93697380, 69693672, 112024391, 112024407, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2440523, 4238396, 5765241, 3515635, 3515634, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 179934841, 179934841, 151944530, 98733447, 98733447, 98733447, 151944530, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 111013983, 111476852, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2117219, 2117219, 2540249, 4017124, 4017124, 4017124, 2540249, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3550789, 3534685, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 189968681, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 160417525, 95034472, 70791763, 112503804, 112503820, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 1995952, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 2399058, 4173591, 5675923, 3498955, 3498954, 2601476, 2120529]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 179258935, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 151373766, 90889275, 66800780, 110836874, 111017563, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2125388, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 2549760, 4380319, 6027992, 3556951, 3550664, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 161984089, 95876259, 71483083, 112805626, 112805642, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2372953, 4137983, 5620855, 3488454, 3488453, 2600086, 2119839]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 170456466, 187543638, 161782134, 91158944, 91158944, 91158944, 170456466, 91158944, 91158944, 91158944, 170456466, 85099245, 84305237, 108941537, 108941552, 149900623, 180776327],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2231772, 2025261, 2376318, 4366690, 4366690, 4366690, 2231772, 4366690, 4366690, 4366690, 2231772, 4689714, 4736968, 3622894, 3622894, 2574308, 2107049]⟩,
⟨0,211369077832,0,0,0,0,0,[223882678, 202924353, 202924353, 223882678, 170456466, 223882678, 193603366, 193603366, 170456466, 129133695, 238094144, 156754368, 156754368, 156754368, 238094144, 156754368, 156754368, 156754368, 170456466, 146334280, 105070218, 130041849, 130897326, 152405822, 182490220],[1666670, 1839373, 1839373, 1666670, 2231772, 1666670, 1952024, 1952024, 2231772, 3014949, 1549564, 2460100, 2460100, 2460100, 1549564, 2460100, 2460100, 2460100, 2231772, 2636981, 3757586, 2994993, 2976194, 2532562, 2086335]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 113157811, 113157811, 186689667, 186689667, 157648588, 99099179, 99099179, 99099179, 157648588, 99099179, 99099179, 99099179, 157648588, 92511661, 69569840, 111599253, 111599268, 148122865, 179560102],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3476200, 3476200, 2035581, 2035581, 2445199, 4001653, 4001653, 4001653, 2445199, 4001653, 4001653, 4001653, 2445199, 4298323, 5776489, 3530426, 3530426, 2603932, 2121748]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 110289698, 110289698, 183293207, 183293207, 154780475, 98556898, 98556898, 98556898, 115173298, 98556898, 98556898, 98556898, 154780475, 92005428, 68304150, 111417743, 111417758, 146945235, 179455635],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3575989, 3575989, 2076630, 2076630, 2492992, 4024592, 4024592, 4024592, 3406077, 4024592, 4024592, 4024592, 2492992, 4323908, 5891447, 3536741, 3536741, 2623556, 2123010]⟩,
⟨45487,116597817903,8254328477,0,0,0,0,[118728973, 118728973, 118728973, 118728973, 118728973, 118728973, 104807166, 104807166, 146945235, 176800716, 149297943, 95401105, 95401105, 95401105, 149297943, 95401105, 95401105, 95401105, 129133695, 89059413, 65884726, 110361452, 110361467, 147678272, 179255941],[3306458, 3306458, 3306458, 3306458, 3306458, 3306458, 3766739, 3766739, 2623556, 2155097, 2584351, 4158082, 4158082, 4158082, 2584351, 4158082, 4158082, 4158082, 3014949, 4472801, 6111194, 3573492, 3573492, 2611341, 2125424]⟩]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 104109945662422563 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 104109945662422563 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 104109945662422563 ≤ 106385071109444621 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,4322202605,12174120376,0],
![0,0,0,0],
![0,0,0,0],
![0,81115991223,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,258479481],
![0,0,0,0],
![0,143979634342,0,613737244],
![6906517954954,306350775946,76434775874,1118007171],
![42016374987136,0,0,0],
![0,924966499090,45682328997,0],
![39148176997450,0,18748650271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939851,117342590206,20137234418,477179606]
  | some i => match i.val with
    | 1 => ![379917954011,113882559642,9823266092,451680169]
    | 3 => ![375235384581,113882568085,9823265889,457173568]
    | 4 => ![375235384581,113882568085,9823265889,457173568]
    | 5 => ![1838612350031,116470141219,19114180348,509539567]
    | 7 => ![1947406324389,117434659960,20245200701,474154687]
    | 9 => ![1840376549351,116485794598,19716810520,505328607]
    | 10 => ![1991907575122,118081361381,20707834570,463814667]
    | 12 => ![1830169028851,116395729796,19273596352,508301716]
    | 13 => ![2019924139361,118499045230,20999092748,457414562]
    | 15 => ![2799618297935,115426918552,17270246438,573694697]
    | 16 => ![3663282524141,229416335264,41813208203,411899006]
    | 17 => ![2162441985851,117084797136,19834942378,485648814]
    | 18 => ![2107814319041,116935430921,19659785228,490557052]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 104405902, 104405902, 151744844, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 179818017, 179818017, 151845879, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 129133695, 90428535, 67009122, 111630041, 111630041, 153727202, 184901591],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2118631, 2118631, 2541893, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 3014949, 4403605, 6009069, 3529355, 3529355, 2510543, 2057192]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 146945235, 93697380, 69693672, 112802083, 112802083, 154051080, 185123167],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2623556, 4238396, 5765241, 3488577, 3488577, 2505146, 2054514]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 179934841, 179934841, 151944530, 98733447, 98733447, 98733447, 151944530, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 112109736, 112109736, 153732454, 184905184],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2117219, 2117219, 2540249, 4017124, 4017124, 4017124, 2540249, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3512665, 3512665, 2510456, 2057148]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 189968681, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 129133695, 95034472, 70791763, 113281496, 113281496, 154183560, 185213801],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 1995952, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 3014949, 4173591, 5675923, 3471897, 3471897, 2502939, 2053418]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 179258935, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 151373766, 90889275, 66800780, 111795239, 111795239, 153702066, 184884395],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2125388, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 2549760, 4380319, 6027992, 3523607, 3523607, 2510962, 2057400]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 161984089, 95876259, 71483083, 113583318, 113583318, 154266965, 185270861],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2372953, 4137983, 5620855, 3461396, 3461396, 2501549, 2052729]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 187543638, 187543638, 161782134, 91158944, 91158944, 91158944, 170456466, 91158944, 91158944, 91158944, 146945235, 85099245, 90722443, 109719229, 109719229, 156588105, 186858833],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2025261, 2025261, 2376318, 4366690, 4366690, 4366690, 2231772, 4366690, 4366690, 4366690, 2623556, 4689714, 4388751, 3595837, 3595837, 2462870, 2033537]⟩,
⟨0,229415554921,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 146945235, 209383180, 202924353, 146945235, 170456466, 250671239, 167143346, 167143346, 167143346, 250671239, 167143346, 167143346, 167143346, 170456466, 156032661, 112033801, 133509060, 135152350, 159159223, 188617823],[1839373, 1839373, 1839373, 2231772, 1839373, 2623556, 1786150, 1839373, 2623556, 2231772, 1445925, 2286981, 2286981, 2286981, 1445925, 2286981, 2286981, 2286981, 2231772, 2472126, 3515307, 2918804, 2882694, 2420026, 2012278]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 201260843, 201260843, 169953100, 99099179, 99099179, 99099179, 146945235, 99099179, 99099179, 99099179, 169953100, 92511661, 74999783, 112376945, 112376945, 154691238, 185561122],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1859478, 1859478, 2240160, 4001653, 4001653, 4001653, 2623556, 4001653, 4001653, 4001653, 2240160, 4298323, 5343214, 3503368, 3503368, 2494479, 2049221]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 170456466, 197643607, 166898555, 98556898, 98556898, 98556898, 166898555, 98556898, 98556898, 98556898, 146945235, 92005428, 73651822, 112195435, 112195435, 154528613, 185449864],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2231772, 1903195, 2291060, 4024592, 4024592, 4024592, 2291060, 4024592, 4024592, 4024592, 2623556, 4323908, 5448101, 3509684, 3509684, 2497189, 2050565]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 112857711, 112857711, 146945235, 146945235, 157348488, 100035068, 100035068, 100035068, 157348488, 100035068, 100035068, 100035068, 129133695, 93385338, 69437407, 112690201, 112690201, 154020163, 185102016],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3486641, 3486641, 2623556, 2623556, 2450199, 3962065, 3962065, 3962065, 2450199, 3962065, 3962065, 3962065, 3014949, 4254167, 5788517, 3492470, 3492470, 2505662, 2054769]⟩]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 107029504511870721 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 107029504511870721 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 107029504511870721 ≤ 109304629958892779 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![338519790355,0,10753829056,0],
![0,0,0,0],
![0,3714009715,0,0],
![0,59043079102,0,845409960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,274480662],
![101667768217,228143487193,70118596550,1873542193],
![6386292467792,236392179369,0,0],
![38778190834782,0,0,0],
![0,733847099580,42643351339,0],
![37615316822010,231762479360,19173630573,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536330,119150907392,21453650748,447426065]
  | some i => match i.val with
    | 1 => ![379917954010,113882558062,9823265901,451680153]
    | 3 => ![375235375867,113882563914,9823265901,457173444]
    | 4 => ![375235375867,113882563914,9823265901,457173444]
    | 5 => ![1838612350030,116470141219,19114180627,511886091]
    | 7 => ![1947406320307,117434659960,20245200701,474154687]
    | 9 => ![1840376549350,116485783341,19716810938,505328607]
    | 10 => ![1991907584810,118081361381,20707834702,463814667]
    | 12 => ![1830169028850,116395480884,19273596697,508301716]
    | 13 => ![2019924139360,118499045230,20999092932,457414562]
    | 15 => ![3320552207500,115426897916,17270246438,589885111]
    | 16 => ![3936052865080,179584870994,52056700217,350388918]
    | 17 => ![2603231937179,117084793169,19834942378,485648814]
    | 18 => ![2541925927990,116935430921,19659785228,490556696]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 105453886, 105453886, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 96388836, 96388870, 139497828, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 3744238, 3744238, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4116301, 4116300, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388870, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388870, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 149546976, 149546976, 126283741, 92470547, 92470547, 92470547, 126283741, 92470547, 92470547, 92470547, 126283741, 86323661, 58237333, 103612975, 103613010, 141480186, 173401071],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2580201, 2580201, 3094796, 4300401, 4300401, 4300401, 3094796, 4300401, 4300401, 4300401, 3094796, 4616845, 6939291, 3810719, 3810718, 2743646, 2196184]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 156750927, 156750927, 132367059, 95972158, 95972158, 95972158, 132367059, 95972158, 95972158, 95972158, 132367059, 89592505, 60921883, 104785017, 104785051, 141804064, 173622647],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2460157, 2460157, 2943898, 4133927, 4133927, 4133927, 2943898, 4133927, 4133927, 4133927, 2943898, 4445858, 6627743, 3767509, 3767508, 2736529, 2193506]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 149663800, 149663800, 126382392, 94336275, 94336275, 94336275, 126382392, 94336275, 94336275, 94336275, 126382392, 88065367, 58280868, 104237463, 104237497, 141485438, 173404664],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2578255, 2578255, 3092032, 4206106, 4206106, 4206106, 3092032, 4206106, 4206106, 4206106, 3092032, 4523040, 6933686, 3786560, 3786559, 2743530, 2196141]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 159697640, 159697640, 134855387, 97404461, 97404461, 97404461, 134855387, 97404461, 97404461, 97404461, 134855387, 90929598, 62019975, 105264430, 105264465, 141936544, 173713281],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 2411054, 2411054, 2889220, 4073340, 4073340, 4073340, 2889220, 4073340, 4073340, 4073340, 2889220, 4378281, 6504353, 3750829, 3750828, 2733618, 2192411]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 148987894, 148987894, 125811629, 92964095, 92964095, 92964095, 125811629, 92964095, 92964095, 92964095, 125811629, 86784401, 58028992, 103778173, 103778208, 141455050, 173383875],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2589518, 2589518, 3108023, 4275457, 4275457, 4275457, 3108023, 4275457, 4275457, 4275457, 3108023, 4589425, 6966111, 3803731, 3803730, 2744198, 2196392]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 161552787, 161552787, 136421951, 98306189, 98306189, 98306189, 136421951, 98306189, 98306189, 98306189, 136421951, 91771384, 62711295, 105566252, 105566287, 142019949, 173770341],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 2380140, 2380140, 2854796, 4035197, 4035197, 4035197, 2854796, 4035197, 4035197, 4035197, 2854796, 4335737, 6433334, 3740328, 3740327, 2731785, 2191721]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 178497196, 146945235, 153978335, 86761772, 86761772, 86761772, 162930564, 86761772, 86761772, 86761772, 146945235, 80994371, 94804966, 101702163, 101702197, 145891903, 176419278],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2134594, 2623556, 2506359, 4590771, 4590771, 4590771, 2357181, 4590771, 4590771, 4590771, 2623556, 4934008, 4183299, 3891547, 3891545, 2646702, 2159707]⟩,
⟨0,179584076809,0,0,0,0,0,[170456466, 170456466, 250671239, 170456466, 202924353, 250671239, 202924353, 224635378, 146945235, 146945235, 243564018, 194459772, 194459772, 194459772, 202924353, 194459772, 194459772, 194459772, 202924353, 181533255, 109992761, 129426371, 137750336, 147724241, 177672844],[2231772, 2231772, 1445925, 2231772, 1839373, 1445925, 1839373, 1660468, 2623556, 2623556, 1504490, 1941674, 1941674, 1941674, 1839373, 1941674, 1941674, 1941674, 1839373, 2097901, 3586320, 3008517, 2825606, 2610575, 2144557]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 194832839, 194832839, 168070071, 94702007, 94702007, 94702007, 169038141, 94702007, 94702007, 94702007, 169038141, 88406787, 77104719, 104359879, 104359913, 143756449, 174958341],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1937165, 1937165, 2271538, 4187654, 4187654, 4187654, 2255407, 4187654, 4187654, 4187654, 2255407, 4505785, 5197514, 3782301, 3782300, 2693627, 2177363]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 193717190, 193717190, 165610154, 94159726, 94159726, 94159726, 146945235, 94159726, 94159726, 94159726, 129133695, 87900553, 75591959, 104178369, 104178403, 143573942, 174833481],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 1950649, 1950649, 2312530, 4215029, 4215029, 4215029, 2623556, 4215029, 4215029, 4215029, 3014949, 4531370, 5302225, 3788616, 3788615, 2697637, 2178872]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 164448059, 164448059, 138866841, 99713488, 99713488, 99713488, 138866841, 99713488, 99713488, 99713488, 138866841, 93085135, 63790217, 106037297, 106037331, 142150116, 173859393],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 2331894, 2331894, 2801071, 3975668, 3975668, 3975668, 2801071, 3975668, 3975668, 3975668, 2801071, 4269339, 6322498, 3723940, 3723938, 2728924, 2190645]⟩]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 104016247550665675 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 104016247550665675 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 104016247550665675 ≤ 106353863704261001 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,425412838],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,683837461,0,0],
![0,0,0,58604380],
![0,32912886088,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,0],
![0,0,0,296384793],
![351501806738,496179230519,64021942507,1115361991],
![5790673600102,0,0,982690574],
![0,0,0,0],
![39488882833686,964898271927,69578990135,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536332,119150907392,21453650471,447426065]
  | some i => match i.val with
    | 1 => ![379918035612,113882554988,9823265974,451680681]
    | 3 => ![375235368612,114033971249,9789374943,457173630]
    | 4 => ![375235368612,114033971249,9789374943,457173630]
    | 5 => ![1838612350032,116485776558,19114180706,513635919]
    | 7 => ![1947406319536,117434663362,20245200627,474154687]
    | 9 => ![1840376549352,116485783341,19716810661,509968621]
    | 10 => ![1991907584812,118081361381,20707834781,463814667]
    | 12 => ![1830169028852,116485976304,19273596776,513384197]
    | 13 => ![2019924139362,118499045230,20999093011,457414562]
    | 15 => ![3320552207502,116485823955,17270246517,600021754]
    | 16 => ![4261072326972,263105606959,48143575116,342444749]
    | 17 => ![2603231939286,117084803874,19834942457,485648814]
    | 18 => ![2541925927992,116935430921,19659785307,490556979]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 87962293, 88380459, 139497828, 172044872],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4528250, 4507115, 2787206, 2212575]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 88345339, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4508890, 2787512, 2212690]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 88345339, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4508890, 2787512, 2212690]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 95554119, 95554154, 141480186, 173401071],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4151610, 4151608, 2743646, 2196184]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 96726161, 96726195, 141804064, 173622647],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4102032, 4102031, 2736529, 2193506]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 95931095, 96178641, 141485438, 173404664],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4135664, 4125193, 2743530, 2196141]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 97205574, 97205609, 141936544, 173713281],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4081753, 4081752, 2733618, 2192411]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 95719317, 95719352, 141455050, 173383875],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4144622, 4144621, 2744198, 2196392]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 97507396, 97507431, 142019949, 173770341],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 4068986, 4068985, 2731785, 2191721]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 146945235, 74761620, 91965477, 93643307, 93643341, 145891903, 176419278],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2623556, 5359699, 4325927, 4241129, 4241127, 2646702, 2159707]⟩,
⟨0,263104826616,0,0,0,0,0,[202924353, 202924353, 250671239, 202924353, 202924353, 250671239, 202924353, 202924353, 129133695, 170456466, 241333667, 170456466, 177143172, 177143172, 170456466, 177143172, 177143172, 177143172, 170456466, 165367759, 115173298, 124823196, 125636428, 148691820, 178334798],[1839373, 1839373, 1445925, 1839373, 1839373, 1445925, 1839373, 1839373, 3014949, 2231772, 1522869, 2231772, 2150958, 2150958, 2231772, 2150958, 2150958, 2150958, 2231772, 2316569, 3406077, 3135716, 3112932, 2594451, 2136556]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 176014498, 176014498, 148634027, 84497166, 84497166, 84497166, 148634027, 84497166, 84497166, 84497166, 146945235, 82309647, 74265230, 96301023, 96301057, 143756449, 174958341],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2164599, 2164599, 2595415, 4725545, 4725545, 4725545, 2595415, 4725545, 4725545, 4725545, 2623556, 4855732, 5399240, 4120016, 4120014, 2693627, 2177363]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 171955027, 171955027, 145206040, 83476488, 83476488, 83476488, 145206040, 83476488, 83476488, 83476488, 145206040, 81567780, 72752470, 96119513, 96119547, 143573942, 174833481],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2213661, 2213661, 2661773, 4786289, 4786289, 4786289, 2661773, 4786289, 4786289, 4786289, 2661773, 4899882, 5519740, 4127694, 4127692, 2697637, 2178872]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 118462727, 118462727, 140285221, 140285221, 118462727, 92702775, 92702775, 92702775, 118462727, 92702775, 92702775, 92702775, 118462727, 88229249, 60950728, 97978440, 97978475, 142150116, 173859393],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3313917, 3313917, 2769904, 2769904, 3313917, 4288664, 4288664, 4288664, 3313917, 4288664, 4288664, 4288664, 3313917, 4514758, 6624415, 4049061, 4049059, 2728924, 2190645]⟩]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 102443267520122570 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 102443267520122570 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 102443267520122570 ≤ 104780883673717896 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,425412838],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,0,0,58604380],
![0,683837461,0,0],
![0,32912886088,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,296384793],
![0,0,0,0],
![351501806738,496085646654,3360956739,1115361991],
![5790673600102,0,61393388105,982690574],
![0,0,0,0],
![41616449437086,948997918897,55799804222,0],
![38408058643611,0,18399691077,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536332,119150907392,21453650334,447426065]
  | some i => match i.val with
    | 1 => ![379918035611,113882606563,9823265974,451680681]
    | 3 => ![375235368612,114033971249,9789374627,457173630]
    | 4 => ![375235368612,114033971249,9789374627,457173630]
    | 5 => ![1838612350032,116485776558,19114180390,510558925]
    | 7 => ![1947406319536,117434663362,20245200920,474154687]
    | 9 => ![1840376549352,116485783341,19716810345,509968621]
    | 10 => ![1991907587940,118081361381,20707834532,463814667]
    | 12 => ![1830169028851,116486056574,19273596460,513384197]
    | 13 => ![2019924139362,118499045230,20999092695,457414562]
    | 15 => ![3320552207502,116485776558,17270246370,563005383]
    | 16 => ![4041591293851,272380190431,50786053952,411899006]
    | 17 => ![2603231939286,117084803874,19834942310,485648814]
    | 18 => ![2541925927992,116935430921,19659785160,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 87962293, 89139406, 145831568, 177992547],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4528250, 4468758, 2648028, 2140693]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 89104286, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4470533, 2648334, 2140808]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 89104286, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4470533, 2648334, 2140808]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 95910038, 96313101, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4136554, 4119505, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 97208544, 97485143, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4081627, 4069927, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 95931095, 96937588, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4135664, 4093089, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 97739687, 97964556, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4059160, 4049648, 2601476, 2120529]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 95809264, 96478299, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4140817, 4112517, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 98074076, 98266378, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 4045015, 4036881, 2600086, 2119839]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 146945235, 74761620, 91965477, 94402273, 94402288, 152225643, 182366953],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2623556, 5359699, 4325927, 4202770, 4202770, 2535565, 2087825]⟩,
⟨0,272379410088,0,0,0,0,0,[170456466, 202924353, 146945235, 170456466, 250671239, 202924353, 229061178, 202924353, 146945235, 146945235, 229061178, 185324222, 185324222, 185324222, 170456466, 185324222, 185324222, 185324222, 229061178, 173004982, 109757486, 122203588, 129133695, 154372167, 183835465],[2231772, 1839373, 2623556, 2231772, 1445925, 1839373, 1623998, 1839373, 2623556, 2623556, 1623998, 2052084, 2052084, 2052084, 2231772, 2052084, 2052084, 2052084, 1623998, 2200971, 3594505, 3209109, 3014949, 2499796, 2070077]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 176014498, 176014498, 148634027, 84497166, 84497166, 84497166, 148634027, 84497166, 84497166, 84497166, 146945235, 82309647, 74265230, 97059989, 97060004, 150090189, 180906016],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2164599, 2164599, 2595415, 4725545, 4725545, 4725545, 2595415, 4725545, 4725545, 4725545, 2623556, 4855732, 5399240, 4087911, 4087911, 2571149, 2105481]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 171955027, 171955027, 145206040, 83476488, 83476488, 83476488, 129133695, 83476488, 83476488, 83476488, 145206040, 81567780, 72752470, 96878479, 96878494, 149907682, 180781156],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2213661, 2213661, 2661773, 4786289, 4786289, 4786289, 3014949, 4786289, 4786289, 4786289, 2661773, 4899882, 5519740, 4095589, 4095589, 2574191, 2106990]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 118462727, 118462727, 140285221, 140285221, 118462727, 92702775, 92702775, 92702775, 118462727, 92702775, 92702775, 92702775, 118462727, 88229249, 60950728, 98595946, 98737422, 148483856, 179807068],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3313917, 3313917, 2769904, 2769904, 3313917, 4288664, 4288664, 4288664, 3313917, 4288664, 4288664, 4288664, 3313917, 4514758, 6624415, 4022940, 4016956, 2597917, 2118763]⟩]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 104393515857202344 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 104393515857202344 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 104393515857202344 ≤ 106731132010797670 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![338519790355,0,10753829055,0],
![0,0,0,0],
![0,62757088816,0,0],
![0,0,0,845409960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,274480662],
![101667768216,464504267524,70375213595,1864613889],
![6386292467792,0,0,0],
![40905757438182,0,0,0],
![0,949647041083,47455871257,0],
![38408058643610,0,19457401111,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939851,117342590206,20137234474,477179606]
  | some i => match i.val with
    | 1 => ![379917954011,113882558062,9823266093,451680280]
    | 3 => ![375235375867,113882558062,9823265944,457173444]
    | 4 => ![375235375867,113882558062,9823265944,457173444]
    | 5 => ![1838612350031,116470141219,19114180599,509959110]
    | 7 => ![1947406320307,117434659960,20245200702,474154687]
    | 9 => ![1840376549351,116485783341,19716810994,505328607]
    | 10 => ![1991907584811,118081361381,20707834674,463814667]
    | 12 => ![1830169028851,116395561155,19273596669,508301716]
    | 13 => ![2019924139361,118499045230,20999092904,457414562]
    | 15 => ![2799618322491,115426866363,17270246494,587958130]
    | 16 => ![3456430825691,158551274213,44303632261,288782275]
    | 17 => ![2162441985851,117084789098,19834942434,485648814]
    | 18 => ![2107814319041,116935430921,19659785284,490556820]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 105453886, 105453886, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 96444724, 96654776, 145831568, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 3744238, 3744238, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4113937, 4105052, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96654776, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4105052, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96654776, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4105052, 2648334, 2140808]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 149546976, 149546976, 126283741, 92470547, 92470547, 92470547, 126283741, 92470547, 92470547, 92470547, 126283741, 86323661, 58237333, 103878900, 103878915, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2580201, 2580201, 3094796, 4300401, 4300401, 4300401, 3094796, 4300401, 4300401, 4300401, 3094796, 4616845, 6939291, 3799470, 3799470, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 156750927, 156750927, 132367059, 95972158, 95972158, 95972158, 132367059, 95972158, 95972158, 95972158, 132367059, 89592505, 60921883, 105050941, 105050957, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2460157, 2460157, 2943898, 4133927, 4133927, 4133927, 2943898, 4133927, 4133927, 4133927, 2943898, 4445858, 6627743, 3758257, 3758257, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 149663800, 149663800, 126382392, 94336275, 94336275, 94336275, 126382392, 94336275, 94336275, 94336275, 126382392, 88065367, 58280868, 104413526, 104503403, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2578255, 2578255, 3092032, 4206106, 4206106, 4206106, 3092032, 4206106, 4206106, 4206106, 3092032, 4523040, 6933686, 3780434, 3777307, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 159697640, 159697640, 134855387, 97404461, 97404461, 97404461, 134855387, 97404461, 97404461, 97404461, 134855387, 90929598, 62019975, 105530355, 105530370, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 2411054, 2411054, 2889220, 4073340, 4073340, 4073340, 2889220, 4073340, 4073340, 4073340, 2889220, 4378281, 6504353, 3741577, 3741577, 2601476, 2120529]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 148987894, 148987894, 125811629, 92964095, 92964095, 92964095, 125811629, 92964095, 92964095, 92964095, 125811629, 86784401, 58028992, 104044098, 104044113, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2589518, 2589518, 3108023, 4275457, 4275457, 4275457, 3108023, 4275457, 4275457, 4275457, 3108023, 4589425, 6966111, 3793288, 3793287, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 161552787, 161552787, 136421951, 98306189, 98306189, 98306189, 136421951, 98306189, 98306189, 98306189, 136421951, 91771384, 62711295, 105832177, 105832192, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 2380140, 2380140, 2854796, 4035197, 4035197, 4035197, 2854796, 4035197, 4035197, 4035197, 2854796, 4335737, 6433334, 3731076, 3731076, 2600086, 2119839]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 178497196, 178497196, 153978335, 86761772, 86761772, 86761772, 162930564, 86761772, 86761772, 86761772, 162930564, 80994371, 81950655, 101968087, 101968103, 150674829, 181305988],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2134594, 2134594, 2506359, 4590771, 4590771, 4590771, 2357181, 4590771, 4590771, 4590771, 2357181, 4934008, 4877096, 3880298, 3880297, 2561407, 2100647]⟩,
⟨0,158550483494,0,0,0,0,0,[202924353, 228872380, 202924353, 202924353, 202924353, 202924353, 197816880, 146945235, 146945235, 146945235, 216745520, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159125545, 98157840, 123701865, 129981974, 152630152, 182643692],[1839373, 1625554, 1839373, 1839373, 1839373, 1839373, 1901101, 2623556, 2623556, 2623556, 1725483, 2231772, 2231772, 2231772, 1839373, 2231772, 2231772, 2231772, 2231772, 2420587, 4041472, 3167132, 2996308, 2528824, 2084480]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 170989801, 170989801, 144390963, 94702007, 94702007, 94702007, 144390963, 94702007, 94702007, 94702007, 144390963, 88406787, 66227995, 104625803, 104625819, 148777962, 180008277],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2225326, 2225326, 2679684, 4187654, 4187654, 4187654, 2679684, 4187654, 4187654, 4187654, 2679684, 4505785, 6080016, 3773049, 3773048, 2593016, 2116331]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 167372566, 167372566, 141336417, 94159726, 94159726, 94159726, 141336417, 94159726, 94159726, 94159726, 141336417, 87900553, 64880033, 104444293, 104444309, 148615337, 179897019],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2283161, 2283161, 2746805, 4215029, 4215029, 4215029, 2746805, 4215029, 4215029, 4215029, 2746805, 4531370, 6210542, 3779364, 3779363, 2595726, 2117676]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 112857711, 112857711, 156063243, 156063243, 131786350, 95637896, 95637896, 95637896, 131786350, 95637896, 95637896, 95637896, 131786350, 89280464, 60665618, 104939059, 104939075, 148106887, 179549171],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3486641, 3486641, 2471616, 2471616, 2956659, 4148066, 4148066, 4148066, 2956659, 4148066, 4148066, 4148066, 2956659, 4461629, 6657307, 3762150, 3762149, 2604199, 2121880]⟩]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 103782427687777254 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 103782427687777254 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 103782427687777254 ≤ 106057553134799312 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,425412838],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,683837461,0,58604380],
![0,0,0,0],
![0,32912886088,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,296384793],
![0,0,0,0],
![351501806738,496179230519,0,1115361991],
![5790673600103,0,64021942507,982690574],
![39488882833686,0,0,0],
![0,733322564845,69578990135,0],
![37615316822010,231575707082,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939851,117342590206,20137234497,477629869]
  | some i => match i.val with
    | 1 => ![379918035611,113882670223,9823265974,451680681]
    | 3 => ![375235368612,114033971249,9789374943,457173630]
    | 4 => ![375235368612,114033971249,9789374943,457173630]
    | 5 => ![1838612350031,116485776558,19114180706,513635919]
    | 7 => ![1947406319536,117434663362,20245200627,474154687]
    | 9 => ![1840376549351,116485783341,19716810661,509968621]
    | 10 => ![1991907584812,118081361381,20707834781,463814667]
    | 12 => ![1830169028851,116485976304,19273596776,513384197]
    | 13 => ![2019924139361,118499045230,20999093011,457414562]
    | 15 => ![2799618322492,116485823955,17270246517,600021754]
    | 16 => ![3574160275851,233182362075,42886209980,403851845]
    | 17 => ![2162441985851,117084803874,19834942457,485648814]
    | 18 => ![2107814319041,116935430921,19659785307,490556979]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 87962293, 88380459, 139497828, 172044872],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4528250, 4507115, 2787206, 2212575]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 88345339, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4508890, 2787512, 2212690]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 88345339, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4508890, 2787512, 2212690]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 95554119, 95554154, 141480186, 173401071],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4151610, 4151608, 2743646, 2196184]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 96726161, 96726195, 141804064, 173622647],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4102032, 4102031, 2736529, 2193506]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 95931095, 96178641, 141485438, 173404664],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4135664, 4125193, 2743530, 2196141]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 97205574, 97205609, 141936544, 173713281],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4081753, 4081752, 2733618, 2192411]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 95719317, 95719352, 141455050, 173383875],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4144622, 4144621, 2744198, 2196392]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 115173298, 86915498, 59871806, 97507396, 97507431, 142019949, 173770341],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3406077, 4581623, 6748884, 4068986, 4068985, 2731785, 2191721]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 153162296, 74761620, 79111166, 93643307, 93643341, 144341089, 175358313],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2519957, 5359699, 5058631, 4241129, 4241127, 2680780, 2172530]⟩,
⟨0,233181581732,0,0,0,0,0,[202924353, 202924353, 236667998, 202924353, 202924353, 202924353, 202924353, 202924353, 115173298, 129133695, 202924353, 160866501, 160866501, 160866501, 202924353, 160866501, 160866501, 160866501, 202924353, 150173063, 98223385, 116624588, 120188381, 146646891, 176935792],[1839373, 1839373, 1561316, 1839373, 1839373, 1839373, 1839373, 1839373, 3406077, 3014949, 1839373, 2391576, 2391576, 2391576, 1839373, 2391576, 2391576, 2391576, 1839373, 2569768, 4038700, 3365416, 3265569, 2630112, 2153464]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 146826964, 146826964, 123986849, 84497166, 84497166, 84497166, 123986849, 84497166, 84497166, 84497166, 123986849, 82309647, 63388506, 96301023, 96301057, 142444222, 174060602],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2626155, 2626155, 3159148, 4725545, 4725545, 4725545, 3159148, 4725545, 4725545, 4725545, 3159148, 4855732, 6363765, 4120016, 4120014, 2722462, 2188213]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 143209728, 143209728, 120932303, 83476488, 83476488, 83476488, 120932303, 83476488, 83476488, 83476488, 120932303, 81567780, 62040544, 96119513, 96119547, 142281597, 173949344],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2705640, 2705640, 3244727, 4786289, 4786289, 4786289, 3244727, 4786289, 4786289, 4786289, 3244727, 4899882, 6502240, 4127694, 4127692, 2726035, 2189558]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 111382236, 111382236, 131900405, 131900405, 111382236, 86258691, 86258691, 86258691, 111382236, 86258691, 86258691, 86258691, 111382236, 83589989, 57826129, 96614279, 96614313, 141773147, 173601496],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3537977, 3537977, 2954153, 2954153, 3537977, 4620711, 4620711, 4620711, 3537977, 4620711, 4620711, 4620711, 3537977, 4779534, 6992226, 4106765, 4106764, 2737208, 2193762]⟩]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 100285859511012373 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 100285859511012373 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 100285859511012373 ≤ 102560984958034431 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,425412838],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024613,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,0,0,58604380],
![0,33596723548,0,0],
![0,0,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,296384793],
![0,4206897409,0,0],
![351501806738,285399492180,0,1115361991],
![5790673600102,210686154475,64754344843,982690574],
![0,0,0,0],
![41616449437086,708364175371,54728642294,0],
![38408058643611,240633743527,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020940891,117342590206,20137234196,477629869]
  | some i => match i.val with
    | 1 => ![379918035610,113882754822,9823265974,451680681]
    | 3 => ![375235368612,114033988615,9789374628,457173630]
    | 4 => ![375235368612,114033988615,9789374628,457173630]
    | 5 => ![1838612350031,116485776559,19114180391,510558925]
    | 7 => ![1947406319535,117434663363,20245200921,474154687]
    | 9 => ![1840376549351,116485783341,19716810346,509968621]
    | 10 => ![1991907587939,118081361381,20707834532,463814667]
    | 12 => ![1830169028850,116486056573,19273596461,513384197]
    | 13 => ![2019924139361,118499045230,20999092696,457414562]
    | 15 => ![2799618322491,116485776559,17270246371,563005383]
    | 16 => ![3316880694850,173749808597,45983768736,350388918]
    | 17 => ![2162441985850,117084803875,19834942311,485648814]
    | 18 => ![2107814319041,116935774368,19659785161,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 87962293, 89139406, 145831568, 177992547],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4528250, 4468758, 2648028, 2140693]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 89104286, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4470533, 2648334, 2140808]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 87906405, 89104286, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4531074, 4470533, 2648334, 2140808]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 95910038, 96313101, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4136554, 4119505, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 97208544, 97485143, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4081627, 4069927, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 95931095, 96937588, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4135664, 4093089, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 97739687, 97964556, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4059160, 4049648, 2601476, 2120529]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 95809264, 96478299, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4140817, 4112517, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 98074076, 98266378, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 4045015, 4036881, 2600086, 2119839]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 153162296, 74761620, 79111166, 94402273, 94402288, 150674829, 181305988],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2519957, 5359699, 5058631, 4202770, 4202770, 2561407, 2100647]⟩,
⟨0,173749020417,0,0,0,0,0,[170456466, 219631872, 202924353, 219631872, 202924353, 202924353, 188538333, 188538333, 170456466, 146945235, 188538333, 170456466, 170456466, 170456466, 188538333, 170456466, 170456466, 170456466, 170456466, 146945235, 91874879, 113553840, 124157234, 152214712, 182359476],[2231772, 1701698, 1839373, 1701698, 1839373, 1839373, 2013239, 2013239, 2231772, 2623556, 2013239, 2231772, 2231772, 2231772, 2013239, 2231772, 2231772, 2231772, 2231772, 2623556, 4330506, 3462422, 3154374, 2535747, 2087915]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 146826964, 146826964, 123986849, 84497166, 84497166, 84497166, 123986849, 84497166, 84497166, 84497166, 123986849, 82309647, 63388506, 97059989, 97060004, 148777962, 180008277],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2626155, 2626155, 3159148, 4725545, 4725545, 4725545, 3159148, 4725545, 4725545, 4725545, 3159148, 4855732, 6363765, 4087911, 4087911, 2593016, 2116331]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 143209728, 143209728, 120932303, 83476488, 83476488, 83476488, 115173298, 83476488, 83476488, 83476488, 115173298, 81567780, 62040544, 96878479, 96878494, 148615337, 179164341],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2705640, 2705640, 3244727, 4786289, 4786289, 4786289, 3406077, 4786289, 4786289, 4786289, 3406077, 4899882, 6502240, 4095589, 4095589, 2595726, 2126531]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 111382236, 111382236, 131900405, 131900405, 111382236, 86258691, 86258691, 86258691, 111382236, 86258691, 86258691, 86258691, 111382236, 83589989, 57826129, 97084590, 97373260, 148106887, 179549171],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3537977, 3537977, 2954153, 2954153, 3537977, 4620711, 4620711, 4620711, 3537977, 4620711, 4620711, 4620711, 3537977, 4779534, 6992226, 4086871, 4074660, 2604199, 2121880]⟩]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 102236120378783868 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 102236120378783868 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 102236120378783868 ≤ 104511245825805926 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,374494545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,159274260],
![0,0,0,0],
![338519790355,0,10753829056,0],
![0,0,0,0],
![0,3714009715,0,0],
![0,59043079102,0,845409960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,274480662],
![101667768216,228143487193,2597969610,1832920777],
![6641314011986,243677143462,69054774025,0],
![42637064435148,0,0,0],
![0,687306115942,52927574695,0],
![39148176997450,240092365393,17705728133,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536331,119150907392,21453650400,447426065]
  | some i => match i.val with
    | 1 => ![379917954011,113882558062,9823266176,451680862]
    | 3 => ![375235375867,113882559623,9823266176,457173444]
    | 4 => ![375235375867,113882559623,9823266176,457173444]
    | 5 => ![1838612350031,116470141219,19114180396,516758772]
    | 7 => ![1947406320307,117434659960,20245200837,474154987]
    | 9 => ![1840376549351,116485783341,19716810672,516067832]
    | 10 => ![1991907592215,118081361381,20707834598,463814667]
    | 12 => ![1830169028851,116395729796,19273596436,520064862]
    | 13 => ![2019924139361,118499045230,20999092714,457414562]
    | 15 => ![3320552207501,115426917899,17270246324,578367267]
    | 16 => ![4145999302361,267968234553,49529016532,350388918]
    | 17 => ![2603231937179,117084793169,19834942000,485648814]
    | 18 => ![2541925927991,116935430921,19659785517,490557092]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 105453886, 105453886, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 97221142, 97978624, 151744844, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 3744238, 3744238, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4081095, 4049053, 2543577, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97978624, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4049053, 2543809, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97978624, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4049053, 2543809, 2073698]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 149546976, 149546976, 126283741, 92470547, 92470547, 92470547, 126283741, 92470547, 92470547, 92470547, 126283741, 86323661, 58237333, 104987755, 105202763, 153727202, 184901591],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2580201, 2580201, 3094796, 4300401, 4300401, 4300401, 3094796, 4300401, 4300401, 4300401, 3094796, 4616845, 6939291, 3760456, 3752975, 2510543, 2057192]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 156750927, 156750927, 132367059, 95972158, 95972158, 95972158, 132367059, 95972158, 95972158, 95972158, 132367059, 89592505, 60921883, 106256668, 106374805, 154051080, 185123167],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2460157, 2460157, 2943898, 4133927, 4133927, 4133927, 2943898, 4133927, 4133927, 4133927, 2943898, 4445858, 6627743, 3716307, 3712197, 2505146, 2054514]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 149663800, 149663800, 126382392, 94336275, 94336275, 94336275, 126382392, 94336275, 94336275, 94336275, 126382392, 88065367, 58280868, 105008332, 105827250, 153732454, 184905184],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2578255, 2578255, 3092032, 4206106, 4206106, 4206106, 3092032, 4206106, 4206106, 4206106, 3092032, 4523040, 6933686, 3759740, 3731248, 2510456, 2057148]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 159697640, 159697640, 134855387, 97404461, 97404461, 97404461, 134855387, 97404461, 97404461, 97404461, 134855387, 90929598, 62019975, 106775706, 106854218, 154183560, 185213801],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 2411054, 2411054, 2889220, 4073340, 4073340, 4073340, 2889220, 4073340, 4073340, 4073340, 2889220, 4378281, 6504353, 3698249, 3695517, 2502939, 2053418]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 148987894, 148987894, 125811629, 92964095, 92964095, 92964095, 125811629, 92964095, 92964095, 92964095, 125811629, 86784401, 58028992, 104889278, 105367961, 153702066, 184884395],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2589518, 2589518, 3108023, 4275457, 4275457, 4275457, 3108023, 4275457, 4275457, 4275457, 3108023, 4589425, 6966111, 3763882, 3747227, 2510962, 2057400]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 161552787, 161552787, 136421951, 98306189, 98306189, 98306189, 136421951, 98306189, 98306189, 98306189, 136421951, 91771384, 62711295, 107102474, 107156040, 154266965, 185270861],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 2380140, 2380140, 2854796, 4035197, 4035197, 4035197, 2854796, 4035197, 4035197, 4035197, 2854796, 4335737, 6433334, 3686880, 3685016, 2501549, 2052729]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 178497196, 178497196, 153978335, 86761772, 86761772, 86761772, 162930564, 86761772, 86761772, 86761772, 162930564, 80994371, 94804966, 103291950, 103291950, 158138919, 187919798],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2134594, 2134594, 2506359, 4590771, 4590771, 4590771, 2357181, 4590771, 4590771, 4590771, 2357181, 4934008, 4183299, 3824299, 3824299, 2437028, 2020714]⟩,
⟨0,267967454210,0,0,0,0,0,[170456466, 202924353, 202924353, 250671239, 202924353, 202924353, 202924353, 202924353, 129133695, 129133695, 255303363, 186634125, 186634125, 186634125, 146945235, 186634125, 186634125, 170456466, 146945235, 174227810, 115173298, 131899823, 136720728, 160596265, 189600953],[2231772, 1839373, 1839373, 1445925, 1839373, 1839373, 1839373, 1839373, 3014949, 3014949, 1422175, 2036253, 2036253, 2036253, 2623556, 2036253, 2036253, 2231772, 2623556, 2186192, 3406077, 2954165, 2848230, 2396079, 2000396]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 194832839, 194832839, 168070071, 94702007, 94702007, 94702007, 169038141, 94702007, 94702007, 94702007, 169038141, 88406787, 77104719, 105949666, 105949666, 156003465, 186458861],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1937165, 1937165, 2271538, 4187654, 4187654, 4187654, 2255407, 4187654, 4187654, 4187654, 2255407, 4505785, 5197514, 3726988, 3726988, 2472612, 2038371]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 170456466, 193717190, 165610154, 94159726, 94159726, 94159726, 165610154, 94159726, 94159726, 94159726, 146945235, 87900553, 75591959, 105768157, 105768157, 155820958, 186334001],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2231772, 1950649, 2312530, 4215029, 4215029, 4215029, 2312530, 4215029, 4215029, 4215029, 2623556, 4531370, 5302225, 3733304, 3733304, 2475654, 2039880]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 164448059, 164448059, 138866841, 99713488, 99713488, 99713488, 138866841, 99713488, 99713488, 99713488, 115173298, 93085135, 63790217, 107612451, 107627084, 154397132, 185359913],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 2331894, 2331894, 2801071, 3975668, 3975668, 3975668, 2801071, 3975668, 3975668, 3975668, 3406077, 4269339, 6322498, 3669136, 3668627, 2499380, 2051653]⟩]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 107778501744631467 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 107778501744631467 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 107778501744631467 ≤ 110116117898226793 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,438689412],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,130902958],
![0,0,0,0],
![0,0,9073686980,0],
![0,0,0,45327807],
![0,33596723548,0,0],
![0,0,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,296384793],
![0,0,0,0],
![351501806738,504229451746,3360956739,1115361991],
![6029120474122,0,62546854148,944823480],
![43345917861666,926061535645,0,0],
![0,0,60299752079,0],
![39141097520010,0,17697109677,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536332,119150907392,21453650334,447426065]
  | some i => match i.val with
    | 1 => ![379918035612,113882565182,9823266363,451680246]
    | 3 => ![375235368612,114033971249,9789374598,457173629]
    | 4 => ![375235368612,114033971249,9789374598,457173629]
    | 5 => ![1838612350032,116485776559,19114180361,525951846]
    | 7 => ![1947406319536,117434663363,20245200891,474155471]
    | 9 => ![1840376549352,116485783341,19716810316,525111331]
    | 10 => ![1991907592216,118081361381,20707834532,463814667]
    | 12 => ![1830169028852,116485983360,19273596431,529971071]
    | 13 => ![2019924139362,118499045230,20999092666,457414562]
    | 15 => ![3320552207502,116485776559,17270246324,563005916]
    | 16 => ![4114831308852,269285292890,49904267451,411899006]
    | 17 => ![2603231939286,117084803875,19834942000,485648814]
    | 18 => ![2541925927992,116935430921,19659785571,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 88738711, 90334691, 151690028, 183493472],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4489009, 4408348, 2544490, 2074210]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 90299570, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4410123, 2544723, 2074325]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 90299570, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4410123, 2544723, 2074325]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 96505324, 97508385, 153672386, 184849671],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4111374, 4068944, 2511457, 2057819]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 97774237, 98680427, 153996264, 185071247],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4057699, 4019367, 2506060, 2055141]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 96525901, 98132872, 153677638, 184853264],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4110503, 4042528, 2511369, 2057776]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 98293275, 99159840, 154128744, 185161881],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4035743, 3999087, 2503852, 2054046]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 96406847, 97673583, 153647250, 184832475],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4115539, 4061956, 2511876, 2058027]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 115173298, 86915498, 59871806, 98620043, 99461662, 154212149, 185218941],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3406077, 4581623, 6748884, 4021921, 3986320, 2502462, 2053356]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 153162296, 74761620, 91965477, 95597572, 95597572, 158084103, 187867878],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2519957, 5359699, 4325927, 4149772, 4149772, 2437941, 2021342]⟩,
⟨0,269284512547,0,0,0,0,0,[202924353, 250671239, 146945235, 202924353, 202924353, 202924353, 170456466, 233156467, 146945235, 129133695, 233156467, 182594233, 182594233, 182594233, 202924353, 182594233, 182594233, 170456466, 233156467, 170456466, 111564725, 123053867, 129415211, 160448662, 189485555],[1839373, 1445925, 2623556, 1839373, 1839373, 1839373, 2231772, 1590252, 2623556, 3014949, 1590252, 2085078, 2085078, 2085078, 1839373, 2085078, 2085078, 2231772, 1590252, 2231772, 3531627, 3185287, 3008763, 2398539, 2001791]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 176014498, 176014498, 148634027, 84497166, 84497166, 84497166, 146945235, 84497166, 84497166, 84497166, 148634027, 82309647, 74265230, 98255288, 98255288, 155948649, 186406941],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2164599, 2164599, 2595415, 4725545, 4725545, 4725545, 2623556, 4725545, 4725545, 4725545, 2595415, 4855732, 5399240, 4037350, 4037350, 2473526, 2038998]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 171955027, 171955027, 145206040, 83476488, 83476488, 83476488, 103936881, 83476488, 83476488, 83476488, 103936881, 81567780, 72752470, 98073779, 98073779, 155766142, 186282081],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2213661, 2213661, 2661773, 4786289, 4786289, 4786289, 3797018, 4786289, 4786289, 4786289, 3797018, 4899882, 5519740, 4045028, 4045028, 2476567, 2040507]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 118462727, 118462727, 140285221, 140285221, 118462727, 92702775, 92702775, 92702775, 118462727, 92702775, 92702775, 92702775, 115173298, 88229249, 60950728, 99130020, 99932706, 154342316, 185307993],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3313917, 3313917, 2769904, 2769904, 3313917, 4288664, 4288664, 4288664, 3313917, 4288664, 4288664, 4288664, 3406077, 4514758, 6624415, 4000349, 3966395, 2500293, 2052280]⟩]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 106220817555455662 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 106220817555455662 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 106220817555455662 ≤ 108558433709050988 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,374494545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,159274260],
![0,0,0,0],
![338519790355,0,10753829056,0],
![0,0,0,0],
![0,820521312,0,0],
![0,61936567505,0,845409960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,274480662],
![101667768216,228143487193,71652743635,1832920777],
![6641314011986,243677143462,0,0],
![638639966534,0,0,0],
![41998424468615,927398481335,70633302827,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939850,117342590206,20137234234,478221497]
  | some i => match i.val with
    | 1 => ![379917954010,113882558062,9823266176,451680862]
    | 3 => ![375235375867,113882559623,9823266176,457173444]
    | 4 => ![375235375867,113882559623,9823266176,457173444]
    | 5 => ![1838612350030,116470141219,19114180396,516758772]
    | 7 => ![1947406320307,117434659960,20245200837,474154987]
    | 9 => ![1840376549350,116485783341,19716810672,516067832]
    | 10 => ![1991907592215,118081361381,20707834598,463814667]
    | 12 => ![1830169028850,116395729796,19273596436,520064862]
    | 13 => ![2019924139360,118499045230,20999092714,457414562]
    | 15 => ![2799618322491,115426917899,17270246056,578367267]
    | 16 => ![3456430825690,158551274212,44303632260,314073447]
    | 17 => ![2162441985850,117084789098,19834942000,485648814]
    | 18 => ![2107814319040,116935430921,19659785517,490557092]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 105453886, 105453886, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 97221142, 97978624, 151744844, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 3744238, 3744238, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4081095, 4049053, 2543577, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97978624, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4049053, 2543809, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97978624, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4049053, 2543809, 2073698]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 149546976, 149546976, 126283741, 92470547, 92470547, 92470547, 126283741, 92470547, 92470547, 92470547, 126283741, 86323661, 58237333, 104987755, 105202763, 153727202, 184901591],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2580201, 2580201, 3094796, 4300401, 4300401, 4300401, 3094796, 4300401, 4300401, 4300401, 3094796, 4616845, 6939291, 3760456, 3752975, 2510543, 2057192]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 156750927, 156750927, 132367059, 95972158, 95972158, 95972158, 115173298, 95972158, 95972158, 95972158, 132367059, 89592505, 60921883, 106256668, 106374805, 154051080, 185123167],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2460157, 2460157, 2943898, 4133927, 4133927, 4133927, 3406077, 4133927, 4133927, 4133927, 2943898, 4445858, 6627743, 3716307, 3712197, 2505146, 2054514]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 149663800, 149663800, 126382392, 94336275, 94336275, 94336275, 126382392, 94336275, 94336275, 94336275, 126382392, 88065367, 58280868, 105008332, 105827250, 153732454, 184905184],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2578255, 2578255, 3092032, 4206106, 4206106, 4206106, 3092032, 4206106, 4206106, 4206106, 3092032, 4523040, 6933686, 3759740, 3731248, 2510456, 2057148]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 159697640, 159697640, 134855387, 97404461, 97404461, 97404461, 134855387, 97404461, 97404461, 97404461, 134855387, 90929598, 62019975, 106775706, 106854218, 154183560, 185213801],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 2411054, 2411054, 2889220, 4073340, 4073340, 4073340, 2889220, 4073340, 4073340, 4073340, 2889220, 4378281, 6504353, 3698249, 3695517, 2502939, 2053418]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 148987894, 148987894, 125811629, 92964095, 92964095, 92964095, 125811629, 92964095, 92964095, 92964095, 115173298, 86784401, 58028992, 104889278, 105367961, 153702066, 184884395],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2589518, 2589518, 3108023, 4275457, 4275457, 4275457, 3108023, 4275457, 4275457, 4275457, 3406077, 4589425, 6966111, 3763882, 3747227, 2510962, 2057400]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 161552787, 161552787, 136421951, 98306189, 98306189, 98306189, 136421951, 98306189, 98306189, 98306189, 136421951, 91771384, 62711295, 107102474, 107156040, 154266965, 185270861],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 2380140, 2380140, 2854796, 4035197, 4035197, 4035197, 2854796, 4035197, 4035197, 4035197, 2854796, 4335737, 6433334, 3686880, 3685016, 2501549, 2052729]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 178497196, 178497196, 153978335, 86761772, 86761772, 86761772, 162930564, 86761772, 86761772, 86761772, 162930564, 80994371, 81950655, 103291950, 103291950, 156588105, 186858833],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2134594, 2134594, 2506359, 4590771, 4590771, 4590771, 2357181, 4590771, 4590771, 4590771, 2357181, 4934008, 4877096, 3824299, 3824299, 2462870, 2033537]⟩,
⟨0,158550483494,0,0,0,0,0,[228872380, 202924353, 202924353, 202924353, 202924353, 202924353, 197816880, 197816880, 146945235, 129133695, 216745520, 146945235, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159125545, 98157840, 123857083, 131305822, 158543428, 188196537],[1625554, 1839373, 1839373, 1839373, 1839373, 1839373, 1901101, 1901101, 2623556, 3014949, 1725483, 2623556, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 1839373, 2420587, 4041472, 3162783, 2967218, 2430287, 2017370]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 170989801, 170989801, 144390963, 94702007, 94702007, 94702007, 144390963, 94702007, 94702007, 94702007, 144390963, 88406787, 66227995, 105949666, 105949666, 154691238, 185561122],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2225326, 2225326, 2679684, 4187654, 4187654, 4187654, 2679684, 4187654, 4187654, 4187654, 2679684, 4505785, 6080016, 3726988, 3726988, 2494479, 2049221]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 167372566, 167372566, 141336417, 94159726, 94159726, 94159726, 141336417, 94159726, 94159726, 94159726, 115173298, 87900553, 64880033, 105768157, 105768157, 154528613, 185449864],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2283161, 2283161, 2746805, 4215029, 4215029, 4215029, 2746805, 4215029, 4215029, 4215029, 3406077, 4531370, 6210542, 3733304, 3733304, 2497189, 2050565]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 112857711, 112857711, 156063243, 156063243, 131786350, 95637896, 95637896, 95637896, 131786350, 95637896, 95637896, 95637896, 131786350, 89280464, 60665618, 106135538, 106262922, 154020163, 185102016],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3486641, 3486641, 2471616, 2471616, 2956659, 4148066, 4148066, 4148066, 2956659, 4148066, 4148066, 4148066, 2956659, 4461629, 6657307, 3720521, 3716090, 2505662, 2054769]⟩]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 105621111389251578 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 105621111389251578 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 105621111389251578 ≤ 107896236836273636 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,437220075],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,130902958],
![0,0,0,0],
![0,33596723548,9073686980,46797143],
![0,0,0,0],
![0,0,0,0],
![0,0,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,296384793],
![0,4206897409,0,0],
![351501806738,1430290987390,65873074906,2060185471],
![6029120474122,0,0,0],
![991946208893,0,0,0],
![42353971652774,0,78031597736,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939851,117342590206,20137234602,477629869]
  | some i => match i.val with
    | 1 => ![379918035611,113882554988,9823266204,451680247]
    | 3 => ![375235368612,114033971249,9789374582,457173444]
    | 4 => ![375235368612,114033971249,9789374582,457173444]
    | 5 => ![1838612350031,116485776559,19114180277,524482510]
    | 7 => ![1947406319536,117434663363,20245200732,474154687]
    | 9 => ![1840376549351,116485783341,19716810157,523641995]
    | 10 => ![1991907592216,118081361381,20707834532,463814667]
    | 12 => ![1830169028851,116485983361,19273596272,528501735]
    | 13 => ![2019924139361,118499045230,20999092604,457414562]
    | 15 => ![2799618322492,116485776559,17270246138,563005383]
    | 16 => ![3316880694851,244054185738,45983768750,350388918]
    | 17 => ![2162441985851,117084803875,19834942000,485648814]
    | 18 => ![2107814319041,116935430921,19659785412,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 88738711, 90298695, 151690028, 183493472],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4489009, 4410167, 2544490, 2074210]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 90263574, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4411942, 2544723, 2074325]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 90263574, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4411942, 2544723, 2074325]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 96505324, 97472389, 153672386, 184849671],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4111374, 4070467, 2511457, 2057819]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 97774237, 98644431, 153996264, 185071247],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4057699, 4020889, 2506060, 2055141]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 96525901, 98096876, 153677638, 184853264],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4110503, 4044051, 2511369, 2057776]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 98293275, 99123844, 154128744, 185161881],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4035743, 4000610, 2503852, 2054046]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 96406847, 97637587, 153647250, 184832475],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4115539, 4063479, 2511876, 2058027]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 98620043, 99425666, 154212149, 185218941],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 4021921, 3987843, 2502462, 2053356]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 103936881, 74761620, 79111166, 95561576, 95561576, 156533289, 186806913],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 3797018, 5359699, 5058631, 4151294, 4151294, 2463784, 2034164]⟩,
⟨0,244053405395,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 219631872, 202924353, 170456466, 170456466, 146945235, 146945235, 188538333, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 188538333, 159125545, 91874879, 113747017, 125316522, 158073172, 187860401],[1839373, 1839373, 1839373, 2231772, 1701698, 1839373, 2231772, 2231772, 2623556, 2623556, 2013239, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 2013239, 2420587, 4330506, 3455700, 3121894, 2438123, 2021432]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 146826964, 146826964, 123986849, 84497166, 84497166, 84497166, 123986849, 84497166, 84497166, 84497166, 123986849, 82309647, 63388506, 98219292, 98219292, 154636422, 185509202],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2626155, 2626155, 3159148, 4725545, 4725545, 4725545, 3159148, 4725545, 4725545, 4725545, 3159148, 4855732, 6363765, 4038873, 4038873, 2495392, 2049848]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 143209728, 143209728, 120932303, 83476488, 83476488, 83476488, 120932303, 83476488, 83476488, 83476488, 120932303, 81567780, 62040544, 98037783, 98037783, 154473797, 185397944],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2705640, 2705640, 3244727, 4786289, 4786289, 4786289, 3244727, 4786289, 4786289, 4786289, 3244727, 4899882, 6502240, 4046551, 4046551, 2498102, 2051193]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 111382236, 111382236, 131900405, 131900405, 111382236, 86258691, 86258691, 86258691, 111382236, 86258691, 86258691, 86258691, 111382236, 83589989, 57826129, 97653107, 98532549, 153965347, 185050096],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3537977, 3537977, 2954153, 2954153, 3537977, 4620711, 4620711, 4620711, 3537977, 4620711, 4620711, 4620711, 3537977, 4779534, 6992226, 4062822, 4025622, 2506575, 2055397]⟩]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 104063452122200020 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 104063452122200020 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 104063452122200020 ≤ 106338577569222078 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,422971576],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,133344221],
![0,0,0,0],
![0,0,9073686980,0],
![0,33596723548,0,0],
![0,0,0,58604380],
![0,0,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,0],
![0,0,0,296384793],
![351501806738,1190188122167,65536232084,1115361991],
![6029120474122,0,0,944823480],
![773608551298,0,0,0],
![42572309310369,0,59600168953,0],
![39141097520010,240102865224,18768271606,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1819958260001,116541786388,18640464020,519114905]
  | some i => match i.val with
    | 1 => ![379918035611,113882554988,9823266126,451680246]
    | 3 => ![375235368612,114033971249,9789374582,457173629]
    | 4 => ![375235368612,114033971249,9789374582,457173629]
    | 5 => ![1838612350031,116485776559,19114180277,510234010]
    | 7 => ![1947406319536,117434663363,20245200654,474154687]
    | 9 => ![1840376549351,116485783341,19716810079,509393495]
    | 10 => ![1991907592216,118081361381,20707834532,463814667]
    | 12 => ![1830169028851,116485983360,19273596194,514253235]
    | 13 => ![2019924139361,118499045230,20999092604,457414562]
    | 15 => ![2539554739301,116485776559,17270246138,563006000]
    | 16 => ![3118008060506,162051947664,41624819576,350388918]
    | 17 => ![1942388060851,117084803875,19834942000,485648814]
    | 18 => ![1891094592521,116935701155,19659785334,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 88738711, 89949635, 151690028, 183493472],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 4489009, 4427809, 2544490, 2074210]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 89914514, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4429584, 2544723, 2074325]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 88684097, 89914514, 151676088, 183483935],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 4491769, 4429584, 2544723, 2074325]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 96505324, 97123329, 153672386, 184849671],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 4111374, 4085232, 2511457, 2057819]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 97774237, 98295371, 153996264, 185071247],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 4057699, 4035655, 2506060, 2055141]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 96525901, 97747816, 153677638, 184853264],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 4110503, 4058816, 2511369, 2057776]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 98293275, 98774784, 154128744, 185161881],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 4035743, 4015375, 2503852, 2054046]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 96406847, 97288527, 153647250, 184832475],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 4115539, 4078244, 2511876, 2058027]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 98620043, 99076606, 154212149, 185218941],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 4021921, 4002608, 2502462, 2053356]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 145073452, 80404005, 80404005, 80404005, 145073452, 74761620, 72693960, 95212516, 95212516, 155759083, 186277252],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2664687, 4969142, 4969142, 4969142, 2664687, 5359699, 5524401, 4166060, 4166060, 2476685, 2040566]⟩,
⟨0,162051158170,0,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 177418198, 177418198, 129133695, 170456466, 177418198, 156961267, 156961267, 156961267, 177418198, 156961267, 156961267, 156961267, 177418198, 146527426, 86967597, 111427480, 120450416, 157481131, 187455365],[2231772, 2231772, 1839373, 1839373, 1839373, 1839373, 2147634, 2147634, 3014949, 2231772, 2147634, 2456652, 2456652, 2456652, 2147634, 2456652, 2456652, 2456652, 2147634, 2632737, 4578522, 3536403, 3258228, 2447989, 2026327]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 111682337, 111682337, 132255788, 132255788, 111682337, 84497166, 84497166, 84497166, 111682337, 84497166, 84497166, 84497166, 111682337, 82309647, 57958562, 97715705, 97870232, 153981325, 185061027],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3527535, 3527535, 2946343, 2946343, 3527535, 4725545, 4725545, 4725545, 3527535, 4725545, 4725545, 4725545, 3527535, 4855732, 6975177, 4060175, 4053638, 2506309, 2055265]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 108814223, 108814223, 128859328, 128859328, 108814223, 83476488, 83476488, 83476488, 108814223, 83476488, 83476488, 83476488, 108814223, 81567780, 56692873, 97117448, 97688723, 153828625, 184665266],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3627324, 3627324, 3022636, 3022636, 3627324, 4786289, 4786289, 4786289, 3627324, 4786289, 4786289, 4786289, 3627324, 4899882, 7138111, 4085481, 4061316, 2508853, 2060048]⟩,
⟨45487,116540914937,8265866591,0,0,0,0,[118728973, 118728973, 118728973, 118728973, 118728973, 118728973, 104836570, 104836570, 124148935, 124148935, 104836570, 80786131, 80786131, 80786131, 104836570, 80786131, 80786131, 80786131, 104836570, 76227026, 54937546, 96287754, 96632431, 153616853, 184811679],[3306458, 3306458, 3306458, 3306458, 3306458, 3306458, 3765716, 3765716, 3154607, 3154607, 3765716, 4946401, 4946401, 4946401, 3765716, 4946401, 4946401, 4946401, 3765716, 5258266, 7369795, 4120577, 4105997, 2512382, 2058278]⟩]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 102971174737436249 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 102971174737436249 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 102971174737436249 ≤ 105246300184458307 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991060,0],
![122289104283,0,0,0],
![0,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,258098914],
![0,0,0,0],
![0,143918092308,76434775875,616641574],
![6906517954954,305314980281,0,1179848112],
![42016374987136,0,0,0],
![0,685976655020,64430979267,0],
![39148176997450,239947842797,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904883,111559373864,24299298466,446591007]
  | some i => match i.val with
    | 1 => ![379918035611,109993403225,10693793144,451680269]
    | 3 => ![375235384581,110156294073,10657332151,457173567]
    | 4 => ![375235384581,110156294073,10657332151,457173567]
    | 5 => ![1387025991563,106107214449,17541746075,568894142]
    | 7 => ![1516963990883,106904294380,18434749321,524877933]
    | 9 => ![1393648436423,106070869428,17625499873,566301187]
    | 10 => ![1638928910693,107416151645,18818888314,514115583]
    | 12 => ![1399906775633,106133742489,17704647719,563850087]
    | 13 => ![1537567823883,108251286586,19445649135,509943257]
    | 15 => ![3661115247791,104904298603,15703720101,622121612]
    | 16 => ![4446585954203,248003364482,53554830011,350388918]
    | 17 => ![2911819882403,106355615180,17983133243,538202209]
    | 18 => ![2350623148971,106191856835,17777591110,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 104443685, 104443685, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3779385, 3779385, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 110422095, 111142458, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3571382, 3546319, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 170456466, 170456466, 150457925, 98175723, 98175723, 98175723, 146945235, 98175723, 98175723, 98175723, 146945235, 91649591, 66396622, 111937617, 112067850, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2231772, 2231772, 2565022, 4040716, 4040716, 4040716, 2623556, 4040716, 4040716, 4040716, 2623556, 4341892, 6064700, 3518654, 3514123, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 110499335, 111229249, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3568695, 3543299, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 112465921, 112465921, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3500273, 3500273, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 110572328, 111311268, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3566155, 3540446, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 146945235, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 112177930, 113115414, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2623556, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3510293, 3477675, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 170456466, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 119304667, 108836757, 108836757, 160036419, 188716689],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2231772, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 3290328, 3626540, 3626540, 2405409, 2011083]⟩,
⟨0,248002584139,0,0,0,0,0,[170456466, 202924353, 250671239, 250671239, 170456466, 202924353, 250671239, 202924353, 129133695, 170456466, 314270382, 206906623, 206906623, 206906623, 170456466, 206906623, 206906623, 206906623, 170456466, 170456466, 138686559, 146107087, 148461716, 162374756, 190817680],[2231772, 1839373, 1445925, 1445925, 2231772, 1839373, 1445925, 1839373, 3014949, 2231772, 1119833, 1806558, 1806558, 1806558, 2231772, 1806558, 1806558, 1806558, 2231772, 2231772, 2805033, 2641974, 2598286, 2366443, 1985691]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 171753581, 96777531, 96777531, 96777531, 181739255, 96777531, 96777531, 96777531, 170456466, 90344342, 100815414, 111599854, 111599854, 157805776, 187691884],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2216095, 4099859, 4099859, 4099859, 2095411, 4099859, 4099859, 4099859, 2231772, 4407860, 3929056, 3530405, 3530405, 2442579, 2023469]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 197793728, 170456466, 96141177, 96141177, 96141177, 146945235, 96141177, 96141177, 96141177, 129133695, 89750290, 86967597, 111386857, 111386857, 156135100, 186548917],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 1901380, 2231772, 4126777, 4126777, 4126777, 2623556, 4126777, 4126777, 4126777, 3014949, 4437884, 4578522, 3537816, 3537816, 2470419, 2037283]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 110730488, 110730488, 202924353, 146945235, 160656082, 105771365, 105771365, 105771365, 160656082, 105771365, 105771365, 105771365, 129133695, 105771365, 70897038, 114064840, 118145103, 154196261, 185222491],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3560652, 3560652, 1839373, 2623556, 2395083, 3733192, 3733192, 3733192, 2395083, 3733192, 3733192, 3733192, 3014949, 3733192, 5667537, 3444643, 3322816, 2502727, 2053313]⟩]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 107583677164687390 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 107583677164687390 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 107583677164687390 ≤ 110005438376110568 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![0,0,10150345559,0],
![0,0,0,0],
![0,28590424319,0,61423794],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4567090945,0,296321744],
![422310696950,496489311400,8492921856,2101637446],
![5790673600102,0,55285936817,0],
![0,0,0,0],
![39488882833686,733416148710,69822073969,0],
![37615316822011,231576926238,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904883,114070203543,23792415634,446590197]
  | some i => match i.val with
    | 1 => ![379918035611,109993503699,10693793054,451680239]
    | 3 => ![375235368612,110156280132,10657332241,457173444]
    | 4 => ![375235368612,110156280132,10657332241,457173444]
    | 5 => ![1387025992452,106107375957,17541745973,593234650]
    | 7 => ![1516963990883,106904296173,18434749256,524877933]
    | 9 => ![1393648447380,106071111517,17625500144,589379475]
    | 10 => ![1638928910694,107416151645,18818888624,514115583]
    | 12 => ![1399906775634,106133742489,17704647604,585736600]
    | 13 => ![1537567823883,108251291267,19445649369,514839980]
    | 15 => ![3611182620384,106074668175,15703720370,648719255]
    | 16 => ![4189435255883,239888594698,55354191994,350388918]
    | 17 => ![2869569317883,106355625348,17983133360,538202630]
    | 18 => ![2807812500986,106191856835,17777591255,546897280]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 87962293, 88131221, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4528250, 4519712, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88093438, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4521622, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88093438, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4521622, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94062907, 94829994, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4219922, 4182240, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 86100258, 86100258, 86100258, 100532331, 86100258, 86100258, 86100258, 100532331, 82731570, 54785345, 95613774, 95755386, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4630140, 4630140, 4630140, 3941031, 4630140, 4630140, 4630140, 3941031, 4830622, 7391534, 4149086, 4143096, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94141949, 94916786, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4215927, 4178569, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88262698, 88262698, 88262698, 107352111, 88262698, 88262698, 88262698, 107352111, 83841799, 57794893, 96153423, 96153458, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4513067, 4513067, 4513067, 3678194, 4513067, 4513067, 4513067, 3678194, 4764548, 6996247, 4126259, 4126258, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80834905, 80834905, 80834905, 93986972, 80834905, 80834905, 80834905, 93986972, 80621450, 51896898, 94216643, 94998804, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4943498, 4943498, 4943498, 4223760, 4943498, 4943498, 4943498, 4223760, 4956202, 7814673, 4212152, 4175100, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 91072592, 91072592, 91072592, 101684416, 91072592, 91072592, 91072592, 101684416, 85653246, 55293756, 95859691, 96802951, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4371054, 4371054, 4371054, 3892297, 4371054, 4371054, 4371054, 3892297, 4656743, 7318917, 4138684, 4098784, 2743922, 2196288]⟩,
⟨42118,106073873970,6291617117,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 142275237, 80167474, 80167474, 80167474, 150547053, 80167474, 80167474, 80167474, 146945235, 74838422, 106461276, 92925270, 92925304, 147640754, 177216169],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2726175, 4985515, 4985515, 4985515, 2563536, 4985515, 4985515, 4985515, 2623556, 5354383, 3709188, 4277419, 4277417, 2611966, 2150076]⟩,
⟨0,239887814355,0,0,0,0,0,[202924353, 170456466, 170456466, 250671239, 202924353, 170456466, 202924353, 202924353, 170456466, 129133695, 249965977, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 249965977, 189435162, 120729956, 127510930, 134013876, 149362205, 178793432],[1839373, 2231772, 2231772, 1445925, 1839373, 2231772, 1839373, 1839373, 2231772, 3014949, 1451736, 1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 1451736, 2002400, 3250396, 3060414, 2907711, 2583280, 2131013]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 179449120, 179449120, 154799485, 82351047, 82351047, 82351047, 163799455, 82351047, 82351047, 82351047, 163799455, 81426321, 88161580, 95287356, 95287390, 145432980, 176105314],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2123089, 2123089, 2492675, 4853268, 4853268, 4853268, 2342702, 4853268, 4853268, 4853268, 2342702, 4908301, 4518178, 4162894, 4162893, 2656786, 2163501]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 178139935, 178139935, 153670133, 81232027, 81232027, 81232027, 146945235, 81232027, 81232027, 81232027, 162604443, 80832269, 86637703, 95074359, 95074393, 145249131, 175979536],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2138911, 2138911, 2511494, 4919864, 4919864, 4919864, 2623556, 4919864, 4919864, 4919864, 2362616, 4943655, 4598155, 4171904, 4171902, 2660826, 2165022]⟩,
⟨66735,114069422991,23791304248,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 110730488, 110730488, 159521834, 129133695, 110730488, 105209874, 105209874, 105209874, 110730488, 105209874, 105209874, 105209874, 110730488, 98216154, 59285760, 97790608, 101307372, 141949245, 173721971],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3560652, 3560652, 2413983, 3014949, 3560652, 3752727, 3752727, 3752727, 3560652, 3752727, 3752727, 3752727, 3560652, 4039005, 6816493, 4057006, 3908246, 2733338, 2192306]⟩]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 100794020136907376 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 100794020136907376 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 100794020136907376 ≤ 103215781348330554 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![285350600171,0,0,522624081],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![422918281530,56438112434,0,230230164],
![0,0,0,0],
![500662854179,74715982086,11342652871,0],
![0,0,0,0],
![460868251970,0,0,0],
![0,0,0,664077360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,224347603],
![0,0,0,0],
![0,143979634342,76434775875,498745505],
![6906517954954,302447474642,0,1318509154],
![467190051617,0,0,0],
![41549184935520,928305379779,64430979268,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1313982406081,102584696178,26111105357,476270733]
  | some i => match i.val with
    | 1 => ![379917954009,99804762714,12974353389,451680044]
    | 3 => ![375235384580,99804771157,12974353389,457173568]
    | 4 => ![375235384580,99804771157,12974353389,457173568]
    | 5 => ![1059475068478,96882565084,16262973221,615495307]
    | 7 => ![1229271006780,97554212014,16962410817,573715703]
    | 9 => ![1068396893821,96834000979,16399923428,608170010]
    | 10 => ![1390513513941,97964581339,17282713941,562571830]
    | 12 => ![1083368432274,109493638151,16629736811,591589475]
    | 13 => ![1184513901780,99161309408,20981328165,531950263]
    | 15 => ![3396328376300,98153980982,17430553547,557428380]
    | 16 => ![4029033672260,209328916571,53027680355,411899006]
    | 17 => ![2751190043510,96932565900,16477160600,600670030]
    | 18 => ![2665633218253,96722309638,16246908186,616607970]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99803967459,12973345394,127574842,3058623,88188923,4516796,[65043848, 65043848, 65043848, 65043848, 65043848, 65043848, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 104405902, 104405902, 151744844, 183535855],[6193713, 6193713, 6193713, 6193713, 6193713, 6193713, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99803967459,12973345394,126002473,3102676,87101988,4571730,[64586034, 64586034, 64586034, 64586034, 64586034, 64586034, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6240744, 6240744, 6240744, 6240744, 6240744, 6240744, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99803967459,12973345394,126002473,3102676,87101988,4571730,[64586034, 64586034, 64586034, 64586034, 64586034, 64586034, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6240744, 6240744, 6240744, 6240744, 6240744, 6240744, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82889361, 82889361, 175831947, 175831947, 136654240, 85466249, 85466249, 85466249, 136654240, 85466249, 85466249, 85466249, 136654240, 79784967, 60305098, 107622712, 107622712, 152918392, 184348256],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4821231, 4821231, 2166805, 2166805, 2849691, 4667872, 4667872, 4667872, 2849691, 4667872, 4667872, 4667872, 2849691, 5011991, 6698898, 3668779, 3668779, 2524021, 2063879]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92383647, 92383647, 180286962, 180286962, 146148526, 87631690, 87631690, 87631690, 146148526, 87631690, 87631690, 87631690, 129133695, 81806462, 64494898, 108538604, 108538604, 153423872, 184694073],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4304793, 4304793, 2112963, 2112963, 2641063, 4544959, 4544959, 4544959, 2641063, 4544959, 4544959, 4544959, 3014949, 4885678, 6250106, 3636913, 3636913, 2515598, 2059700]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83388232, 83388232, 176704241, 176704241, 137153112, 85890244, 85890244, 85890244, 137153112, 85890244, 85890244, 85890244, 137153112, 80180776, 60525249, 107512406, 107512406, 152944952, 184366427],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4791542, 4791542, 2156263, 2156263, 2838729, 4642639, 4642639, 4642639, 2838729, 4642639, 4642639, 4642639, 2838729, 4984594, 6673500, 3672617, 3672617, 2523579, 2063660]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 182327111, 182327111, 155164554, 88623341, 88623341, 88623341, 155164554, 88623341, 88623341, 88623341, 155164554, 82732194, 68473643, 108870524, 108870524, 153903889, 185022469],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2088306, 2088306, 2486592, 4494840, 4494840, 4494840, 2486592, 4494840, 4494840, 4494840, 2486592, 4830584, 5876052, 3625365, 3625365, 2507599, 2055731]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84225380, 84225380, 178168021, 178168021, 137990259, 86601740, 86601740, 86601740, 137990259, 86601740, 86601740, 86601740, 137990259, 80844977, 60894679, 108193864, 108193864, 152989522, 184396919],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4741720, 4741720, 2138572, 2138572, 2820334, 4600295, 4600295, 4600295, 2820334, 4600295, 4600295, 4600295, 2820334, 4942899, 6630881, 3648908, 3648908, 2522836, 2063291]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89881015, 89881015, 205885163, 205885163, 143645894, 94572344, 94572344, 94572344, 143645894, 94572344, 94572344, 94572344, 143645894, 93421831, 63390494, 110516703, 112703285, 153290631, 184602918],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4431277, 4431277, 1814975, 1814975, 2696056, 4194175, 4194175, 4194175, 2696056, 4194175, 4194175, 4194175, 2696056, 4252322, 6363561, 3568091, 3492014, 2517818, 2060801]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 183268762, 183268762, 158094439, 89081048, 89081048, 89081048, 167285976, 89081048, 89081048, 89081048, 167285976, 83159475, 117968160, 109023726, 109023726, 159875176, 188487188],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2076926, 2076926, 2437769, 4471707, 4471707, 4471707, 2284604, 4471707, 4471707, 4471707, 2284604, 4805156, 3327773, 3620035, 3620035, 2408095, 2013857]⟩,
⟨0,209328136228,0,0,0,0,0,[170456466, 202924353, 146945235, 202924353, 250671239, 170456466, 248934904, 248934904, 146945235, 170456466, 250671239, 199288872, 199288872, 199288872, 202924353, 199288872, 199288872, 170456466, 146945235, 186041346, 133580489, 143693588, 145911940, 161758732, 190396237],[2231772, 1839373, 2623556, 1839373, 1445925, 2231772, 1460233, 1460233, 2623556, 2231772, 1445925, 1883311, 1883311, 1883311, 1839373, 1883311, 1883311, 2231772, 2623556, 2043417, 2917234, 2695008, 2646262, 2376708, 1990785]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 177196198, 177196198, 152856018, 86129368, 86129368, 86129368, 161742996, 86129368, 86129368, 86129368, 161742996, 80404005, 102049036, 107735791, 107735791, 157954607, 187427863],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2150317, 2150317, 2525061, 4628408, 4628408, 4628408, 2376971, 4628408, 4628408, 4628408, 2376971, 4969142, 3876874, 3664845, 3664845, 2440099, 2026660]⟩,
⟨44896,96721461121,10528883205,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 175729621, 175729621, 151590894, 85416512, 85416512, 85416512, 129133695, 85416512, 85416512, 85416512, 129133695, 79738536, 99937881, 107261096, 107261096, 157699905, 187172027],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2168042, 2168042, 2546142, 4670832, 4670832, 4670832, 3014949, 4670832, 4670832, 4670832, 3014949, 5015205, 3966176, 3681361, 3681361, 2444343, 2029752]⟩,
⟨66735,102583854428,26109994443,0,0,0,0,[128469141, 128469141, 128469141, 128469141, 128469141, 128469141, 97120367, 97120367, 146945235, 170456466, 150885247, 99338527, 99338527, 99338527, 150885247, 99338527, 99338527, 99338527, 150885247, 99338527, 66585198, 112026752, 117475795, 153676057, 184866601],[3033567, 3033567, 3033567, 3033567, 3033567, 3033567, 4085357, 4085357, 2623556, 2231772, 2557901, 3991529, 3991529, 3991529, 2557901, 3991529, 3991529, 3991529, 2557901, 3991529, 6047573, 3515552, 3341568, 2511396, 2057615]⟩]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 104610807896575380 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 104610807896575380 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 104610807896575380 ≤ 107032569107998558 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991060,0],
![122289104283,0,0,0],
![0,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,0],
![0,0,0,258098914],
![0,143918092308,76434775874,616641574],
![6906517954954,305405583027,0,1172981029],
![42016374987136,0,0,0],
![0,925833895071,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042377,504969790]
  | some i => match i.val with
    | 1 => ![379918035611,109993403225,10693793144,451680269]
    | 3 => ![375235384581,110156294073,10657332151,457173567]
    | 4 => ![375235384581,110156294073,10657332151,457173567]
    | 5 => ![1387025991563,106107133868,17541746075,575761225]
    | 7 => ![1516963990883,106904294380,18434749322,524878705]
    | 9 => ![1393648436423,106070869428,17625499873,573168270]
    | 10 => ![1638928910693,107416151645,18818888314,514115583]
    | 12 => ![1399906775633,106133742489,17704647719,570717170]
    | 13 => ![1537567823883,108251286586,19445649135,516810340]
    | 15 => ![2730896803145,104904310881,15703720031,622121755]
    | 16 => ![3437166299883,157573593630,41552085707,350388918]
    | 17 => ![2124712006883,106355615180,17983133243,538202209]
    | 18 => ![2074241061983,106192238238,17777591110,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 104443685, 104443685, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3779385, 3779385, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 110422095, 111142458, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3571382, 3546319, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 170456466, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 129133695, 91649591, 66396622, 111937617, 112067850, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 2231772, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 3014949, 4341892, 6064700, 3518654, 3514123, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 170456466, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 110499335, 111229249, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2231772, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3568695, 3543299, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 112465921, 112465921, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3500273, 3500273, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 110572328, 111311268, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3566155, 3540446, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 112177930, 113115414, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3510293, 3477675, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 96351046, 109041289, 109041289, 157267170, 187323405],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4117900, 3619424, 3619424, 2451554, 2027922]⟩,
⟨0,157572804372,0,0,0,0,0,[250671239, 170456466, 202924353, 250671239, 202924353, 170456466, 207902176, 202924353, 146945235, 129133695, 257827771, 169746423, 169746423, 169746423, 250671239, 169746423, 169746423, 169746423, 202924353, 158462701, 113778607, 134333781, 136023639, 159369725, 188761836],[1445925, 2231772, 1839373, 1445925, 1839373, 2231772, 1798354, 1839373, 2623556, 3014949, 1409231, 2243604, 2243604, 2243604, 1445925, 2243604, 2243604, 2243604, 1839373, 2431632, 3454601, 2900681, 2863548, 2416518, 2010538]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 171753581, 96777531, 96777531, 96777531, 181739255, 96777531, 96777531, 96777531, 181739255, 90344342, 81393119, 111599854, 111599854, 155462565, 186088813],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2216095, 4099859, 4099859, 4099859, 2095411, 4099859, 4099859, 4099859, 2095411, 4407860, 4910277, 3530405, 3530405, 2481626, 2042843]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 197793728, 170624229, 96141177, 96141177, 96141177, 170456466, 96141177, 96141177, 96141177, 170456466, 89750290, 80147724, 111386857, 111386857, 155312314, 184554823],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 1901380, 2229745, 4126777, 4126777, 4126777, 2231772, 4126777, 4126777, 4126777, 2231772, 4437884, 4986882, 3537816, 3537816, 2484130, 2061383]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 170456466, 170456466, 153300675, 100928776, 100928776, 100928776, 153300675, 100928776, 100928776, 100928776, 146945235, 95676449, 67651119, 112530583, 113511677, 153804656, 184954580],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 2231772, 2231772, 2517651, 3924261, 3924261, 3924261, 2517651, 3924261, 3924261, 3924261, 2623556, 4146435, 5950759, 3498023, 3463888, 2509253, 2056551]⟩]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 103708790787553644 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 103708790787553644 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 103708790787553644 ≤ 106046406941148970 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76436710541,0,1356996359],
![0,0,0,0],
![99007010445,15175282492,5303543851,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6006890537,0,298407301],
![471790085390,1429453234575,528920946,1937597738],
![6029120474122,0,66341301518,0],
![1113439946008,0,0,0],
![42232477915659,0,61617380651,0],
![39141097520010,0,15465602539,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![838156354347,88533880238,23379586129,572359914]
  | some i => match i.val with
    | 1 => ![379917954009,86826829175,15879283925,451680044]
    | 3 => ![375235368612,86826829175,15879283925,457173444]
    | 4 => ![375235368612,86826829175,15879283925,457173444]
    | 5 => ![730001695201,90624481071,15879283925,660524520]
    | 7 => ![1117473888475,86670972235,16011597643,613800270]
    | 9 => ![739738195821,85736787415,18287489716,651675372]
    | 10 => ![1148291758332,86975248736,16108504156,604999068]
    | 12 => ![759521634242,113118453424,15879283925,634700689]
    | 13 => ![825490861578,88593638305,23243129265,581298395]
    | 15 => ![2148415261201,90514563523,19968453884,534754803]
    | 16 => ![2198762136028,168097043187,44600221119,200119194]
    | 17 => ![1690347230806,86826829175,15879283982,625817808]
    | 18 => ![1625514577411,86826829175,15879283925,625817808]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86825901374,15878275903,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 134922419, 134922419, 61919544, 65581457, 65581457, 65581457, 61919544, 65581457, 65581457, 65581457, 61919544, 61221996, 38966569, 88738711, 91246594, 151690028, 183483935],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2887747, 2887747, 6514670, 6138739, 6138739, 6138739, 6514670, 6138739, 6138739, 6138739, 6514670, 6593121, 10470719, 4489009, 4362260, 2544490, 2074325]⟩,
⟨50956,86825901374,15878275903,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 88684097, 91246594, 151676088, 183483935],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 4491769, 4362260, 2544723, 2074325]⟩,
⟨50956,86825901374,15878275903,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 88684097, 91246594, 151676088, 183483935],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 4491769, 4362260, 2544723, 2074325]⟩,
⟨51339,90623700728,15878268647,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 134922419, 134922419, 72242112, 65581457, 65581457, 65581457, 72242112, 65581457, 65581457, 65581457, 72242112, 61221996, 43521887, 90891885, 91246594, 152239606, 183483935],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2887747, 2887747, 5560393, 6138739, 6138739, 6138739, 5560393, 6138739, 6138739, 6138739, 5560393, 6593121, 9355527, 4380187, 4362260, 2535332, 2074325]⟩,
⟨50434,86670175685,16010587411,0,0,0,0,[101276559, 101276559, 101276559, 101276559, 101276559, 101276559, 88371904, 88371904, 135765181, 135765181, 93907970, 65991097, 65991097, 65991097, 93907970, 65991097, 65991097, 65991097, 93907970, 61604405, 53082964, 91383707, 91383707, 153393106, 183630950],[3909550, 3909550, 3909550, 3909550, 3909550, 3909550, 4507548, 4507548, 2869228, 2869228, 4227753, 6101533, 6101533, 6101533, 4227753, 6101533, 6101533, 6101533, 4227753, 6549005, 7634688, 4355330, 4355330, 2516111, 2072548]⟩,
⟨53259,85735866873,18286465547,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 150261310, 150261310, 72786532, 73037202, 73037202, 73037202, 72786532, 73037202, 73037202, 73037202, 72786532, 68182128, 43762138, 91005445, 93742144, 152268591, 183889287],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2568298, 2568298, 5517027, 5497060, 5497060, 5497060, 5517027, 5497060, 5497060, 5497060, 5517027, 5902529, 9301634, 4374448, 4236134, 2534849, 2069426]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90095113, 90095113, 136382421, 136382421, 95631179, 66291117, 66291117, 66291117, 95631179, 66291117, 66291117, 66291117, 95631179, 61884482, 53843411, 91484128, 91484128, 153484850, 183738624],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4420456, 4420456, 2855664, 2855664, 4148350, 6074283, 6074283, 6074283, 4148350, 6074283, 6074283, 6074283, 4148350, 6518272, 7526072, 4350255, 4350255, 2514582, 2071247]⟩,
⟨56174,113117673081,15878232224,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 115173298, 129133695, 73892747, 65581457, 65581457, 65581457, 73892747, 65581457, 65581457, 65581457, 73892747, 61221996, 44250307, 91236189, 91246594, 152327486, 183483935],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 3406077, 3014949, 5428910, 6138739, 6138739, 6138739, 5428910, 6138739, 6138739, 6138739, 5428910, 6593121, 9197781, 4362786, 4362260, 2533868, 2074325]⟩,
⟨60565,88592857962,23242065880,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 179259316, 179259316, 77581475, 82518562, 82518562, 82518562, 77581475, 82518562, 82518562, 82518562, 77581475, 82504786, 45878132, 92005617, 98877522, 152523876, 184063936],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2125383, 2125383, 5164513, 4843298, 4843298, 4843298, 5164513, 4843298, 4843298, 4843298, 5164513, 4844118, 8862505, 4323898, 4011029, 2530595, 2067315]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116095557, 116095557, 160968088, 160968088, 138857031, 78241426, 78241426, 78241426, 146930114, 78241426, 78241426, 78241426, 146930114, 73040406, 78521975, 95484076, 95484076, 156462206, 186758283],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3380238, 3380238, 2389883, 2389883, 2801287, 5118833, 5118833, 5118833, 2623888, 5118833, 5118833, 5118833, 2623888, 5496804, 5099413, 4154573, 4154573, 2464968, 2034752]⟩,
⟨0,168096255790,0,0,0,0,0,[284077790, 284077790, 284077790, 284077790, 284077790, 284077790, 148833110, 148833110, 250671239, 202924353, 154369177, 154500767, 154500767, 154500767, 154369177, 154500767, 154500767, 154500767, 129133695, 144230485, 79764310, 108022684, 121009223, 156612088, 186860822],[1274640, 1274640, 1274640, 1274640, 1274640, 1274640, 2592097, 2592097, 1445925, 1839373, 2499846, 2497653, 2497653, 2497653, 2499846, 2497653, 2497653, 2497653, 3014949, 2683210, 5013421, 3654863, 3242572, 2462471, 2033513]⟩,
⟨46734,86825901374,13822097398,0,0,0,0,[101141885, 101141885, 101141885, 101141885, 101141885, 101141885, 92321313, 92321313, 134922419, 134922419, 116389064, 65581457, 65581457, 65581457, 123155870, 65581457, 65581457, 65581457, 123155870, 61221996, 67218910, 91246594, 91246594, 155098543, 183483935],[3915247, 3915247, 3915247, 3915247, 3915247, 3915247, 4307943, 4307943, 2887747, 2887747, 3372015, 6138739, 6138739, 6138739, 3182429, 6138739, 6138739, 6138739, 3182429, 6593121, 5990015, 4362260, 4362260, 2487692, 2074325]⟩,
⟨44896,86825901374,12651575710,0,0,0,0,[99466992, 101141885, 101141885, 101141885, 101141885, 101141885, 92321313, 92321313, 134922419, 134922419, 116389064, 65581457, 65581457, 65581457, 122315520, 65581457, 65581457, 65581457, 115173298, 61221996, 65619129, 91246594, 91246594, 154905537, 183483935],[3986095, 3915247, 3915247, 3915247, 3915247, 3915247, 4307943, 4307943, 2887747, 2887747, 3372015, 6138739, 6138739, 6138739, 3205973, 6138739, 6138739, 6138739, 3406077, 6593121, 6135317, 4362260, 4362260, 2490908, 2074325]⟩,
⟨58839,88533094996,23378514682,0,0,0,0,[108288933, 108288933, 108288933, 108288933, 108288933, 108288933, 72753612, 72753612, 129133695, 146945235, 78289678, 83271833, 83271833, 83271833, 78289678, 83271833, 83271833, 83271833, 78289678, 82899170, 46190659, 92153340, 99018928, 152561581, 184089731],[3645600, 3645600, 3645600, 3645600, 3645600, 3645600, 5519649, 5519649, 3014949, 2623556, 5115493, 4798469, 4798469, 4798469, 5115493, 4798469, 4798469, 4798469, 5115493, 4820647, 8803273, 4316432, 4005048, 2529967, 2067004]⟩]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 94698105279061501 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 94698105279061501 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 94698105279061501 ≤ 97035721432656827 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![294419494587,0,0,508323426],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![413849387114,56875872979,0,234638321],
![0,0,0,0],
![21708805699,0,8159021742,0],
![0,0,0,0],
![0,0,0,33403484],
![0,22138693885,0,811022159],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,255147911],
![0,5960530594,0,0],
![469263664192,1429906307372,871652027,2175525237],
![6029120474122,0,64455828163,0],
![43345917861666,0,0,0],
![0,0,78577192452,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1205602094847,99718911386,21118717526,522881654]
  | some i => match i.val with
    | 1 => ![379917954010,99366998620,13072339108,451680044]
    | 3 => ![375235373065,99367001215,13072339108,457173444]
    | 4 => ![375235373065,99367001215,13072339108,457173444]
    | 5 => ![1059475067643,96882703585,16262973591,635391905]
    | 7 => ![1229270878467,97554212014,16962410534,584742483]
    | 9 => ![1068396945197,96833648480,16399923496,624482871]
    | 10 => ![1390513567197,97964581339,17282714181,562572104]
    | 12 => ![1083368517197,109493638151,16629736753,607769476]
    | 13 => ![1184514026197,99161309408,20981328208,531950724]
    | 15 => ![2415196854623,98153980982,17430553251,557427644]
    | 16 => ![2932911507197,197957387257,40746701883,350388918]
    | 17 => ![1949022183497,96932524446,16477160542,618330645]
    | 18 => ![1904128815937,96841556150,16246908271,636671759]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99366206914,13071331022,127574842,3058623,88188923,4516796,[65930521, 65930521, 65930521, 65930521, 65930521, 65930521, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 88738711, 89698191, 151690028, 183483935],[6107034, 6107034, 6107034, 6107034, 6107034, 6107034, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 4489009, 4440517, 2544490, 2074325]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 89698191, 151676088, 183483935],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4440517, 2544723, 2074325]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 89698191, 151676088, 183483935],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4440517, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82382265, 82382265, 146170634, 146170634, 83596133, 75609838, 75609838, 75609838, 83596133, 75609838, 75609838, 75609838, 83596133, 70583751, 48470041, 93004548, 93004548, 152836578, 184277866],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4851410, 4851410, 2640577, 2640577, 4779169, 5300987, 5300987, 5300987, 4779169, 5300987, 5300987, 5300987, 4779169, 5692492, 8380869, 4273412, 4273412, 2525384, 2064730]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91876551, 91876551, 160009056, 160009056, 93090419, 77775279, 77775279, 77775279, 93090419, 77775279, 77775279, 77775279, 93090419, 72605246, 52659840, 93729353, 93729353, 153342058, 184623682],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4330421, 4330421, 2405865, 2405865, 4269072, 5151099, 5151099, 5151099, 4269072, 5151099, 5151099, 5151099, 4269072, 5531468, 7695123, 4236780, 4236780, 2516961, 2060550]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82881137, 82881137, 147042928, 147042928, 84095004, 76033833, 76033833, 76033833, 84095004, 76033833, 76033833, 76033833, 84095004, 70979560, 48690192, 93146465, 93146465, 152863138, 184296037],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4821720, 4821720, 2621928, 2621928, 4749479, 5271639, 5271639, 5271639, 4749479, 5271639, 5271639, 5271639, 4749479, 5660963, 8342732, 4266239, 4266239, 2524942, 2064510]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 162049205, 162049205, 102106446, 78766930, 78766930, 78766930, 102106446, 78766930, 78766930, 78766930, 102106446, 73530978, 56638586, 94061274, 94061274, 153822075, 184952079],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2371868, 2371868, 3874446, 5082458, 5082458, 5082458, 3874446, 5082458, 5082458, 5082458, 3874446, 5457727, 7145100, 4220005, 4220005, 2508962, 2056582]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83718284, 83718284, 148506708, 148506708, 84932152, 76745329, 76745329, 76745329, 84932152, 76745329, 76745329, 76745329, 84932152, 71643761, 49059622, 93384613, 93384613, 152907708, 184326529],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4771899, 4771899, 2597536, 2597536, 4699658, 5222390, 5222390, 5222390, 4699658, 5222390, 5222390, 5222390, 4699658, 5608056, 8278736, 4254203, 4254203, 2524199, 2064142]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89373919, 89373919, 158395775, 158395775, 90587787, 90217748, 90217748, 90217748, 90587787, 90217748, 90217748, 90217748, 90587787, 84220615, 51555437, 94689123, 97894034, 153208817, 184532528],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4456906, 4456906, 2432748, 2432748, 4395556, 4414258, 4414258, 4414258, 4395556, 4414258, 4414258, 4414258, 4395556, 4742004, 7868509, 4188273, 4052631, 2519182, 2061652]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 162990856, 162990856, 140601960, 79224637, 79224637, 79224637, 148776493, 79224637, 79224637, 79224637, 129133695, 73958259, 81923177, 94214475, 94214475, 156872545, 187039010],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2356177, 2356177, 2762944, 5050776, 5050776, 5050776, 2593041, 5050776, 5050776, 5050776, 3014949, 5423692, 4878732, 4212262, 4212262, 2458130, 2031359]⟩,
⟨0,197956606914,0,0,0,0,0,[250671239, 170456466, 202924353, 202924353, 202924353, 202924353, 187137143, 187137143, 146945235, 170456466, 188351011, 151410856, 151410856, 151410856, 188351011, 151410856, 151410856, 151410856, 188351011, 141345972, 94698049, 115081452, 118376287, 158413775, 188093419],[1445925, 2231772, 1839373, 1839373, 1839373, 1839373, 2030173, 2030173, 2623556, 2231772, 2015503, 2549142, 2549142, 2549142, 2015503, 2549142, 2549142, 2549142, 2015503, 2746595, 4187822, 3409272, 3316339, 2432448, 2018616]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156918292, 156918292, 133335962, 76272957, 76272957, 76272957, 133335962, 76272957, 76272957, 76272957, 133335962, 71202789, 70420076, 93226503, 93226503, 155484749, 186089571],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2457368, 2457368, 2922608, 5255087, 5255087, 5255087, 2922608, 5255087, 5255087, 5255087, 2922608, 5643182, 5705530, 4262194, 4262194, 2481256, 2042834]⟩,
⟨44896,96840762362,10503291944,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155451715, 155451715, 130825702, 75560101, 75560101, 75560101, 130825702, 75560101, 75560101, 75560101, 130825702, 70537319, 69312306, 92987900, 92987900, 155351102, 185998138],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2481807, 2481807, 2977768, 5304430, 5304430, 5304430, 2977768, 5304430, 5304430, 5304430, 2977768, 5696191, 5799880, 4274253, 4274253, 2483483, 2043939]⟩,
⟨58839,99718130584,21117645847,0,0,0,0,[117872709, 117872709, 117872709, 117872709, 117872709, 117872709, 90553089, 90553089, 129133695, 146945235, 91766957, 90643102, 90643102, 90643102, 91766957, 90643102, 90643102, 90643102, 91766957, 84617693, 52075801, 94909563, 98036407, 153271596, 184575477],[3330447, 3330447, 3330447, 3330447, 3330447, 3330447, 4397310, 4397310, 3014949, 2623556, 4335960, 4392761, 4392761, 4392761, 4335960, 4392761, 4392761, 4392761, 4335960, 4718372, 7786466, 4178875, 4046609, 2518135, 2061133]⟩]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 97557141272075537 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 97557141272075537 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 97557141272075537 ≤ 99894757425670863 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![298833889104,0,0,502005462],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409434992597,57047065532,0,236784045],
![0,0,0,0],
![21708805699,0,8120703054,0],
![0,0,0,0],
![0,0,0,33528235],
![0,22138693885,0,846528281],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,257951176],
![0,5960530594,0,0],
![469263664192,1429759291563,0,2137456475],
![6029120474122,0,65628289242,0],
![43345917861666,0,0,0],
![0,0,78276383400,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842318224,97845292738,17189609587,568738284]
  | some i => match i.val with
    | 1 => ![379917954010,99195806067,13110657796,451680044]
    | 3 => ![375235373120,99195808662,13110657796,457173444]
    | 4 => ![375235373120,99195808662,13110657796,457173444]
    | 5 => ![1059475288714,96882873291,16262973144,603077809]
    | 7 => ![1229270944714,97554212014,16962410667,573715452]
    | 9 => ![1068397029904,96833814941,16399923747,598002874]
    | 10 => ![1390513557574,97964581339,17282714032,562571435]
    | 12 => ![1083368538604,109493638151,16629736891,589486749]
    | 13 => ![1184513839714,105284715250,19670733718,531950554]
    | 15 => ![1765907921714,98211990763,17475825767,555852620]
    | 16 => ![2196824867464,181004760893,32782910689,350388918]
    | 17 => ![1400752766194,96932524446,16477160638,590598447]
    | 18 => ![1364166456724,96672351097,16246908018,599144469]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99195014361,13109649711,127574842,3058623,88188923,4516796,[66362120, 66362120, 66362120, 66362120, 66362120, 66362120, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 88738711, 90009910, 151690028, 183483935],[6067834, 6067834, 6067834, 6067834, 6067834, 6067834, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 4489009, 4424762, 2544490, 2074325]⟩,
⟨50956,99195014361,13109649711,126002473,3102676,87101988,4571730,[65904307, 65904307, 65904307, 65904307, 65904307, 65904307, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 90009910, 151676088, 183483935],[6109415, 6109415, 6109415, 6109415, 6109415, 6109415, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4424762, 2544723, 2074325]⟩,
⟨50956,99195014361,13109649711,126002473,3102676,87101988,4571730,[65904307, 65904307, 65904307, 65904307, 65904307, 65904307, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 90009910, 151676088, 183483935],[6109415, 6109415, 6109415, 6109415, 6109415, 6109415, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4424762, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82135430, 82135430, 145739035, 145739035, 83349298, 75491204, 75491204, 75491204, 83349298, 75491204, 75491204, 75491204, 83349298, 70473003, 48361113, 93179254, 93276558, 152823436, 184268876],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4866100, 4866100, 2650061, 2650061, 4793859, 5309199, 5309199, 5309199, 4793859, 5309199, 5309199, 5309199, 4793859, 5701314, 8399738, 4264582, 4259665, 2525603, 2064839]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91629716, 91629716, 159764988, 159764988, 92843584, 77656645, 77656645, 77656645, 92843584, 77656645, 77656645, 77656645, 92843584, 72494498, 52550913, 94001364, 94001364, 153328916, 184614692],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4342897, 4342897, 2409932, 2409932, 4281547, 5159310, 5159310, 5159310, 4281547, 5159310, 5159310, 5159310, 4281547, 5540289, 7711558, 4223033, 4223033, 2517180, 2060659]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82634302, 82634302, 146611329, 146611329, 83848170, 75915199, 75915199, 75915199, 83848170, 75915199, 75915199, 75915199, 83848170, 70868813, 48581264, 93283314, 93418476, 152849997, 184287046],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4836410, 4836410, 2630893, 2630893, 4764169, 5279850, 5279850, 5279850, 4764169, 5279850, 5279850, 5279850, 4764169, 5669785, 8361602, 4259323, 4252492, 2525161, 2064619]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 161805137, 161805137, 101859611, 78648297, 78648297, 78648297, 101859611, 78648297, 78648297, 78648297, 101859611, 73420231, 56529658, 94333284, 94333284, 153808934, 184943088],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2375935, 2375935, 3884887, 5090670, 5090670, 5090670, 3884887, 5090670, 5090670, 5090670, 3884887, 5466549, 7159122, 4206257, 4206257, 2509181, 2056690]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83471449, 83471449, 148075109, 148075109, 84685317, 76626696, 76626696, 76626696, 84685317, 76626696, 76626696, 76626696, 84685317, 71533013, 48950695, 93457933, 93656624, 152894567, 184317538],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4786589, 4786589, 2604728, 2604728, 4714348, 5230602, 5230602, 5230602, 4714348, 5230602, 5230602, 5230602, 4714348, 5616878, 8297606, 4250498, 4240456, 2524418, 2064250]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89127084, 89127084, 157964176, 157964176, 90340952, 86041546, 86041546, 86041546, 90340952, 86041546, 86041546, 86041546, 90340952, 80322022, 51446509, 94637636, 96807916, 153195675, 184523537],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4469381, 4469381, 2439940, 2439940, 4408031, 4633634, 4633634, 4633634, 4408031, 4633634, 4633634, 4633634, 4408031, 4974817, 7885683, 4190875, 4098574, 2519401, 2061761]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603533, 101603533, 163035149, 163035149, 122850116, 79246166, 79246166, 79246166, 122850116, 79246166, 79246166, 79246166, 122850116, 73978357, 65792704, 94533400, 94533400, 154926478, 185707639],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895719, 3895719, 2355439, 2355439, 3190996, 5049286, 5049286, 5049286, 3190996, 5049286, 5049286, 5049286, 3190996, 5422091, 6119552, 4196143, 4196143, 2490559, 2047450]⟩,
⟨0,181003980550,0,0,0,0,0,[208808282, 170456466, 202924353, 202924353, 202924353, 202924353, 145731368, 145731368, 146945235, 170456466, 146945235, 126636522, 126636522, 126636522, 146945235, 126636522, 126636522, 126636522, 146945235, 118218487, 76425806, 106444665, 110395664, 156209313, 186585270],[1790888, 2231772, 1839373, 1839373, 1839373, 1839373, 2650230, 2650230, 2623556, 2231772, 2623556, 3084912, 3084912, 3084912, 2623556, 3084912, 3084912, 3084912, 2623556, 3320760, 5244507, 3709766, 3572302, 2469182, 2036843]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156674224, 156674224, 102432145, 76154323, 76154323, 76154323, 102432145, 76154323, 76154323, 76154323, 102432145, 71092042, 56782316, 93498514, 93498514, 153839416, 184963942],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2461435, 2461435, 3860668, 5263299, 5263299, 5263299, 3860668, 5263299, 5263299, 5263299, 3860668, 5652004, 7126597, 4248447, 4248447, 2508674, 2056438]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155207647, 155207647, 100386385, 75441467, 75441467, 75441467, 100386385, 75441467, 75441467, 75441467, 100386385, 70426572, 55879528, 93259910, 93259910, 153730499, 184889428],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2485874, 2485874, 3947204, 5312641, 5312641, 5312641, 3947204, 5312641, 5312641, 5312641, 3947204, 5705012, 7242815, 4260506, 4260506, 2510488, 2057339]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 85510912, 85510912, 129133695, 146945235, 86724780, 78360048, 78360048, 78360048, 86724780, 78360048, 78360048, 78360048, 86724780, 73151143, 49850703, 93883343, 94236803, 153003149, 184391823],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4665214, 4665214, 3014949, 2623556, 4592973, 5110622, 5110622, 5110622, 4592973, 5110622, 5110622, 5110622, 4592973, 5487984, 8141698, 4228997, 4211133, 2522609, 2063353]⟩]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 94955272711058865 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 94955272711058865 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 94955272711058865 ≤ 97230398158080923 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![298833889104,0,0,502005462],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409434992597,57047065532,0,236784045],
![0,0,0,0],
![21708805699,0,8120703054,0],
![0,22138693885,0,33528235],
![0,0,0,0],
![0,0,0,846528281],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,264239485],
![0,5960530594,0,0],
![469263664192,285876829408,65628289242,1052308878],
![6029120474123,218728094318,0,1078859289],
![43345917861666,0,0,0],
![0,925154367837,59521563690,0],
![39141097520010,0,18754819711,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022332848847,97086172776,15692839538,640987022]
  | some i => match i.val with
    | 1 => ![379917954009,99195806067,13110657909,451680044]
    | 3 => ![375235373120,99195825402,13110657796,457173630]
    | 4 => ![375235373120,99195825402,13110657796,457173630]
    | 5 => ![1059475288713,96882873291,16262973144,603077808]
    | 7 => ![1229270944713,97554212014,16962410667,573715452]
    | 9 => ![1068397029903,96833814941,16399923747,598002873]
    | 10 => ![1390513557573,97964581339,17282714032,562571435]
    | 12 => ![1083368538603,109493638151,16629736891,589486748]
    | 13 => ![1184513839713,112238934185,18182320371,531950553]
    | 15 => ![1664317075713,98277861519,17527240882,554063762]
    | 16 => ![2068489617713,194965609545,31729275338,290351647]
    | 17 => ![1316073550203,96932524446,16477160638,590598447]
    | 18 => ![1280770081023,96672351097,16246908018,599144468]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99195014361,13109649711,127574842,3058623,88188923,4516796,[66362120, 66362120, 66362120, 66362120, 66362120, 66362120, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 88738711, 90009910, 151690028, 183483935],[6067834, 6067834, 6067834, 6067834, 6067834, 6067834, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 4489009, 4424762, 2544490, 2074325]⟩,
⟨50956,99195014361,13109649711,126002473,3102676,87101988,4571730,[65904307, 65904307, 65904307, 65904307, 65904307, 65904307, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 90009910, 151676088, 183483935],[6109415, 6109415, 6109415, 6109415, 6109415, 6109415, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4424762, 2544723, 2074325]⟩,
⟨50956,99195014361,13109649711,126002473,3102676,87101988,4571730,[65904307, 65904307, 65904307, 65904307, 65904307, 65904307, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 88684097, 90009910, 151676088, 183483935],[6109415, 6109415, 6109415, 6109415, 6109415, 6109415, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4491769, 4424762, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82135430, 82135430, 145739035, 145739035, 83349298, 75491204, 75491204, 75491204, 83349298, 75491204, 75491204, 75491204, 83349298, 70473003, 48361113, 93179254, 93276558, 152823436, 184268876],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4866100, 4866100, 2650061, 2650061, 4793859, 5309199, 5309199, 5309199, 4793859, 5309199, 5309199, 5309199, 4793859, 5701314, 8399738, 4264582, 4259665, 2525603, 2064839]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91629716, 91629716, 159764988, 159764988, 92843584, 77656645, 77656645, 77656645, 92843584, 77656645, 77656645, 77656645, 92843584, 72494498, 52550913, 94001364, 94001364, 153328916, 184614692],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4342897, 4342897, 2409932, 2409932, 4281547, 5159310, 5159310, 5159310, 4281547, 5159310, 5159310, 5159310, 4281547, 5540289, 7711558, 4223033, 4223033, 2517180, 2060659]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82634302, 82634302, 146611329, 146611329, 83848170, 75915199, 75915199, 75915199, 83848170, 75915199, 75915199, 75915199, 83848170, 70868813, 48581264, 93283314, 93418476, 152849997, 184287046],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4836410, 4836410, 2630893, 2630893, 4764169, 5279850, 5279850, 5279850, 4764169, 5279850, 5279850, 5279850, 4764169, 5669785, 8361602, 4259323, 4252492, 2525161, 2064619]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 161805137, 161805137, 101859611, 78648297, 78648297, 78648297, 101859611, 78648297, 78648297, 78648297, 101859611, 73420231, 56529658, 94333284, 94333284, 153808934, 184943088],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2375935, 2375935, 3884887, 5090670, 5090670, 5090670, 3884887, 5090670, 5090670, 5090670, 3884887, 5466549, 7159122, 4206257, 4206257, 2509181, 2056690]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83471449, 83471449, 148075109, 148075109, 84685317, 76626696, 76626696, 76626696, 84685317, 76626696, 76626696, 76626696, 84685317, 71533013, 48950695, 93457933, 93656624, 152894567, 184317538],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4786589, 4786589, 2604728, 2604728, 4714348, 5230602, 5230602, 5230602, 4714348, 5230602, 5230602, 5230602, 4714348, 5616878, 8297606, 4250498, 4240456, 2524418, 2064250]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89127084, 89127084, 157964176, 157964176, 90340952, 81433456, 81433456, 81433456, 90340952, 81433456, 81433456, 81433456, 90340952, 76020249, 51446509, 94637636, 95265519, 153195675, 184523537],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4469381, 4469381, 2439940, 2439940, 4408031, 4907876, 4907876, 4907876, 4408031, 4907876, 4907876, 4907876, 4408031, 5272579, 7885683, 4190875, 4163818, 2519401, 2061761]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902458, 101902458, 163362633, 163362633, 117169573, 79405346, 79405346, 79405346, 117169573, 79405346, 79405346, 79405346, 117169573, 74126956, 63285897, 94586680, 94586680, 154624043, 185500733],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883074, 3883074, 2349982, 2349982, 3350147, 5038268, 5038268, 5038268, 3350147, 5038268, 5038268, 5038268, 3350147, 5410254, 6374306, 4193450, 4193450, 2495599, 2049951]⟩,
⟨0,194964829202,0,0,0,0,0,[202097229, 202097229, 202097229, 202097229, 202097229, 202097229, 138555377, 138555377, 146945235, 146945235, 139769244, 123374493, 123374493, 123374493, 139769244, 123374493, 123374493, 123374493, 139769244, 115173298, 73259064, 104947832, 109303814, 155827260, 186323895],[1849369, 1849369, 1849369, 1849369, 1849369, 1849369, 2807916, 2807916, 2623556, 2623556, 2781242, 3176304, 3176304, 3176304, 2781242, 3176304, 3176304, 3176304, 2781242, 3406077, 5479387, 3761845, 3610290, 2475549, 2040002]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156674224, 156674224, 97697228, 76154323, 76154323, 76154323, 97697228, 76154323, 76154323, 76154323, 97697228, 71092042, 54692811, 93498514, 93498514, 153587327, 184791479],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2461435, 2461435, 4060956, 5263299, 5263299, 5263299, 4060956, 5263299, 5263299, 5263299, 4060956, 5652004, 7404751, 4248447, 4248447, 2512874, 2058523]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155207647, 155207647, 95723208, 75441467, 75441467, 75441467, 95723208, 75441467, 75441467, 75441467, 95723208, 70426572, 53821682, 93259910, 93259910, 153482229, 184719578],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2485874, 2485874, 4144457, 5312641, 5312641, 5312641, 4144457, 5312641, 5312641, 5312641, 4144457, 5705012, 7529175, 4260506, 4260506, 2514626, 2059392]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 80058590, 80058590, 142107610, 129133695, 79855139, 73726085, 73726085, 73726085, 81272457, 73726085, 73726085, 73726085, 81272457, 68825218, 47444610, 92685746, 92685746, 152712864, 184193229],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4993051, 4993051, 2729859, 3014949, 5007134, 5442186, 5442186, 5442186, 4917458, 5442186, 5442186, 5442186, 4917458, 5844120, 8565616, 4289524, 4289524, 2527446, 2065753]⟩]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 94876827884085028 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 94876827884085028 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 94876827884085028 ≤ 97151953331107086 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991060,0],
![122289104283,0,0,0],
![0,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,0],
![0,0,0,258098914],
![0,143918092308,75684301141,616641574],
![6637350673964,297966054753,0,1197107715],
![40299213726966,0,0,0],
![0,948205619961,60183893502,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042107,500591829]
  | some i => match i.val with
    | 1 => ![379918035610,109993403225,10693793183,451680269]
    | 3 => ![375235384581,110156294073,10657332588,457173567]
    | 4 => ![375235384581,110156294073,10657332588,457173567]
    | 5 => ![1387025992451,106106965227,17541746075,573034379]
    | 7 => ![1516963990882,106904294380,18434749321,524877933]
    | 9 => ![1393648447379,106070700787,17625499873,570380629]
    | 10 => ![1638928910693,107416151645,18818888314,514115583]
    | 12 => ![1399906775633,106133742489,17704647719,567872594]
    | 13 => ![1537567823882,108251286586,19445649135,512708369]
    | 15 => ![2730896803145,104904249255,15703720031,622121064]
    | 16 => ![3437166299882,157573593630,41552085359,350388918]
    | 17 => ![2124712006882,106355615180,17983133243,538202704]
    | 18 => ![2074241061983,106192069597,17777591516,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 103665993, 103666009, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3808476, 3808476, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 109784712, 110364781, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3593558, 3573376, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 170456466, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 129133695, 91649591, 66396622, 111290158, 111290173, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 2231772, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 3014949, 4341892, 6064700, 3541180, 3541180, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 170456466, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 109863754, 110451573, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2231772, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3590808, 3570357, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 111688229, 111688245, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3527330, 3527330, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 109938448, 110533591, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3588209, 3567503, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 111581496, 112337738, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3531044, 3504733, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 96351046, 108322690, 108460091, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4117900, 3644425, 3639645, 2550091, 2095033]⟩,
⟨0,157572804372,0,0,0,0,0,[250671239, 170456466, 202924353, 250671239, 202924353, 170456466, 207902176, 202924353, 146945235, 129133695, 257827771, 169746423, 169746423, 169746423, 250671239, 169746423, 169746423, 169746423, 202924353, 158462701, 113778607, 134254064, 135245962, 153456449, 183208991],[1445925, 2231772, 1839373, 1445925, 1839373, 2231772, 1798354, 1839373, 2623556, 3014949, 1409231, 2243604, 2243604, 2243604, 1445925, 2243604, 2243604, 2243604, 1839373, 2431632, 3454601, 2902433, 2880637, 2515055, 2077648]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 171753581, 96777531, 96777531, 96777531, 181739255, 96777531, 96777531, 96777531, 181739255, 90344342, 81393119, 110822162, 110822177, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2216095, 4099859, 4099859, 4099859, 2095411, 4099859, 4099859, 4099859, 2095411, 4407860, 4910277, 3557463, 3557462, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 197793728, 170624229, 96141177, 96141177, 96141177, 170456466, 96141177, 96141177, 96141177, 170456466, 89750290, 80147724, 110609165, 110609181, 149399038, 179001978],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 1901380, 2229745, 4126777, 4126777, 4126777, 2231772, 4126777, 4126777, 4126777, 2231772, 4437884, 4986882, 3564874, 3564873, 2582667, 2128493]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 170456466, 170456466, 153300675, 100928776, 100928776, 100928776, 153300675, 100928776, 100928776, 100928776, 146945235, 95676449, 67651119, 111942374, 112734000, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 2231772, 2231772, 2517651, 3924261, 3924261, 3924261, 2517651, 3924261, 3924261, 3924261, 2623556, 4146435, 5950759, 3518488, 3490946, 2607790, 2123662]⟩]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 101881102235557252 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 101881102235557252 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 101881102235557252 ≤ 104218718389152578 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![892869333209,0,13235991060,0],
![0,0,0,0],
![0,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258098914],
![0,8786954652,0,0],
![0,441884147061,75684301141,616641574],
![6637350673964,0,0,1197107715],
![38171647123566,0,0,0],
![0,732622630618,35280727760,0],
![37615316822010,231576926238,19550258242,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042107,500591829]
  | some i => match i.val with
    | 1 => ![379918035611,109993503699,10693793352,451680269]
    | 3 => ![375235384581,110156280132,10657332151,457173567]
    | 4 => ![375235384581,110156280132,10657332151,457173567]
    | 5 => ![1387025992451,106107375957,17541746075,573034379]
    | 7 => ![1516963990883,106904294380,18434749321,524877933]
    | 9 => ![1393648447379,106071111517,17625499965,570380629]
    | 10 => ![1638928910693,107416151645,18818888445,514115583]
    | 12 => ![1399906775633,106133742489,17704647719,567872594]
    | 13 => ![1537567823883,108251286586,19445649190,512708369]
    | 15 => ![2730896803145,104904249255,15703720031,622121064]
    | 16 => ![3437166299883,229596636667,41552085359,350388918]
    | 17 => ![2124712006883,106355615180,17983133243,538202704]
    | 18 => ![2074241061983,106191989327,17777591110,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 103665993, 103666028, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3808476, 3808475, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 115173298, 89068657, 63190339, 109784712, 110364800, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 3406077, 4472334, 6384122, 3593558, 3573376, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 201979449, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 150457925, 91649591, 66396622, 111290158, 111290192, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 1850793, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2565022, 4341892, 6064700, 3541180, 3541179, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 109863754, 110451592, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3590808, 3570356, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 170456466, 202924353, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 111688229, 111688264, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2231772, 1839373, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3527330, 3527329, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 109938448, 110533610, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3588209, 3567502, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 202924353, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 111581496, 112337757, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1839373, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3531044, 3504732, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 96351046, 108322690, 108460110, 145020154, 175822885],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4117900, 3644425, 3639644, 2665858, 2166915]⟩,
⟨0,229595856324,0,0,0,0,0,[202924353, 170456466, 250671239, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 250671239, 169746423, 169746423, 169746423, 202924353, 169746423, 169746423, 169746423, 202924353, 158462701, 113778607, 134254064, 135245981, 147122709, 177261316],[1839373, 2231772, 1445925, 1839373, 2231772, 2231772, 1839373, 2231772, 1839373, 2231772, 1445925, 2243604, 2243604, 2243604, 1839373, 2243604, 2243604, 2243604, 1839373, 2431632, 3454601, 2902433, 2880637, 2620599, 2149530]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 171753581, 96777531, 96777531, 96777531, 181739255, 96777531, 96777531, 96777531, 181739255, 90344342, 81393119, 110822162, 110822196, 143215549, 174588293],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2216095, 4099859, 4099859, 4099859, 2095411, 4099859, 4099859, 4099859, 2095411, 4407860, 4910277, 3557463, 3557462, 2705513, 2181836]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 170456466, 197793728, 170624229, 96141177, 96141177, 96141177, 170456466, 96141177, 96141177, 96141177, 146945235, 89750290, 80147724, 110609165, 110609199, 143065298, 173054303],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2231772, 1901380, 2229745, 4126777, 4126777, 4126777, 2231772, 4126777, 4126777, 4126777, 2623556, 4437884, 4986882, 3564874, 3564872, 2708814, 2200375]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 170456466, 202924353, 153300675, 100928776, 100928776, 100928776, 153300675, 100928776, 100928776, 100928776, 153300675, 95676449, 67651119, 111942374, 112734019, 141557640, 173454060],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 2231772, 1839373, 2517651, 3924261, 3924261, 3924261, 2517651, 3924261, 3924261, 3924261, 2517651, 4146435, 5950759, 3518488, 3490945, 2741944, 2195544]⟩]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 99984145577122085 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 99984145577122085 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 99984145577122085 ≤ 102321761730717411 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,79769243043,13235991060,0],
![122289104283,0,0,0],
![0,0,0,0],
![0,0,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,0],
![0,0,0,258098914],
![0,143918092308,75684301141,616641574],
![6637350673964,297966054753,0,1197107715],
![40299213726966,0,0,0],
![0,948205619961,40713040496,0],
![38408058643611,0,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511625941,542302989]
  | some i => match i.val with
    | 1 => ![379918035610,109993403225,10693793183,451680269]
    | 3 => ![375235384581,110156294073,10657332588,457173567]
    | 4 => ![375235384581,110156294073,10657332588,457173567]
    | 5 => ![1387025992451,106106965227,17541746075,573034379]
    | 7 => ![1516963990882,106904294380,18434749321,524877933]
    | 9 => ![1393648447379,106070700787,17625499873,570380629]
    | 10 => ![1638928910693,107416151645,18818888314,514115583]
    | 12 => ![1399906775633,106133742489,17704647719,567872594]
    | 13 => ![1537567823882,108251286586,19445649135,512708369]
    | 15 => ![2255994908873,104904249255,15703720031,622121064]
    | 16 => ![2921829884882,198465518203,35424355782,356294674]
    | 17 => ![1722871811963,106355615180,17983133243,538202704]
    | 18 => ![1678489367303,106191856835,17777591516,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 103665993, 103666009, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3808476, 3808476, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 109784712, 110364781, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3593558, 3573376, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 146945235, 170456466, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 146945235, 91649591, 66396622, 111290158, 111290173, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2623556, 2231772, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2623556, 4341892, 6064700, 3541180, 3541180, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 109863754, 110451573, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3590808, 3570357, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 111688229, 111688245, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3527330, 3527330, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 109938448, 110533591, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3588209, 3567503, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 202924353, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 111581496, 112337738, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1839373, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3531044, 3504733, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 170456466, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 84632594, 108322690, 108460091, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2231772, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4717486, 3644425, 3639645, 2573650, 2106722]⟩,
⟨0,198464737860,0,0,0,0,0,[225632758, 202924353, 170456466, 225632758, 202924353, 202924353, 170456466, 179086677, 129133695, 115173298, 229012272, 150775124, 150775124, 150775124, 229012272, 150775124, 150775124, 150775124, 202924353, 140752500, 101062415, 128103290, 128895983, 151922299, 182159426],[1652249, 1839373, 2231772, 1652249, 1839373, 1839373, 2231772, 2127469, 3014949, 3406077, 1624401, 2559736, 2559736, 2559736, 1624401, 2559736, 2559736, 2559736, 1839373, 2759636, 3918608, 3043817, 3021609, 2540620, 2090333]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 161971451, 96777531, 96777531, 96777531, 161971451, 96777531, 96777531, 96777531, 161971451, 90344342, 71477506, 110822162, 110822177, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2373164, 4099859, 4099859, 4099859, 2373164, 4099859, 4099859, 4099859, 2373164, 4407860, 5621299, 3557463, 3557462, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 197793728, 159489769, 96141177, 96141177, 96141177, 129133695, 96141177, 96141177, 96141177, 146945235, 89750290, 70382347, 110609165, 110609181, 148220890, 179627164],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 1901380, 2414518, 4126777, 4126777, 4126777, 3014949, 4126777, 4126777, 4126777, 2623556, 4437884, 5708535, 3564874, 3564873, 2602299, 2120937]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 170456466, 146945235, 147480439, 97096899, 97096899, 97096899, 147480439, 97096899, 97096899, 97096899, 115173298, 91871778, 65082666, 110700024, 111369838, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2231772, 2623556, 2614638, 4086350, 4086350, 4086350, 2614638, 4086350, 4086350, 4086350, 3406077, 4330663, 6189726, 3561712, 3538408, 2612953, 2126224]⟩]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 99928287757456678 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 99928287757456678 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 99928287757456678 ≤ 102203413204478736 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991060,0],
![0,79769243043,0,0],
![122289104283,0,0,0],
![0,0,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258098914],
![0,8786954652,0,0],
![0,441884147061,75684301141,616641574],
![6637350673965,0,0,1197107715],
![0,0,0,0],
![38171647123566,732622630618,54830986001,0],
![37615316822010,231576926238,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559682,107006727334,18511625941,542302989]
  | some i => match i.val with
    | 1 => ![379918035610,109993503699,10693793352,451680269]
    | 3 => ![375235384581,110156280132,10657332151,457173567]
    | 4 => ![375235384581,110156280132,10657332151,457173567]
    | 5 => ![1387025992450,106107375957,17541746075,573034379]
    | 7 => ![1516963990882,106904294380,18434749321,524877933]
    | 9 => ![1393648447378,106071111517,17625499965,570380629]
    | 10 => ![1638928910692,107416151645,18818888445,514115583]
    | 12 => ![1399906775632,106133742489,17704647719,567872594]
    | 13 => ![1537567823882,108251286586,19445649190,512708369]
    | 15 => ![2255994908872,104904249255,15703720031,622121064]
    | 16 => ![2921829884882,146188465849,35424355782,350388918]
    | 17 => ![1722871811962,106355615180,17983133243,538202704]
    | 18 => ![1678489367302,106191856835,17777591110,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 103665993, 103666028, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3808476, 3808475, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 109784712, 110364800, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3593558, 3573376, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 201979449, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 150457925, 91649591, 66396622, 111290158, 111290192, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 1850793, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2565022, 4341892, 6064700, 3541180, 3541179, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 109863754, 110451592, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3590808, 3570356, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 202924353, 202924353, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 146945235, 92759819, 69406170, 111688229, 111688264, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1839373, 1839373, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2623556, 4285781, 5791354, 3527330, 3527329, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 109938448, 110533610, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3588209, 3567502, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 111581496, 112337757, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3531044, 3504732, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 170456466, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 84632594, 108322690, 108460110, 143606377, 174855671],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2231772, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4717486, 3644425, 3639644, 2696924, 2178604]⟩,
⟨0,146187681136,0,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 170456466, 225632758, 179086677, 179086677, 170456466, 146945235, 229012272, 150775124, 150775124, 150775124, 202924353, 150775124, 150775124, 150775124, 229012272, 140752500, 101062415, 128103290, 128896002, 145588559, 176211751],[1839373, 2231772, 2231772, 1839373, 2231772, 1652249, 2127469, 2127469, 2231772, 2623556, 1624401, 2559736, 2559736, 2559736, 1839373, 2559736, 2559736, 2559736, 1624401, 2759636, 3918608, 3043817, 3021608, 2653368, 2162215]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 161971451, 96777531, 96777531, 96777531, 161971451, 96777531, 96777531, 96777531, 161971451, 90344342, 71477506, 110822162, 110822196, 142019276, 173769881],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2373164, 4099859, 4099859, 4099859, 2373164, 4099859, 4099859, 4099859, 2373164, 4407860, 5621299, 3557463, 3557462, 2731800, 2191727]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 170456466, 159489769, 96141177, 96141177, 96141177, 146945235, 96141177, 96141177, 96141177, 115173298, 89750290, 70382347, 110609165, 110609199, 141887150, 173679489],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 2231772, 2414518, 4126777, 4126777, 4126777, 2623556, 4126777, 4126777, 4126777, 3406077, 4437884, 5708535, 3564874, 3564872, 2734703, 2192819]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 129133695, 170456466, 147480439, 97096899, 97096899, 97096899, 147480439, 97096899, 97096899, 97096899, 146945235, 91871778, 65082666, 110700024, 111369857, 141247768, 173242066],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 3014949, 2231772, 2614638, 4086350, 4086350, 4086350, 2614638, 4086350, 4086350, 4086350, 2623556, 4330663, 6189726, 3561712, 3538407, 2748753, 2198106]⟩]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 98031333302872889 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 98031333302872889 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 98031333302872889 ≤ 100306458749894947 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991060,0],
![0,0,0,0],
![122289104283,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,258098914],
![0,143918092308,75684301141,616641574],
![6637350673964,297966054753,0,1197107715],
![38171647123566,0,0,0],
![0,964199556856,54830986001,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891883,106335315952,17014855700,589729844]
  | some i => match i.val with
    | 1 => ![379918035611,109993403225,10693793352,451680269]
    | 3 => ![375235384581,110156294073,10657332151,457173567]
    | 4 => ![375235384581,110156294073,10657332151,457173567]
    | 5 => ![1387025992451,106107375957,17541746075,573034379]
    | 7 => ![1516963990883,106904294380,18434749321,524877933]
    | 9 => ![1393648447379,106071111517,17625499965,570380629]
    | 10 => ![1638928910693,107416151645,18818888445,514115583]
    | 12 => ![1399906775633,106133742489,17704647719,567872594]
    | 13 => ![1537567823883,108251286586,19445649190,512708369]
    | 15 => ![2088655421883,104904249255,15703720031,622121064]
    | 16 => ![2740242585057,139934953784,33265150201,288782275]
    | 17 => ![1581276805432,106355615180,17983133243,538202704]
    | 18 => ![1539039841883,106191856835,17777591110,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 103665993, 103666028, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3808476, 3808475, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 170456466, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 109784712, 110364800, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 2231772, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3593558, 3573376, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 201979449, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 150457925, 91649591, 66396622, 111290158, 111290192, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 1850793, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2565022, 4341892, 6064700, 3541180, 3541179, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 109863754, 110451592, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3590808, 3570356, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 170456466, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 129133695, 92759819, 69406170, 111688229, 111688264, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2231772, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 3014949, 4285781, 5791354, 3527330, 3527329, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 109938448, 110533610, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3588209, 3567502, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 111581496, 112337757, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3531044, 3504732, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 170456466, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 80503406, 108322690, 108460110, 143108209, 174514858],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2231772, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4963227, 3644425, 3639644, 2707871, 2182723]⟩,
⟨0,139934167893,0,0,0,0,0,[211879857, 202924353, 211879857, 202924353, 202924353, 202924353, 168933066, 168933066, 146945235, 146945235, 218858661, 144090277, 144090277, 144090277, 218858661, 144090277, 144090277, 144090277, 218858661, 134512021, 96581658, 125935965, 126658483, 145047976, 175841919],[1765577, 1839373, 1765577, 1839373, 1839373, 1839373, 2257158, 2257158, 2623556, 2623556, 1708070, 2686291, 2686291, 2686291, 1708070, 2686291, 2686291, 2686291, 1708070, 2896765, 4108145, 3104539, 3084297, 2665247, 2166685]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 199102913, 199102913, 154054043, 96777531, 96777531, 96777531, 154054043, 96777531, 96777531, 96777531, 154054043, 90344342, 67983578, 110822162, 110822196, 141597749, 173481500],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 1885558, 1885558, 2505097, 4099859, 4099859, 4099859, 2505097, 4099859, 4099859, 4099859, 2505097, 4407860, 5920563, 3557463, 3557462, 2741062, 2195212]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 197793728, 197793728, 151692322, 96141177, 96141177, 96141177, 146945235, 96141177, 96141177, 96141177, 129133695, 89750290, 66941358, 110609165, 110609165, 141472010, 173395478],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 1901380, 1901380, 2544452, 4126777, 4126777, 4126777, 2623556, 4126777, 4126777, 4126777, 3014949, 4437884, 6015224, 3564874, 3564874, 2743825, 2196252]⟩,
⟨45487,106334331042,10335437677,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 90937213, 90937213, 129133695, 170456466, 140862808, 92740040, 92740040, 92740040, 140862808, 92740040, 92740040, 92740040, 140862808, 87545852, 62162326, 109287466, 109818800, 140895442, 173001028],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4377896, 4377896, 3014949, 2231772, 2757212, 4286780, 4286780, 4286780, 2757212, 4286780, 4286780, 4286780, 2757212, 4549297, 6489729, 3610859, 3592372, 2756495, 2201019]⟩]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 97298423371621075 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 97298423371621075 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 97298423371621075 ≤ 99573548818643133 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![892869333209,0,13235991059,0],
![0,0,0,0],
![0,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,258098914],
![0,0,0,0],
![0,441884147061,0,616641574],
![6637350673964,0,75684301141,1197107715],
![0,0,0,0],
![40299213726966,948205619961,40713040496,0],
![38408058643611,0,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891882,106335396222,17014855700,589729844]
  | some i => match i.val with
    | 1 => ![379918035610,109993403225,10693793184,451680269]
    | 3 => ![375235384581,110156280132,10657332589,457173567]
    | 4 => ![375235384581,110156280132,10657332589,457173567]
    | 5 => ![1387025992451,106106965227,17541746076,573034379]
    | 7 => ![1516963990882,106904294380,18434749322,524877933]
    | 9 => ![1393648447379,106070700787,17625499874,570380629]
    | 10 => ![1638928910693,107416151645,18818888315,514115583]
    | 12 => ![1399906775633,106133742489,17704647720,567872594]
    | 13 => ![1537567823882,108251286586,19445649136,512708369]
    | 15 => ![2088655421882,104904249255,15703720032,622121064]
    | 16 => ![2740242585057,185370982870,33265150577,350388918]
    | 17 => ![1581276805432,106355615180,17983133244,538202704]
    | 18 => ![1539039841882,106191856835,17777591517,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 103665993, 103666009, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3808476, 3808476, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 109784712, 110364781, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3593558, 3573376, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 170456466, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 146945235, 91649591, 66396622, 111290158, 111290173, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 2231772, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2623556, 4341892, 6064700, 3541180, 3541180, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 109863754, 110451573, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3590808, 3570357, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 146945235, 92759819, 69406170, 111688229, 111688245, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2623556, 4285781, 5791354, 3527330, 3527330, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 109938448, 110533591, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3588209, 3567503, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 111581496, 112337738, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3531044, 3504733, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 80503406, 108322690, 108460091, 149441949, 180462533],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4963227, 3644425, 3639645, 2581952, 2110841]⟩,
⟨0,185370202527,0,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 211879857, 211879857, 168933066, 168933066, 170456466, 146945235, 218858661, 144090277, 144090277, 144090277, 202924353, 144090277, 144090277, 144090277, 202924353, 134512021, 96581658, 125935965, 126658465, 151381716, 181789594],[2231772, 1839373, 2231772, 2231772, 1765577, 1765577, 2257158, 2257158, 2231772, 2623556, 1708070, 2686291, 2686291, 2686291, 1839373, 2686291, 2686291, 2686291, 1839373, 2896765, 4108145, 3104539, 3084297, 2549628, 2094803]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 199102913, 199102913, 154054043, 96777531, 96777531, 96777531, 154054043, 96777531, 96777531, 96777531, 154054043, 90344342, 67983578, 110822162, 110822177, 147931489, 179429175],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 1885558, 1885558, 2505097, 4099859, 4099859, 4099859, 2505097, 4099859, 4099859, 4099859, 2505097, 4407860, 5920563, 3557463, 3557462, 2607121, 2123330]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 170456466, 197793728, 151692322, 96141177, 96141177, 96141177, 151692322, 96141177, 96141177, 96141177, 151692322, 89750290, 66941358, 110609165, 110609181, 147805750, 179343153],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2231772, 1901380, 2544452, 4126777, 4126777, 4126777, 2544452, 4126777, 4126777, 4126777, 2544452, 4437884, 6015224, 3564874, 3564873, 2609217, 2124370]⟩,
⟨45487,106334331042,10335437677,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 90937213, 90937213, 129133695, 146945235, 140862808, 92740040, 92740040, 92740040, 140862808, 92740040, 92740040, 92740040, 129133695, 87545852, 62162326, 109287466, 109818781, 147229182, 178948703],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4377896, 4377896, 3014949, 2623556, 2757212, 4286780, 4286780, 4286780, 2757212, 4286780, 4286780, 4286780, 3014949, 4549297, 6489729, 3610859, 3592373, 2618824, 2129137]⟩]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 99195383034622546 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 99195383034622546 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 99195383034622546 ≤ 101470508481644604 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,79769243043,13235991059,0],
![122289104283,0,0,0],
![0,0,0,0],
![0,0,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,0],
![0,0,0,258098914],
![0,143918092308,76434775875,616641574],
![6906517954954,305405583027,0,1172981029],
![42016374987136,0,0,0],
![0,925833895071,45668877102,0],
![39148176997450,0,18762102166,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511626047,545730425]
  | some i => match i.val with
    | 1 => ![379918035611,109993403225,10693793145,451680269]
    | 3 => ![375235384581,110156294073,10657332151,457173567]
    | 4 => ![375235384581,110156294073,10657332151,457173567]
    | 5 => ![1387025991563,106107133868,17541746076,575761225]
    | 7 => ![1516963990883,106904294380,18434749322,524878705]
    | 9 => ![1393648436423,106070869428,17625499874,573168270]
    | 10 => ![1638928910693,107416151645,18818888315,514115583]
    | 12 => ![1399906775633,106133742489,17704647720,570717170]
    | 13 => ![1537567823883,108251286586,19445649136,516810340]
    | 15 => ![2255994908873,104904310881,15703720032,622121755]
    | 16 => ![2921829884883,198465518203,35424355972,356294674]
    | 17 => ![1722871811963,106355615180,17983133244,538202209]
    | 18 => ![1678489367303,106191856835,17777591111,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 104443685, 104443685, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3779385, 3779385, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 110422095, 111142458, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3571382, 3546319, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 146945235, 170456466, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 146945235, 91649591, 66396622, 111937617, 112067850, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2623556, 2231772, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2623556, 4341892, 6064700, 3518654, 3514123, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 110499335, 111229249, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3568695, 3543299, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 112465921, 112465921, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3500273, 3500273, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 110572328, 111311268, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3566155, 3540446, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 202924353, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 112177930, 113115414, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1839373, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3510293, 3477675, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 170456466, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 84632594, 109041289, 109041289, 155853393, 186356191],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2231772, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4717486, 3619424, 3619424, 2475113, 2039612]⟩,
⟨0,198464737860,0,0,0,0,0,[225632758, 202924353, 170456466, 225632758, 202924353, 202924353, 170456466, 179086677, 129133695, 115173298, 229012272, 150775124, 150775124, 150775124, 229012272, 150775124, 150775124, 150775124, 202924353, 140752500, 101062415, 128323186, 129673660, 157835575, 187712271],[1652249, 1839373, 2231772, 1652249, 1839373, 1839373, 2231772, 2127469, 3014949, 3406077, 1624401, 2559736, 2559736, 2559736, 1624401, 2559736, 2559736, 2559736, 1839373, 2759636, 3918608, 3037657, 3003083, 2442083, 2023223]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 161971451, 96777531, 96777531, 96777531, 161971451, 96777531, 96777531, 96777531, 161971451, 90344342, 71477506, 111599854, 111599854, 154266292, 185270401],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2373164, 4099859, 4099859, 4099859, 2373164, 4099859, 4099859, 4099859, 2373164, 4407860, 5621299, 3530405, 3530405, 2501560, 2052734]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 197793728, 159489769, 96141177, 96141177, 96141177, 129133695, 96141177, 96141177, 96141177, 146945235, 89750290, 70382347, 111386857, 111386857, 154134166, 185180009],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 1901380, 2414518, 4126777, 4126777, 4126777, 3014949, 4126777, 4126777, 4126777, 2623556, 4437884, 5708535, 3537816, 3537816, 2503762, 2053827]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 170456466, 146945235, 147480439, 97096899, 97096899, 97096899, 147480439, 97096899, 97096899, 97096899, 115173298, 91871778, 65082666, 111316546, 112147515, 153494784, 184742586],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2231772, 2623556, 2614638, 4086350, 4086350, 4086350, 2614638, 4086350, 4086350, 4086350, 3406077, 4330663, 6189726, 3540262, 3511351, 2514416, 2059113]⟩]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 101755930959593026 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 101755930959593026 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 101755930959593026 ≤ 104031056406615084 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![892869333209,0,13235991059,0],
![0,0,0,0],
![0,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,258098914],
![0,0,0,0],
![0,449323675334,0,616641574],
![6906517954954,0,76434775875,1172981029],
![105533681733,0,0,0],
![41910841305404,925833895071,45668877102,0],
![39148176997450,0,18762102166,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891882,106335564864,17014856042,592075515]
  | some i => match i.val with
    | 1 => ![379918035610,109993403225,10693793145,451680269]
    | 3 => ![375235384581,110156280132,10657332151,457173567]
    | 4 => ![375235384581,110156280132,10657332151,457173567]
    | 5 => ![1387025991563,106107133869,17541746076,575761225]
    | 7 => ![1516963990882,106904294380,18434749322,524878705]
    | 9 => ![1393648436422,106070869429,17625499874,573168270]
    | 10 => ![1638928910692,107416151645,18818888315,514115583]
    | 12 => ![1399906775632,106133742489,17704647720,570717170]
    | 13 => ![1537567823882,108251286586,19445649136,516810340]
    | 15 => ![2088655421882,104904310882,15703720032,622121755]
    | 16 => ![2740242585057,185370982870,33265150202,350388918]
    | 17 => ![1581276805432,106355615180,17983133244,538202209]
    | 18 => ![1539039841882,106191856835,17777591111,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 104443685, 104443685, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3779385, 3779385, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 110422095, 111142458, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3571382, 3546319, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 170456466, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 146945235, 91649591, 66396622, 111937617, 112067850, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 2231772, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2623556, 4341892, 6064700, 3518654, 3514123, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 110499335, 111229249, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3568695, 3543299, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 146945235, 92759819, 69406170, 112465921, 112465921, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2623556, 4285781, 5791354, 3500273, 3500273, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 110572328, 111311268, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3566155, 3540446, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 112177930, 113115414, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3510293, 3477675, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 80503406, 109041289, 109041289, 155355225, 186015378],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4963227, 3619424, 3619424, 2483415, 2043731]⟩,
⟨0,185370202527,0,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 211879857, 211879857, 168933066, 168933066, 170456466, 146945235, 218858661, 144090277, 144090277, 144090277, 202924353, 144090277, 144090277, 144090277, 202924353, 134512021, 96581658, 126205255, 127436141, 157294992, 187342439],[2231772, 1839373, 2231772, 2231772, 1765577, 1765577, 2257158, 2257158, 2231772, 2623556, 1708070, 2686291, 2686291, 2686291, 1839373, 2686291, 2686291, 2686291, 1839373, 2896765, 4108145, 3096995, 3062509, 2451091, 2027692]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 199102913, 199102913, 154054043, 96777531, 96777531, 96777531, 154054043, 96777531, 96777531, 96777531, 154054043, 90344342, 67983578, 111599854, 111599854, 153844765, 184982020],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 1885558, 1885558, 2505097, 4099859, 4099859, 4099859, 2505097, 4099859, 4099859, 4099859, 2505097, 4407860, 5920563, 3530405, 3530405, 2508584, 2056220]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 170456466, 197793728, 151692322, 96141177, 96141177, 96141177, 151692322, 96141177, 96141177, 96141177, 151692322, 89750290, 66941358, 111386857, 111386857, 153719026, 184895998],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2231772, 1901380, 2544452, 4126777, 4126777, 4126777, 2544452, 4126777, 4126777, 4126777, 2544452, 4437884, 6015224, 3537816, 3537816, 2510680, 2057259]⟩,
⟨45487,106334331042,10335437677,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 90937213, 90937213, 129133695, 146945235, 140862808, 92740040, 92740040, 92740040, 140862808, 92740040, 92740040, 92740040, 129133695, 87545852, 62162326, 109936182, 110596458, 153142458, 184501548],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4377896, 4377896, 3014949, 2623556, 2757212, 4286780, 4286780, 4286780, 2757212, 4286780, 4286780, 4286780, 3014949, 4549297, 6489729, 3588288, 3565316, 2520287, 2062027]⟩]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 101022979893972415 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 101022979893972415 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 101022979893972415 ≤ 103298105340994473 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699739,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,0],
![0,0,0,274073388],
![101667768216,463872468396,728675474,1050004433],
![6386292467792,0,69389921077,883947806],
![0,0,0,0],
![40905757438182,950125878999,67169889412,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042060,496483570]
  | some i => match i.val with
    | 1 => ![379918035610,109993400193,10693793184,451680288]
    | 3 => ![375235374499,110156280132,10657332589,457173504]
    | 4 => ![375235374499,110156280132,10657332589,457173504]
    | 5 => ![1387025995705,106106965228,17541745992,579007475]
    | 7 => ![1516963990882,106904294380,18434749392,524877933]
    | 9 => ![1393648447379,106070700788,17625499892,575781480]
    | 10 => ![1638928910693,107416151645,18818888315,514115583]
    | 12 => ![1399906775633,106133742489,17704647603,572732080]
    | 13 => ![1537567823882,108251286586,19445649143,508600110]
    | 15 => ![2730896787175,104904311012,15703720192,633079320]
    | 16 => ![3191919443633,239959994826,44504774033,294887578]
    | 17 => ![2124712006882,106355615180,17983133244,538202209]
    | 18 => ![2074241134882,106191856835,17777591517,545354065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 96426619, 96426635, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4114703, 4114702, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 102545338, 103125407, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3855880, 3831343, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104050784, 104050799, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3793055, 3793054, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 102624380, 103212199, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3852537, 3827672, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 104448855, 104448871, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3779205, 3779205, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170456466, 170456466, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 102699074, 103294217, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231772, 2231772, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3849377, 3824203, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104342122, 105098364, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3782919, 3756607, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 160229345, 85323352, 85323352, 85323352, 160229345, 79651568, 87579257, 101220702, 101220717, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2402194, 4676376, 4676376, 4676376, 2402194, 5021225, 4547609, 3911913, 3911912, 2550091, 2095033]⟩,
⟨0,239959214483,0,0,0,0,0,[250671239, 250671239, 250671239, 202924353, 202924353, 202924353, 194188977, 194188977, 146945235, 129133695, 218552434, 174490702, 170456466, 174490702, 202924353, 174490702, 174490702, 174490702, 202924353, 162891609, 98955226, 124087557, 131066369, 152726353, 182709506],[1445925, 1445925, 1445925, 1839373, 1839373, 1839373, 1944947, 1944947, 2623556, 3014949, 1710593, 2183015, 2231772, 2183015, 1839373, 2183015, 2183015, 2183015, 1839373, 2357831, 4007743, 3156326, 2972480, 2527221, 2083685]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 190056471, 190056471, 158878568, 92380359, 92380359, 92380359, 158878568, 92380359, 92380359, 92380359, 158878568, 86239468, 72621331, 103582788, 103582803, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1994891, 1994891, 2424703, 4304959, 4304959, 4304959, 2424703, 4304959, 4304959, 4304959, 2424703, 4621855, 5530186, 3811996, 3811995, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 188747286, 188747286, 156056443, 91744005, 91744005, 91744005, 129133695, 91744005, 91744005, 91744005, 115173298, 85645415, 71375936, 103369791, 103369807, 149399038, 180433176],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2010714, 2010714, 2471730, 4337120, 4337120, 4337120, 3014949, 4337120, 4337120, 4337120, 3406077, 4657209, 5629390, 3821006, 3821005, 2582667, 2111196]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 129133695, 146945235, 127738537, 98092151, 98092151, 98092151, 127738537, 98092151, 98092151, 98092151, 127738537, 91571574, 58879330, 104703000, 105494626, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 3014949, 2623556, 3054037, 4044251, 4044251, 4044251, 3054037, 4044251, 4044251, 4044251, 3054037, 4345835, 6863380, 3770363, 3742820, 2607790, 2123662]⟩]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 100459954043257648 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 100459954043257648 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 100459954043257648 ≤ 102797570196852974 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699740,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,274073388],
![101667768216,463872468396,70118596550,1050004433],
![6386292467792,0,0,883947806],
![0,0,0,0],
![38778190834782,966119815893,61816981912,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042059,496483570]
  | some i => match i.val with
    | 1 => ![379918035611,109993400193,10693793353,451680288]
    | 3 => ![375235374499,110156280132,10657332162,457173504]
    | 4 => ![375235374499,110156280132,10657332162,457173504]
    | 5 => ![1387025995705,106107375959,17541745991,579007475]
    | 7 => ![1516963990883,106904294380,18434749391,524877933]
    | 9 => ![1393648447379,106071111519,17625499966,575781480]
    | 10 => ![1638928910693,107416151645,18818888446,514115583]
    | 12 => ![1399906775633,106133742489,17704647603,572732080]
    | 13 => ![1537567823883,108251286586,19445649191,508600110]
    | 15 => ![2730896787175,104904311012,15703720192,633079320]
    | 16 => ![3300149803883,235386515653,43201716181,350388918]
    | 17 => ![2124712006883,106355615180,17983133243,538202209]
    | 18 => ![2074241061983,106191989329,17777591077,545354065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 96426619, 96426654, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4114703, 4114702, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388870, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388870, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 102545338, 103125426, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3855880, 3831343, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104050784, 104050818, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3793055, 3793054, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 102624380, 103212218, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3852537, 3827671, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 170456466, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 104448855, 104448890, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 2231772, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3779205, 3779204, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170499362, 170499362, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 102699074, 103294236, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231254, 2231254, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3849377, 3824202, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104342122, 105098383, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3782919, 3756607, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 160229345, 85323352, 85323352, 85323352, 160229345, 79651568, 87579257, 101220702, 101220736, 145020154, 175822885],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2402194, 4676376, 4676376, 4676376, 2402194, 5021225, 4547609, 3911913, 3911911, 2665858, 2166915]⟩,
⟨0,235385735310,0,0,0,0,0,[250671239, 202924353, 170456466, 202924353, 170456466, 250671239, 200240783, 200240783, 146945235, 146945235, 224604240, 170456466, 170456466, 170456466, 224604240, 170456466, 170456466, 170456466, 224604240, 159125545, 101625869, 125379337, 129716069, 146714813, 176982260],[1445925, 1839373, 2231772, 1839373, 2231772, 1445925, 1871806, 1871806, 2623556, 2623556, 1660724, 2231772, 2231772, 2231772, 1660724, 2231772, 2231772, 2231772, 1660724, 2420587, 3894774, 3120134, 3002151, 2628619, 2152903]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 190056471, 190056471, 158878568, 92380359, 92380359, 92380359, 158878568, 92380359, 92380359, 92380359, 158878568, 86239468, 72621331, 103582788, 103582822, 143215549, 174588293],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1994891, 1994891, 2424703, 4304959, 4304959, 4304959, 2424703, 4304959, 4304959, 4304959, 2424703, 4621855, 5530186, 3811996, 3811995, 2705513, 2181836]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 188747286, 188747286, 156056443, 91744005, 91744005, 91744005, 115173298, 91744005, 91744005, 91744005, 146945235, 85645415, 71375936, 103369791, 103369825, 143065298, 173054303],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2010714, 2010714, 2471730, 4337120, 4337120, 4337120, 3406077, 4337120, 4337120, 4337120, 2623556, 4657209, 5629390, 3821006, 3821004, 2708814, 2200375]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 129133695, 129133695, 127738537, 98092151, 98092151, 98092151, 127738537, 98092151, 98092151, 98092151, 127738537, 91571574, 58879330, 104703000, 105494645, 141557640, 173454060],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 3014949, 3014949, 3054037, 4044251, 4044251, 4044251, 3054037, 4044251, 4044251, 4044251, 3054037, 4345835, 6863380, 3770363, 3742820, 2741944, 2195544]⟩]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 98535793623012176 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 98535793623012176 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 98535793623012176 ≤ 100873409776607502 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![0,0,10150345559,61423794],
![0,28590424319,0,0],
![0,0,0,0],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4567090945,0,296321744],
![0,0,0,0],
![422310696950,285791677600,1476874707,2107913460],
![5790673600102,210697633800,62190096806,0],
![39488882833686,0,0,0],
![0,964993074948,69933961130,0],
![37615316822011,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663204,108760811619,19828042434,493833241]
  | some i => match i.val with
    | 1 => ![379918035611,109993440039,10693793054,451680239]
    | 3 => ![375235368612,110156301416,10657332241,457173444]
    | 4 => ![375235368612,110156301416,10657332241,457173444]
    | 5 => ![1387025992452,106107375957,17541746099,586958636]
    | 7 => ![1516963990883,106904296173,18434749379,524877933]
    | 9 => ![1393648447380,106071111517,17625499821,583103461]
    | 10 => ![1638928910694,107416151645,18818888358,514115583]
    | 12 => ![1399906775634,106133742489,17704647749,579460586]
    | 13 => ![1537567823883,108251291267,19445649020,508563966]
    | 15 => ![2730896787176,106074717981,15703720249,648098141]
    | 16 => ![3161827954014,241231562679,44867064474,350388918]
    | 17 => ![2124712006883,106355625348,17983133239,538202209]
    | 18 => ![2074241134883,106191856835,17777591490,545353626]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 87962293, 88015276, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4528250, 4525572, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 87977493, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4527482, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 87977493, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4527482, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94062907, 94714049, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4219922, 4187145, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 86100258, 86100258, 86100258, 100532331, 86100258, 86100258, 86100258, 100532331, 82731570, 54785345, 95613774, 95639441, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4630140, 4630140, 4630140, 3941031, 4630140, 4630140, 4630140, 3941031, 4830622, 7391534, 4149086, 4148001, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94141949, 94800840, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4215927, 4183474, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88262698, 88262698, 88262698, 107352111, 88262698, 88262698, 88262698, 107352111, 83841799, 57794893, 96037478, 96037512, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4513067, 4513067, 4513067, 3678194, 4513067, 4513067, 4513067, 3678194, 4764548, 6996247, 4131164, 4131162, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80834905, 80834905, 80834905, 93986972, 80834905, 80834905, 80834905, 93986972, 80621450, 51896898, 94216643, 94882859, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4943498, 4943498, 4943498, 4223760, 4943498, 4943498, 4943498, 4223760, 4956202, 7814673, 4212152, 4180004, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 91072592, 91072592, 91072592, 101684416, 91072592, 91072592, 91072592, 101684416, 85653246, 55293756, 95859691, 96687005, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4371054, 4371054, 4371054, 3892297, 4371054, 4371054, 4371054, 3892297, 4656743, 7318917, 4138684, 4103689, 2743922, 2196288]⟩,
⟨42118,106073873970,6291617117,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 142275237, 80167474, 80167474, 80167474, 150547053, 80167474, 80167474, 80167474, 129133695, 74838422, 84739768, 92809324, 92809359, 145020154, 175822885],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2726175, 4985515, 4985515, 4985515, 2563536, 4985515, 4985515, 4985515, 3014949, 5354383, 4711107, 4283279, 4283277, 2665858, 2166915]⟩,
⟨0,241230782336,0,0,0,0,0,[250671239, 202924353, 170456466, 202924353, 202924353, 250671239, 192506389, 170456466, 146945235, 170456466, 192506389, 170456466, 170456466, 170456466, 192506389, 170456466, 170456466, 170456466, 170456466, 159125545, 95373216, 115245972, 123030441, 146303031, 176700545],[1445925, 1839373, 2231772, 1839373, 1839373, 1445925, 1965282, 2231772, 2623556, 2231772, 1965282, 2231772, 2231772, 2231772, 1965282, 2231772, 2231772, 2231772, 2231772, 2420587, 4159262, 3404041, 3185943, 2637668, 2156308]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 179449120, 179449120, 134515111, 82351047, 82351047, 82351047, 134515111, 82351047, 82351047, 82351047, 134515111, 81426321, 69781842, 95171410, 95171445, 143215549, 174588293],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2123089, 2123089, 2896697, 4853268, 4853268, 4853268, 2896697, 4853268, 4853268, 4853268, 2896697, 4908301, 5757233, 4167799, 4167797, 2705513, 2181836]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 170456466, 178139935, 131692986, 81232027, 81232027, 81232027, 131692986, 81232027, 81232027, 81232027, 131692986, 80832269, 68536447, 94958414, 94958448, 143065298, 174485501],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2231772, 2138911, 2958711, 4919864, 4919864, 4919864, 2958711, 4919864, 4919864, 4919864, 2958711, 4943655, 5870348, 4176808, 4176807, 2708814, 2183078]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 129133695, 129133695, 103375080, 92786936, 92786936, 92786936, 103375080, 92786936, 92786936, 92786936, 103375080, 86758428, 56039841, 96220569, 97083268, 141557640, 173454060],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 3014949, 3014949, 3820782, 4284410, 4284410, 4284410, 3820782, 4284410, 4284410, 4284410, 3820782, 4590970, 7222177, 4123419, 4086927, 2741944, 2195544]⟩]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 96920605984062722 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 96920605984062722 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 96920605984062722 ≤ 99258222137658048 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![0,28590424319,10150345559,0],
![0,0,0,0],
![0,0,0,61423794],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4567090945,0,0],
![0,0,0,296321744],
![422310696950,285791677600,64305123703,1115658414],
![5790673600102,210697633800,0,985979032],
![41616449437086,0,0,0],
![0,948999138053,55857609798,0],
![38408058643611,0,18791106642,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663204,108760811619,19828041992,500109255]
  | some i => match i.val with
    | 1 => ![379918035611,109993440039,10693793054,451680239]
    | 3 => ![375235368612,110156301416,10657332417,457173630]
    | 4 => ![375235368612,110156301416,10657332417,457173630]
    | 5 => ![1387025992452,106106965227,17541746310,593234650]
    | 7 => ![1516963990883,106904296173,18434749590,524877933]
    | 9 => ![1393648447380,106070700787,17625499821,589379475]
    | 10 => ![1638928910694,107416151645,18818888630,514115583]
    | 12 => ![1399906775634,106133742489,17704647960,585736600]
    | 13 => ![1537567823883,108251291267,19445649020,514839980]
    | 15 => ![2730896787176,106074668175,15703720020,622121064]
    | 16 => ![3161827954014,241231562679,44867064590,350388918]
    | 17 => ![2124712006883,106355625348,17983133450,538202209]
    | 18 => ![2074241134883,106191856835,17777591345,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 87962293, 88676555, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4528250, 4492151, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88638772, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4494060, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88638772, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4494060, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94062907, 95375328, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4219922, 4159173, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 86100258, 86100258, 86100258, 100532331, 86100258, 86100258, 86100258, 100532331, 82731570, 54785345, 95613774, 96300720, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4630140, 4630140, 4630140, 3941031, 4630140, 4630140, 4630140, 3941031, 4830622, 7391534, 4149086, 4120029, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94141949, 95462119, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4215927, 4155502, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88262698, 88262698, 88262698, 107352111, 88262698, 88262698, 88262698, 107352111, 83841799, 57794893, 96698776, 96698791, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4513067, 4513067, 4513067, 3678194, 4513067, 4513067, 4513067, 3678194, 4764548, 6996247, 4103191, 4103190, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80834905, 80834905, 80834905, 93986972, 80834905, 80834905, 80834905, 93986972, 80621450, 51896898, 94216643, 95544138, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4943498, 4943498, 4943498, 4223760, 4943498, 4943498, 4943498, 4223760, 4956202, 7814673, 4212152, 4152032, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 91072592, 91072592, 91072592, 101684416, 91072592, 91072592, 91072592, 101684416, 85653246, 55293756, 95859691, 97348284, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4371054, 4371054, 4371054, 3892297, 4371054, 4371054, 4371054, 3892297, 4656743, 7318917, 4138684, 4075716, 2609290, 2124406]⟩,
⟨42118,106073873970,6291617117,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 142275237, 80167474, 80167474, 80167474, 150547053, 80167474, 80167474, 80167474, 129133695, 74838422, 84739768, 93470622, 93470637, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2726175, 4985515, 4985515, 4985515, 2563536, 4985515, 4985515, 4985515, 3014949, 5354383, 4711107, 4249856, 4249856, 2550091, 2095033]⟩,
⟨0,241230782336,0,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 250671239, 170456466, 170456466, 170456466, 170456466, 146945235, 192506389, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 192506389, 159125545, 95373216, 115245972, 123691720, 152636771, 182648220],[1839373, 1839373, 2231772, 2231772, 1445925, 2231772, 2231772, 2231772, 2231772, 2623556, 1965282, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 1965282, 2420587, 4159262, 3404041, 3167416, 2528714, 2084425]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 179449120, 179449120, 134515111, 82351047, 82351047, 82351047, 134515111, 82351047, 82351047, 82351047, 134515111, 81426321, 69781842, 95832708, 95832724, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2123089, 2123089, 2896697, 4853268, 4853268, 4853268, 2896697, 4853268, 4853268, 4853268, 2896697, 4908301, 5757233, 4139826, 4139825, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 178139935, 170456466, 131692986, 81232027, 81232027, 81232027, 129133695, 81232027, 81232027, 81232027, 131692986, 80832269, 68536447, 95619711, 95619727, 149399038, 180433176],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2138911, 2231772, 2958711, 4919864, 4919864, 4919864, 3014949, 4919864, 4919864, 4919864, 2958711, 4943655, 5870348, 4148835, 4148835, 2582667, 2111196]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 146945235, 115173298, 103375080, 92786936, 92786936, 92786936, 103375080, 92786936, 92786936, 92786936, 103375080, 86758428, 56039841, 96220569, 97744546, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 2623556, 3406077, 3820782, 4284410, 4284410, 4284410, 3820782, 4284410, 4284410, 4284410, 3820782, 4590970, 7222177, 4123419, 4058955, 2607790, 2123662]⟩]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 98872275876941285 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 98872275876941285 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 98872275876941285 ≤ 101209892030536611 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699739,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,0],
![0,0,0,274073388],
![101667768216,463872468396,0,1050004433],
![6386292467792,0,70118596551,883947806],
![40905757438182,0,0,0],
![0,950125878999,47699036406,0],
![38408058643611,0,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511625876,541645570]
  | some i => match i.val with
    | 1 => ![379918035610,109993400193,10693793184,451680288]
    | 3 => ![375235374499,110156280132,10657332589,457173504]
    | 4 => ![375235374499,110156280132,10657332589,457173504]
    | 5 => ![1387025995705,106106965228,17541745992,579007475]
    | 7 => ![1516963990882,106904294380,18434749392,524877933]
    | 9 => ![1393648447379,106070700788,17625499892,575781480]
    | 10 => ![1638928910693,107416151645,18818888315,514115583]
    | 12 => ![1399906775633,106133742489,17704647603,572732080]
    | 13 => ![1537567823882,108251286586,19445649143,508600110]
    | 15 => ![2255994908873,104904311012,15703720192,633079320]
    | 16 => ![2725837414882,206747541193,37784038192,294887578]
    | 17 => ![1722871811963,106355615180,17983133244,538202209]
    | 18 => ![1678489367303,106192069598,17777591517,545354065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 96426619, 96426635, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4114703, 4114702, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 102545338, 103125407, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3855880, 3831343, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104050784, 104050799, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3793055, 3793054, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 102624380, 103212199, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3852537, 3827672, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 104448855, 104448871, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3779205, 3779205, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170499362, 170499362, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 102699074, 103294217, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231254, 2231254, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3849377, 3824203, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104342122, 105098364, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3782919, 3756607, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 160229345, 85323352, 85323352, 85323352, 160229345, 79651568, 75860805, 101220702, 101220717, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2402194, 4676376, 4676376, 4676376, 2402194, 5021225, 5283615, 3911913, 3911912, 2573650, 2106722]⟩,
⟨0,206746760850,0,0,0,0,0,[202924353, 202924353, 202924353, 219577677, 219577677, 202924353, 168127582, 168127582, 146945235, 129133695, 192491039, 153683470, 153683470, 153683470, 192491039, 153683470, 153683470, 153683470, 170456466, 143467517, 87454412, 118524658, 124101876, 151338832, 181760256],[1839373, 1839373, 1839373, 1702145, 1702145, 1839373, 2270580, 2270580, 2623556, 3014949, 1965468, 2511272, 2511272, 2511272, 1965468, 2511272, 2511272, 2511272, 2231772, 2699976, 4553918, 3312182, 3155925, 2550342, 2095157]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 190056471, 190056471, 136409313, 92380359, 92380359, 92380359, 136409313, 92380359, 92380359, 92380359, 136409313, 86239468, 62705717, 103582788, 103582803, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1994891, 1994891, 2855073, 4304959, 4304959, 4304959, 2855073, 4304959, 4304959, 4304959, 2855073, 4621855, 6433907, 3811996, 3811995, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 188747286, 188747286, 133927631, 91744005, 91744005, 91744005, 129133695, 91744005, 91744005, 91744005, 115173298, 85645415, 61610559, 103369791, 103369807, 148220890, 179001978],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2010714, 2010714, 2909606, 4337120, 4337120, 4337120, 3014949, 4337120, 4337120, 4337120, 3406077, 4657209, 6548295, 3821006, 3821005, 2602299, 2128493]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 103936881, 129133695, 121918301, 94016559, 94016559, 94016559, 121918301, 94016559, 94016559, 94016559, 121918301, 87766903, 56310878, 103460650, 104130464, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 3797018, 3014949, 3217102, 4222265, 4222265, 4222265, 3217102, 4222265, 4222265, 4222265, 3217102, 4538125, 7187286, 3817163, 3790283, 2612953, 2126224]⟩]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 98507299053682514 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 98507299053682514 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 98507299053682514 ≤ 100782424500704572 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699739,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,0],
![0,0,0,274073388],
![101667768216,228068322920,0,1933952239],
![6386292467792,235804145477,70118596551,0],
![38778190834782,0,0,0],
![0,966119815893,61816981911,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1389879190313,106091371653,17014856042,577617875]
  | some i => match i.val with
    | 1 => ![379918035611,109993400193,10693793353,451680288]
    | 3 => ![375235374499,110156285612,10657332163,457173444]
    | 4 => ![375235374499,110156285612,10657332163,457173444]
    | 5 => ![1387025995705,106107375958,17541745992,579007475]
    | 7 => ![1516963990883,106904294380,18434749392,524877933]
    | 9 => ![1393648447379,106071111518,17625499966,575781480]
    | 10 => ![1638928910693,107416151645,18818888446,514115583]
    | 12 => ![1399906775633,106133742489,17704647603,572732080]
    | 13 => ![1537567823883,108251286586,19445649191,508600110]
    | 15 => ![2088655421883,104904311011,15703720192,633079320]
    | 16 => ![2561605826873,192919613492,35415877356,350388918]
    | 17 => ![1581276805432,106355615180,17983133244,538202209]
    | 18 => ![1539039783019,106191989328,17777591077,545354065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 96426619, 96426654, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4114703, 4114702, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388870, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388870, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 102545338, 103125426, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3855880, 3831343, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104050784, 104050818, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3793055, 3793054, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 102624380, 103212218, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3852537, 3827671, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 104448855, 104448890, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3779205, 3779204, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170456466, 170499362, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 102699074, 103294236, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231772, 2231254, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3849377, 3824202, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104342122, 105098383, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3782919, 3756607, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 156862434, 85323352, 85323352, 85323352, 156862434, 79651568, 71731617, 101220702, 101220736, 143108209, 174514858],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2458299, 4676376, 4676376, 4676376, 2458299, 5021225, 5601058, 3911913, 3911911, 2707871, 2182723]⟩,
⟨0,192918833149,0,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 206348131, 158944425, 158944425, 129133695, 170456466, 183307881, 146351703, 146351703, 146351703, 183307881, 146351703, 146351703, 146351703, 183307881, 136623121, 83401912, 116564479, 121647842, 144516177, 175478097],[1839373, 2231772, 1839373, 2231772, 2231772, 1811160, 2423605, 2423605, 3014949, 2231772, 2076453, 2636598, 2636598, 2636598, 2076453, 2636598, 2636598, 2636598, 2076453, 2850375, 4790727, 3367100, 3224680, 2676932, 2171082]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 185109493, 185109493, 128491905, 92380359, 92380359, 92380359, 128491905, 92380359, 92380359, 92380359, 128491905, 86239468, 59211789, 103582788, 103582822, 141597749, 173481500],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2054679, 2054679, 3032930, 4304959, 4304959, 4304959, 3032930, 4304959, 4304959, 4304959, 3032930, 4621855, 6825026, 3811996, 3811995, 2741062, 2195212]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 181707123, 181707123, 126130184, 91744005, 91744005, 91744005, 126130184, 91744005, 91744005, 91744005, 126130184, 85645415, 58169569, 103369791, 103369825, 141472010, 173054303],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2095799, 2095799, 3099098, 4337120, 4337120, 4337120, 3099098, 4337120, 4337120, 4337120, 3099098, 4657209, 6948014, 3821006, 3821004, 2743825, 2200375]⟩,
⟨45487,106090534699,10384871833,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 93426276, 93426276, 146945235, 146945235, 117789733, 89382596, 89382596, 89382596, 117789733, 89382596, 89382596, 89382596, 117789733, 83440978, 54488953, 102579392, 102579426, 141027961, 173091688],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4252098, 4252098, 2623556, 2623556, 3332772, 4456467, 4456467, 4456467, 3332772, 4456467, 4456467, 4456467, 3332772, 4788402, 7433868, 3854440, 3854438, 2753583, 2199923]⟩]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 95850578034398305 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 95850578034398305 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 95850578034398305 ≤ 98125703481420363 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699740,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,0],
![0,0,0,274073388],
![101667768216,463872468396,0,1050004433],
![6386292467792,0,70118596551,883947806],
![40905757438182,0,0,0],
![0,950125878999,67169889412,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1389879190313,106091451923,17014856041,577617875]
  | some i => match i.val with
    | 1 => ![379918035610,109993400193,10693793183,451680288]
    | 3 => ![375235374499,110156280132,10657332588,457173504]
    | 4 => ![375235374499,110156280132,10657332588,457173504]
    | 5 => ![1387025995705,106106965228,17541745991,579007475]
    | 7 => ![1516963990882,106904294380,18434749391,524877933]
    | 9 => ![1393648447379,106070700788,17625499891,575781480]
    | 10 => ![1638928910693,107416151645,18818888314,514115583]
    | 12 => ![1399906775633,106133742489,17704647603,572732080]
    | 13 => ![1537567823882,108251286586,19445649142,508600110]
    | 15 => ![2088655421882,104904311012,15703720191,633079320]
    | 16 => ![2561605826873,192919613492,35415877355,350388918]
    | 17 => ![1581276805432,106355615180,17983133243,538202209]
    | 18 => ![1539039774223,106192069598,17777591076,545354065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 96426619, 96426635, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4114703, 4114702, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 102545338, 103125407, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3855880, 3831343, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104050784, 104050799, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3793055, 3793054, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 102624380, 103212199, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3852537, 3827672, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 104448855, 104448871, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3779205, 3779205, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170456466, 170499362, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 102699074, 103294217, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231772, 2231254, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3849377, 3824203, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104342122, 105098364, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3782919, 3756607, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 156862434, 85323352, 85323352, 85323352, 156862434, 79651568, 71731617, 101220702, 101220717, 149441949, 180462533],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2458299, 4676376, 4676376, 4676376, 2458299, 5021225, 5601058, 3911913, 3911912, 2581952, 2110841]⟩,
⟨0,192918833149,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 158944425, 158944425, 146945235, 146945235, 183307881, 146351703, 146351703, 146351703, 183307881, 146351703, 146351703, 146351703, 183307881, 136623121, 83401912, 116564479, 121647823, 150849917, 181425772],[1839373, 1839373, 1839373, 2231772, 1839373, 1839373, 2423605, 2423605, 2623556, 2623556, 2076453, 2636598, 2636598, 2636598, 2076453, 2636598, 2636598, 2636598, 2076453, 2850375, 4790727, 3367100, 3224680, 2558490, 2099200]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 185109493, 185109493, 128491905, 92380359, 92380359, 92380359, 128491905, 92380359, 92380359, 92380359, 128491905, 86239468, 59211789, 103582788, 103582803, 147931489, 179429175],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2054679, 2054679, 3032930, 4304959, 4304959, 4304959, 3032930, 4304959, 4304959, 4304959, 3032930, 4621855, 6825026, 3811996, 3811995, 2607121, 2123330]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 170456466, 170456466, 126130184, 91744005, 91744005, 91744005, 126130184, 91744005, 91744005, 91744005, 115173298, 85645415, 58169569, 103369791, 103369791, 147805750, 179001978],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2231772, 2231772, 3099098, 4337120, 4337120, 4337120, 3099098, 4337120, 4337120, 4337120, 3406077, 4657209, 6948014, 3821006, 3821006, 2609217, 2128493]⟩,
⟨45487,106090534699,10384871833,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 93426276, 93426276, 169691605, 169691605, 117789733, 89382596, 89382596, 89382596, 117789733, 89382596, 89382596, 89382596, 115173298, 83440978, 54488953, 102579392, 102579407, 147361701, 179039363],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4252098, 4252098, 2244517, 2244517, 3332772, 4456467, 4456467, 4456467, 3332772, 4456467, 4456467, 4456467, 3406077, 4788402, 7433868, 3854440, 3854439, 2616616, 2128041]⟩]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 97774743959225408 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 97774743959225408 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 97774743959225408 ≤ 100049869406247466 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,61423794],
![0,0,10150345559,0],
![0,0,0,0],
![0,28590424319,0,0],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4567090945,0,296321744],
![422310696950,285791677600,63666971512,2107913460],
![5790673600102,210697633800,0,0],
![39488882833686,0,0,0],
![0,733416148710,49703956525,0],
![37615316822011,231576926238,20230004606,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559684,107006727334,18511626105,544545921]
  | some i => match i.val with
    | 1 => ![379918035611,109993503699,10693793054,451680239]
    | 3 => ![375235368612,110156301416,10657332241,457173444]
    | 4 => ![375235368612,110156301416,10657332241,457173444]
    | 5 => ![1387025992452,106107375957,17541746100,586958636]
    | 7 => ![1516963990883,106904296173,18434749380,524877933]
    | 9 => ![1393648447380,106071111517,17625499821,583103461]
    | 10 => ![1638928910694,107416151645,18818888358,514115583]
    | 12 => ![1399906775634,106133742489,17704647750,579460586]
    | 13 => ![1537567823883,108251291267,19445649020,508563966]
    | 15 => ![2255994908874,106074717981,15703720250,648098141]
    | 16 => ![2768288898504,144990123392,37272937050,350388918]
    | 17 => ![1722871811964,106355625348,17983133240,538202209]
    | 18 => ![1678489367304,106191856835,17777591491,545353626]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 87962293, 88015276, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4528250, 4525572, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 87977493, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4527482, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 87977493, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4527482, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94062907, 94714049, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4219922, 4187145, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 86100258, 86100258, 86100258, 100532331, 86100258, 86100258, 86100258, 100532331, 82731570, 54785345, 95613774, 95639441, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4630140, 4630140, 4630140, 3941031, 4630140, 4630140, 4630140, 3941031, 4830622, 7391534, 4149086, 4148001, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94141949, 94800840, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4215927, 4183474, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88262698, 88262698, 88262698, 107352111, 88262698, 88262698, 88262698, 107352111, 83841799, 57794893, 96037478, 96037512, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4513067, 4513067, 4513067, 3678194, 4513067, 4513067, 4513067, 3678194, 4764548, 6996247, 4131164, 4131162, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80834905, 80834905, 80834905, 93986972, 80834905, 80834905, 80834905, 93986972, 80621450, 51896898, 94216643, 94882859, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4943498, 4943498, 4943498, 4223760, 4943498, 4943498, 4943498, 4223760, 4956202, 7814673, 4212152, 4180004, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 91072592, 91072592, 91072592, 101684416, 91072592, 91072592, 91072592, 101684416, 85653246, 55293756, 95859691, 96687005, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4371054, 4371054, 4371054, 3892297, 4371054, 4371054, 4371054, 3892297, 4656743, 7318917, 4138684, 4103689, 2743922, 2196288]⟩,
⟨42118,106073873970,6291617117,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 141855914, 80167474, 80167474, 80167474, 141855914, 80167474, 80167474, 80167474, 141855914, 74838422, 73021316, 92809324, 92809359, 143606377, 174855671],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2735389, 4985515, 4985515, 4985515, 2735389, 4985515, 4985515, 4985515, 2735389, 5354383, 5498325, 4283279, 4283277, 2696924, 2178604]⟩,
⟨0,144989335403,0,0,0,0,0,[202924353, 202924353, 222997323, 202924353, 170456466, 202924353, 170501295, 170456466, 129133695, 115173298, 170501295, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 170501295, 137177199, 85662435, 110548904, 115160879, 145131470, 175899040],[1839373, 1839373, 1673966, 1839373, 2231772, 1839373, 2231230, 2231772, 3014949, 3406077, 2231230, 2623556, 2623556, 2623556, 2231772, 2623556, 2623556, 2623556, 2231230, 2838200, 4656196, 3566970, 3406509, 2663412, 2165994]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 161416796, 161416796, 112045857, 82351047, 82351047, 82351047, 112045857, 82351047, 82351047, 82351047, 112045857, 81426321, 59866228, 95171410, 95171445, 142019276, 173769881],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2382406, 2382406, 3514888, 4853268, 4853268, 4853268, 3514888, 4853268, 4853268, 4853268, 3514888, 4908301, 6749528, 4167799, 4167797, 2731800, 2191727]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 157841607, 157841607, 109564175, 81232027, 81232027, 81232027, 109564175, 81232027, 81232027, 81232027, 109564175, 80832269, 58771070, 94958414, 94958448, 141887150, 173679489],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2441982, 2441982, 3601231, 4919864, 4919864, 4919864, 3601231, 4919864, 4919864, 4919864, 3601231, 4943655, 6875869, 4176808, 4176807, 2734703, 2192819]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 140540586, 115173298, 97554844, 86800216, 86800216, 86800216, 97554844, 86800216, 86800216, 86800216, 97554844, 82953757, 53471389, 94978219, 95719106, 141247768, 173242066],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2764292, 3406077, 4066979, 4588483, 4588483, 4588483, 4066979, 4588483, 4588483, 4588483, 4066979, 4817399, 7579208, 4175971, 4144631, 2748753, 2198106]⟩]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 94968187165251647 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 94968187165251647 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 94968187165251647 ≤ 97243312612273705 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

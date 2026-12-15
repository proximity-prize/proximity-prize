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

section Prof_p_31_25_0_0_0
def p_31_25_0_0_0 : Profile := ⟨HS135, ML281, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_25_0_0_0_seedTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 0) i k = p_31_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = (443649221770982451317 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
theorem p_31_25_0_0_0_valid : p_31_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_0_0_0 W86 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_0_0_0

section Prof_p_31_25_25_0_0
def p_31_25_25_0_0 : Profile := ⟨HS136, ML282, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = (61542649290946616206 / 60715281375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ML225.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
theorem p_31_25_25_0_0_valid : p_31_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_25_0_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_25_0_0

section Prof_p_31_25_8_0_0
def p_31_25_8_0_0 : Profile := ⟨HS137, ML283, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = (185622835912482475118 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
theorem p_31_25_8_0_0_valid : p_31_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_8_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_8_0_0

section Prof_p_31_27_24_0_0
def p_31_27_24_0_0 : Profile := ⟨HS138, ML284, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = (2592189520416256696 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
theorem p_31_27_24_0_0_valid : p_31_27_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_24_0_0 W87 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_24_0_0

section Prof_p_31_27_3_0_0
def p_31_27_3_0_0 : Profile := ⟨HS139, ML287, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = (281465556696967981757 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ML289.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
theorem p_31_27_3_0_0_valid : p_31_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_3_0_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_3_0_0

section Prof_p_31_27_9_0_0
def p_31_27_9_0_0 : Profile := ⟨HS140, ML290, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = (7732882837725317588 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
theorem p_31_27_9_0_0_valid : p_31_27_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_9_0_0 W89 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_9_0_0

section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS141, ML293, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = (18427849268372945747 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
theorem p_31_31_0_0_0_valid : p_31_31_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_0_0_0 W90 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0

section Prof_p_31_31_11_0_0
def p_31_31_11_0_0 : Profile := ⟨HS142, ML296, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = (116126486984292378722 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
theorem p_31_31_11_0_0_valid : p_31_31_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_11_0_0 W91 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_11_0_0

section Prof_p_31_31_15_0_0
def p_31_31_15_0_0 : Profile := ⟨HS143, ML299, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = (114695301260461285394 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
theorem p_31_31_15_0_0_valid : p_31_31_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_15_0_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_15_0_0

section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS144, ML302, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = (18427849268372945747 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
theorem p_31_31_16_0_0_valid : p_31_31_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_16_0_0 W93 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0

section Prof_p_31_31_17_0_0
def p_31_31_17_0_0 : Profile := ⟨HS145, ML305, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = (18325524063808723247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
theorem p_31_31_17_0_0_valid : p_31_31_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_17_0_0 W94 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_17_0_0

section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile := ⟨HS146, ML306, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = (275154991665982176461 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ML308.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
theorem p_31_31_23_0_0_valid : p_31_31_23_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_23_0_0 W95 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_23_0_0

section Prof_p_31_31_27_0_0
def p_31_31_27_0_0 : Profile := ⟨HS147, ML309, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = (38707923933969231574 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
theorem p_31_31_27_0_0_valid : p_31_31_27_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_27_0_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_27_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_27_0_0

section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS148, ML312, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = (38467204012796155138 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS149, ML315, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (38230862026025533798 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_31_31_7_0_0
def p_31_31_7_0_0 : Profile := ⟨HS150, ML316, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ML317.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = (275154991665982176461 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ML318.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
theorem p_31_31_7_0_0_valid : p_31_31_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_7_0_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_7_0_0

section Prof_p_31_3_0_0_0
def p_31_3_0_0_0 : Profile := ⟨HS151, ML319, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = (11782643252380664641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
theorem p_31_3_0_0_0_valid : p_31_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_0_0_0 W99 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_0_0_0

section Prof_p_31_3_1_0_0
def p_31_3_1_0_0 : Profile := ⟨HS152, ML322, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = (11719299078126622141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
theorem p_31_3_1_0_0_valid : p_31_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_1_0_0 W100 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_1_0_0

section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS153, ML323, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = (178463131088154660331 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
theorem p_31_3_3_0_0_valid : p_31_3_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_3_0_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0

section Prof_p_31_8_0_0_0
def p_31_8_0_0_0 : Profile := ⟨HS154, ML326, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = (447028063730100589067 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
theorem p_31_8_0_0_0_valid : p_31_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_0_0_0 W102 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_0_0_0

section Prof_p_31_8_8_0_0
def p_31_8_8_0_0 : Profile := ⟨HS155, ML329, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = (187297818390195469868 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
theorem p_31_8_8_0_0_valid : p_31_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_8_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0

section Prof_p_31_9_1_0_0
def p_31_9_1_0_0 : Profile := ⟨HS156, ML330, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = (441336672147831022817 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
theorem p_31_9_1_0_0_valid : p_31_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_1_0_0 W102 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_1_0_0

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

section Prof_p_31_9_8_0_0
def p_31_9_8_0_0 : Profile := ⟨HS157, ML331, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_9_8_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 0) i k = p_31_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = (185849743264859125118 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
theorem p_31_9_8_0_0_valid : p_31_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_8_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_8_0_0

section Prof_p_31_9_9_0_0
def p_31_9_9_0_0 : Profile := ⟨HS158, ML332, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = (184858650569222798618 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
theorem p_31_9_9_0_0_valid : p_31_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_9_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_9_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS159, ML333, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML334.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = (7501004275972702270966 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML335.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W103 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_9_0_0_0_0
def p_9_0_0_0_0 : Profile := ⟨HS160, ML336, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = (45895500947602554769 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ML338.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
theorem p_9_0_0_0_0_valid : p_9_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_0_0_0_0 W104 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_0_0_0_0

section Prof_p_9_1_1_0_0
def p_9_1_1_0_0 : Profile := ⟨HS161, ML339, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = (45365455629574078519 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ML338.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
theorem p_9_1_1_0_0_valid : p_9_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_1_1_0_0 W105 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_1_1_0_0

section Prof_p_9_8_8_0_0
def p_9_8_8_0_0 : Profile := ⟨HS162, ML340, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = (157372914285796298 / 140970375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ML342.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
theorem p_9_8_8_0_0_valid : p_9_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_8_8_0_0 W106 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_8_8_0_0

section Prof_p_9_9_0_0_0
def p_9_9_0_0_0 : Profile := ⟨HS163, ML343, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ML344.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = (2818289303628767683697 / 2493624963375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
theorem p_9_9_0_0_0_valid : p_9_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_0_0_0 W107 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_0_0_0

section Prof_p_9_9_8_0_0
def p_9_9_8_0_0 : Profile := ⟨HS164, ML346, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = (156252187681094048 / 140970375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ML342.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
theorem p_9_9_8_0_0_valid : p_9_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_8_0_0 W108 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_8_0_0

section Prof_pk1_10_10_0_0
def pk1_10_10_0_0 : Profile := ⟨HS165, ML347, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ML348.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = (58463759004025747241 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
theorem pk1_10_10_0_0_valid : pk1_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_0_0 W109 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_0_0

section Prof_pk1_10_10_2_0
def pk1_10_10_2_0 : Profile := ⟨HS166, ML350, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = (879281095934242531079 / 912147701535 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
theorem pk1_10_10_2_0_valid : pk1_10_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_2_0 W110 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_2_0

section Prof_pk1_10_10_8_0
def pk1_10_10_8_0 : Profile := ⟨HS167, ML353, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ML354.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = (3235584187529744 / 3189375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
theorem pk1_10_10_8_0_valid : pk1_10_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_8_0 W111 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_8_0

section Prof_pk1_10_2_0_0
def pk1_10_2_0_0 : Profile := ⟨HS168, ML356, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = (12312795850315374391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
theorem pk1_10_2_0_0_valid : pk1_10_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_2_0_0 W112 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_2_0_0

section Prof_pk1_14_10_0_0
def pk1_14_10_0_0 : Profile := ⟨HS169, ML357, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = (57659743724731681241 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
theorem pk1_14_10_0_0_valid : pk1_14_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_0_0 W113 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_0_0

section Prof_pk1_14_10_10_0
def pk1_14_10_10_0 : Profile := ⟨HS170, ML358, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = (120767633280395451338 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
theorem pk1_14_10_10_0_valid : pk1_14_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_10_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_10_0

section Prof_pk1_14_14_0_0
def pk1_14_14_0_0 : Profile := ⟨HS171, ML359, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ML360.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = (57108445170418237241 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
theorem pk1_14_14_0_0_valid : pk1_14_14_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_0_0 W114 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_0_0

section Prof_pk1_14_14_10_0
def pk1_14_14_10_0 : Profile := ⟨HS172, ML362, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ML363.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = (119494291133804056682 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ML364.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
theorem pk1_14_14_10_0_valid : pk1_14_14_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_10_0 W115 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_10_0

section Prof_pk1_14_14_12_0
def pk1_14_14_12_0 : Profile := ⟨HS173, ML365, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ML366.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = (7885087805830357088 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ML367.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
theorem pk1_14_14_12_0_valid : pk1_14_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_12_0 W116 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_12_0

section Prof_pk1_14_14_8_0
def pk1_14_14_8_0 : Profile := ⟨HS174, ML368, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ML369.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = (7973607457230103088 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
theorem pk1_14_14_8_0_valid : pk1_14_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_8_0 W117 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_8_0

section Prof_pk1_14_2_2_0
def pk1_14_2_2_0 : Profile := ⟨HS175, ML371, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = (182779892469484072801 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
theorem pk1_14_2_2_0_valid : pk1_14_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_2_2_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_2_2_0

section Prof_pk1_18_18_0_0
def pk1_18_18_0_0 : Profile := ⟨HS176, ML372, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = (325076568797285803006 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
theorem pk1_18_18_0_0_valid : pk1_18_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_0_0 W118 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_0_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS177, ML373, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (4907187177630903611344 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_18_18_2_0
def pk1_18_18_2_0 : Profile := ⟨HS178, ML374, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ML375.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = (4907187177630903611344 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
theorem pk1_18_18_2_0_valid : pk1_18_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_2_0 W119 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_2_0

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

namespace p_31_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12233602841,0,228611133],
![0,0,0,0],
![445849082445,85725440422,3823791633,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1026524811],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730303],
![0,0,0,0],
![204810551498,388459621029,60514371695,1933467283],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1069606846963,68129611607,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828359820,105063777730,17717054116,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,132998823467,16635391246,402137103]
    | 3 => ![414342919659,122843779790,18933228754,437540780]
    | 4 => ![414342919659,132998823467,16635391246,437540780]
    | 5 => ![1380180865694,104768335561,17491781702,524693522]
    | 7 => ![1510947868519,105763286668,18249948440,477101402]
    | 9 => ![1354109285683,104968402831,20655888688,535643274]
    | 10 => ![1509746511832,105744241752,18235437666,477507738]
    | 12 => ![1289632445769,105585115377,20346444381,562722740]
    | 13 => ![1520035165734,105907372244,19207941938,474028096]
    | 15 => ![1956093151690,104768335561,17491781702,498330637]
    | 16 => ![2574096550375,134998971181,38066507642,274012940]
    | 17 => ![1644777436443,104768335561,17491781702,498330637]
    | 18 => ![1612869430078,105673852309,18181817816,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132976438390,16631610249,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 89934709, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 3509799, 3509799, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6429802, 10405782, 4698372, 4427678, 2831419, 2312176]⟩,
⟨67524,122823044342,18929074488,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92486845, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4298718, 2833689, 2312176]⟩,
⟨67524,132976438390,16631610249,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 89934709, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4427678, 2833689, 2312176]⟩,
⟨52162,104750536364,17487918068,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 90885875, 90885875, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3106863, 5749057, 5749057, 5749057, 3106863, 6160099, 8098266, 4379616, 4379616, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957467,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 148086823, 148086823, 113736775, 72344022, 72344022, 72344022, 134841962, 72344022, 72344022, 72344022, 134841962, 67683824, 53317536, 91727947, 91727947, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2604013, 2604013, 3455366, 5551166, 5551166, 5551166, 2888937, 5551166, 5551166, 5551166, 2888937, 5946600, 7599665, 4337065, 4337065, 2793991, 2291581]⟩,
⟨51492,104950571133,20651514034,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 124034295, 80229210, 80229210, 80229210, 124034295, 80229210, 80229210, 80229210, 124034295, 75061070, 49449007, 91044509, 94400149, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2647030, 2647030, 3157188, 4980246, 4980246, 4980246, 3157188, 4980246, 4980246, 4980246, 3157188, 5337905, 8209643, 4371600, 4202038, 2804245, 2296900]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 147989475, 147989475, 113662008, 72296465, 72296465, 72296465, 134759176, 72296465, 72296465, 72296465, 134759176, 67639331, 53287903, 91711830, 91711830, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2605634, 2605634, 3457967, 5554954, 5554954, 5554954, 2890756, 5554954, 5554954, 5554954, 2890756, 5950641, 7603896, 4337880, 4337880, 2794070, 2291621]⟩,
⟨51440,105567183498,20342112645,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 78897140, 78897140, 78897140, 119591226, 78897140, 78897140, 78897140, 119591226, 74112233, 47858641, 90097255, 94056459, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2761814, 2761814, 3281644, 5072432, 5072432, 5072432, 3281644, 5072432, 5072432, 5072432, 3281644, 5410346, 8485451, 4419465, 4219405, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759481,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 154513750, 154513750, 118672920, 75483734, 75483734, 75483734, 135468169, 75483734, 75483734, 75483734, 135468169, 70621285, 53541682, 92791960, 92791960, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2496938, 2496938, 3307367, 5308655, 5308655, 5308655, 2875180, 5308655, 5308655, 5308655, 2875180, 5688366, 7567656, 4283300, 4283300, 2793397, 2291272]⟩,
⟨49350,104750536364,17487930000,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 64297355, 90885875, 90885875, 140488309, 166554826],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3730312, 3730312, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 6269147, 4379616, 4379616, 2764889, 2296329]⟩,
⟨29424,134976261191,38059399510,0,0,0,0,[208582312, 208582312, 208582312, 208582312, 208582312, 202924353, 177379802, 177379802, 202924353, 202924353, 170456466, 137290473, 137290473, 137290473, 202924353, 137290473, 137290473, 137290473, 202924353, 128446608, 79540835, 108967810, 113737577, 142327365, 169004244],[1792392, 1792392, 1792392, 1792392, 1792392, 1839006, 2147669, 2147669, 1839006, 1839006, 2231326, 2835144, 2835144, 2835144, 1839006, 2835144, 2835144, 2835144, 1839006, 3033593, 5027885, 3621257, 3455338, 2724485, 2255521]⟩,
⟨50208,104750536364,17487922677,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 56618538, 90885875, 90885875, 139561895, 166554826],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3730312, 3730312, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 7146253, 4379616, 4379616, 2785242, 2296329]⟩,
⟨47855,105655906016,18177856242,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 147629753, 147629753, 113385727, 72120732, 72120732, 72120732, 135782908, 72120732, 72120732, 72120732, 135782908, 67474918, 55831499, 91652276, 91652276, 139466943, 167047331],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3545624, 3545624, 2611628, 2611628, 3467578, 5568949, 5568949, 5568949, 2868265, 5568949, 5568949, 5568949, 2868265, 5965571, 7247549, 4340889, 4340889, 2787328, 2288124]⟩,
⟨54277,105045930540,17713118990,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 144511775, 144511775, 110990991, 70597523, 70597523, 70597523, 131801717, 70597523, 70597523, 70597523, 131801717, 66049830, 52229301, 91136078, 91136078, 139032354, 166750013],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 3917147, 3917147, 2676494, 2676494, 3550879, 5690258, 5690258, 5690258, 2955731, 5690258, 5690258, 5690258, 2955731, 6094980, 7760714, 4366973, 4366973, 2796876, 2293077]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 102206537732369444 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 102206537732369444 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 102206537732369444 ≤ 104532193093480554 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12233602841,0,228611133],
![0,0,0,0],
![61478056742,59866293297,1966869221,125041716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1076524723],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11339725075,0,289307265],
![0,0,0,0],
![496111202867,360968355193,52933842422,2253530144],
![2829514127370,0,0,0],
![40167265003028,0,0,0],
![0,1143761157253,73050184956,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707541238,108135426896,16877331214,561414554]
  | some i => match i.val with
    | 1 => ![449053924003,132998823467,16635390961,402136946]
    | 3 => ![414342921106,122843779792,18933228432,437541396]
    | 4 => ![414342921106,132998823467,16635390961,437541396]
    | 5 => ![1380180869925,104768424490,17491781818,524693522]
    | 7 => ![1510947868519,105763286668,18249948556,477101402]
    | 9 => ![1354109258888,104968402831,20655888904,535643274]
    | 10 => ![1509746511832,105744241752,18235437865,477507738]
    | 12 => ![1289632427342,105585204305,20346444668,562722740]
    | 13 => ![1520035165734,105907372244,19207942162,474028096]
    | 15 => ![1680910772016,104768424490,17491781818,498331031]
    | 16 => ![2274653507211,125215263898,35729991153,332468804]
    | 17 => ![1448177618683,104768424490,17491781818,498331031]
    | 18 => ![1413982850953,104723227472,18119398753,510497109]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132976438390,16631609964,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75838149, 79452844, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 5284128, 5033974, 2942546, 2395757]⟩,
⟨67524,122823044344,18929074165,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 54858333, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 75229576, 82004980, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7379634, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5326244, 4872890, 2944815, 2395757]⟩,
⟨67524,132976438390,16631609964,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 75229576, 79452844, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5326244, 5033974, 2944815, 2395757]⟩,
⟨52162,104750625278,17487918184,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 99344049, 63773390, 63773390, 63773390, 99344049, 63773390, 63773390, 63773390, 99344049, 59665286, 47796436, 80404006, 80404010, 133716334, 161538071],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 3990498, 6322963, 6322963, 6322963, 3990498, 6322963, 6322963, 6322963, 3990498, 6771356, 8497238, 4968150, 4968149, 2913667, 2379910]⟩,
⟨53724,105745325847,18245957583,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 104168822, 66258193, 66258193, 66258193, 108355132, 66258193, 66258193, 66258193, 108355132, 61990025, 51021891, 81246078, 81246082, 134105471, 161823079],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 3788191, 6076059, 6076059, 6076059, 3642569, 6076059, 6076059, 6076059, 3642569, 6506129, 7951041, 4918045, 4918045, 2905118, 2375162]⟩,
⟨51492,104950571133,20651514250,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 74143381, 74143381, 74143381, 97547466, 74143381, 74143381, 74143381, 97547466, 69367271, 47153362, 83125625, 83918285, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5407865, 5407865, 5407865, 4066478, 5407865, 5407865, 5407865, 4066478, 5793730, 8619093, 4806210, 4759045, 2915372, 2380481]⟩,
⟨54930,105726284024,18231451964,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 104094055, 66210636, 66210636, 66210636, 108272346, 66210636, 66210636, 66210636, 108272346, 61945532, 50992258, 81229961, 81229966, 134101896, 161820633],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 3790792, 6080378, 6080378, 6080378, 3645449, 6080378, 6080378, 6080378, 3645449, 6510699, 7955712, 4919004, 4919004, 2905196, 2375202]⟩,
⟨51440,105567272412,20342112932,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 73129213, 73129213, 73129213, 93104397, 73129213, 73129213, 73129213, 93104397, 68418433, 45562996, 81995181, 83574595, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5488634, 5488634, 5488634, 4267513, 5488634, 5488634, 5488634, 4267513, 5879892, 8924853, 4873473, 4779495, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759705,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 108981339, 69397905, 69397905, 69397905, 108981339, 69397905, 69397905, 69397905, 108981339, 64927486, 51246037, 82310091, 82310096, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3620786, 5790948, 5790948, 5790948, 3620786, 5790948, 5790948, 5790948, 3620786, 6204427, 7915709, 4854735, 4854735, 2904524, 2374853]⟩,
⟨49350,104750625278,17487930116,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 130542878, 130542878, 100262302, 63773390, 63773390, 63773390, 120067201, 63773390, 63773390, 63773390, 120067201, 59665286, 55214144, 80404006, 80404010, 134611247, 161538071],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3730312, 3730312, 2983387, 2983387, 3951663, 6322963, 6322963, 6322963, 3268311, 6322963, 6322963, 6322963, 3268311, 6771356, 7328823, 4968150, 4968149, 2894006, 2379910]⟩,
⟨29424,125194143215,35723262574,0,0,0,0,[184318056, 184318056, 170456466, 184318056, 170456466, 170456466, 156745315, 146945235, 189299701, 189299701, 160981740, 123546985, 123546985, 123546985, 160981740, 123546985, 123546985, 123546985, 160981740, 115588434, 69859219, 99265127, 100660617, 136378108, 163377868],[2063832, 2063832, 2231326, 2063832, 2231326, 2231326, 2459759, 2623032, 2003637, 2003637, 2389179, 3170838, 3170838, 3170838, 2389179, 3170838, 3170838, 3170838, 2389179, 3393768, 5749057, 3993836, 3934818, 2855189, 2349258]⟩,
⟨50208,104750625278,17487922793,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 122329315, 122329315, 100262302, 63773390, 63773390, 63773390, 104029672, 63773390, 63773390, 63773390, 104029672, 59665286, 49473623, 80404006, 80404010, 133918679, 161538071],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3971501, 3971501, 3204946, 3204946, 3951663, 6322963, 6322963, 6322963, 3793032, 6322963, 6322963, 6322963, 3793032, 6771356, 8205380, 4968150, 4968149, 2909222, 2379910]⟩,
⟨47855,104705435602,18115447318,0,0,0,0,[114576823, 114576823, 114576823, 114576823, 114576823, 114576823, 97436901, 97436901, 119558468, 119558468, 101673325, 65830331, 65830331, 65830331, 101673325, 65830331, 65830331, 65830331, 101673325, 61589725, 48630185, 81101080, 81101085, 133816922, 161625673],[3426145, 3426145, 3426145, 3426145, 3426145, 3426145, 4071154, 4071154, 3282562, 3282562, 3891989, 6114912, 6114912, 6114912, 3891989, 6114912, 6114912, 6114912, 3891989, 6549389, 8351459, 4926673, 4926672, 2911457, 2378450]⟩,
⟨47901,108117080734,16873565979,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 115403567, 115403567, 97096292, 61759600, 61759600, 61759600, 98139970, 61759600, 61759600, 61759600, 98139970, 57781219, 47365444, 79721555, 79721559, 133664337, 160855620],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4227132, 4227132, 3398946, 3398946, 4085559, 6529796, 6529796, 6529796, 4041420, 6529796, 6529796, 6529796, 4041420, 6996609, 8578906, 5015378, 5015378, 2914809, 2391280]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 97947783832827335 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 97947783832827335 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 97947783832827335 ≤ 100227404363508799 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12233602841,0,228611133],
![0,0,0,0],
![61478056742,60760831774,1546235766,125041716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119710164],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,409718820639,59264072580,1863892968],
![4058943102066,0,0,0],
![40637604185448,0,0,0],
![0,1069094446708,71657466589,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828359820,105063777730,17717054045,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,132998823467,16635391068,402137711]
    | 3 => ![414342925010,122843779790,18933228576,442690520]
    | 4 => ![414342925010,132998823467,16635391068,437540783]
    | 5 => ![1380180869925,104768335561,17491781523,524693522]
    | 7 => ![1510947868519,105763286668,18249948288,477101402]
    | 9 => ![1354109258888,104968402831,20655888659,535643274]
    | 10 => ![1509746511832,105744241752,18235438083,477507738]
    | 12 => ![1289632427342,105585115377,20346444243,562722740]
    | 13 => ![1520035165734,105907372244,19207942381,474028096]
    | 15 => ![1956093151690,104768335561,17491781523,498330559]
    | 16 => ![2504272255352,132511820780,38950791625,274012940]
    | 17 => ![1514715428939,104768335561,17491781523,498330559]
    | 18 => ![1571844872327,105673852309,18181818129,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132976438390,16631610071,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81610458, 86016431, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7258091, 11067780, 4896364, 4634203, 2831419, 2312176]⟩,
⟨67524,122823044342,18929074309,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 53748584, 56909178, 66513043, 54424538, 36044806, 81100506, 88568567, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7538110, 7108846, 6052917, 7441581, 11334972, 4926707, 4496710, 2833689, 2312176]⟩,
⟨67524,132976438390,16631610071,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81100506, 86016431, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4926707, 4634203, 2833689, 2312176]⟩,
⟨52162,104750536364,17487917890,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4577607, 4577607, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957315,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 87809669, 87809669, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 3878111, 6209344, 6209344, 6209344, 3642569, 6209344, 6209344, 6209344, 3642569, 6651982, 7951041, 4535057, 4535057, 2793991, 2291581]⟩,
⟨51492,104950571133,20651514005,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 87716986, 90481871, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5517655, 5517655, 5517655, 4066478, 5517655, 5517655, 5517655, 4066478, 5910851, 8619093, 4539741, 4400030, 2804245, 2296900]⟩,
⟨54930,105726284024,18231452182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 87793553, 87793553, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 3881273, 6214229, 6214229, 6214229, 3645449, 6214229, 6214229, 6214229, 3645449, 6657114, 7955712, 4535872, 4535872, 2794070, 2291621]⟩,
⟨51440,105567183498,20342112507,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 86769732, 90138181, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5598424, 5598424, 5598424, 4267513, 5598424, 5598424, 5598424, 4267513, 5997014, 8924853, 4589381, 4417397, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759923,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 88873683, 88873683, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3691878, 5916134, 5916134, 5916134, 3620786, 5916134, 5916134, 5916134, 3620786, 6336898, 7915709, 4481292, 4481292, 2793397, 2291272]⟩,
⟨49350,104750536364,17487929822,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 86967597, 86967597, 140488309, 166554826],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 6504929, 4577607, 4577607, 2764889, 2296329]⟩,
⟨29424,132489514813,38943539846,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 172568235, 170456466, 202924353, 170456466, 176804659, 132724203, 132724203, 132724203, 170456466, 132724203, 132724203, 132724203, 176804659, 124174482, 75522923, 104614471, 110801446, 142119582, 168862092],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2205809, 2231326, 1839006, 2231326, 2154619, 2935464, 2935464, 2935464, 2231326, 2935464, 2935464, 2935464, 2154619, 3153261, 5305943, 3772689, 3557473, 2729050, 2257889]⟩,
⟨50208,104750536364,17487922499,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 104378338, 104378338, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 108614762, 62394813, 62394813, 62394813, 108614762, 58375513, 51114824, 86967597, 86967597, 139174856, 166554826],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3780903, 3780903, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3633537, 6464554, 6464554, 6464554, 3633537, 6920120, 7936392, 4577607, 4577607, 2793745, 2296329]⟩,
⟨47855,105655906016,18177856555,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 87733999, 87733999, 139344862, 166963811],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3643961, 3643961, 2943680, 2943680, 3892957, 6232278, 6232278, 6232278, 3496596, 6232278, 6232278, 6232278, 3496596, 6676078, 7714266, 4538881, 4538881, 2790010, 2289515]⟩,
⟨54277,105045930540,17713118919,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 87217800, 87217800, 139032354, 166750013],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 3917147, 3917147, 3162613, 3162613, 3994235, 6388724, 6388724, 6388724, 3748325, 6388724, 6388724, 6388724, 3748325, 6840449, 8125705, 4564965, 4564965, 2796876, 2293077]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 101037789293489015 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 101037789293489015 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 101037789293489015 ≤ 103363444654600125 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![162739958828,55818301660,2214774746,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158432145],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,361611640105,53701208176,2194758625],
![2802823421706,0,0,0],
![40193955708692,0,0,0],
![0,1144930530685,72160306692,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640266301,530344363]
  | some i => match i.val with
    | 1 => ![449053926596,133552984308,16509997962,402136946]
    | 3 => ![414342921996,123356777337,18817149680,437541495]
    | 4 => ![414342921996,133552984308,16509997962,437541495]
    | 5 => ![1066035403761,96854208497,16823242611,566251720]
    | 7 => ![1159060988087,96861310114,16829097255,519178177]
    | 9 => ![1046604164656,94996292533,17796694102,578179003]
    | 10 => ![1158657778299,96854208497,16823242611,519382583]
    | 12 => ![1003826429521,96203810832,17362629421,604436555]
    | 13 => ![1180055725981,97238104648,21040211814,508578566]
    | 15 => ![1661196158713,96854208497,16823242611,519382583]
    | 16 => ![2061666936221,127821004754,35582541088,277796215]
    | 17 => ![1380696968370,96854208497,16823242611,519382583]
    | 18 => ![1346749622378,97754648168,17446589270,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509210,16506237335,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75370193, 80441204, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 5316512, 4965936, 2942546, 2395757]⟩,
⟨67524,123335958554,18813014270,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 83003685, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5358629, 4813465, 2944815, 2395757]⟩,
⟨67524,133530509210,16506237335,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 80441204, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5358629, 4965936, 2944815, 2395757]⟩,
⟨52162,96837694904,16819487578,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 80789110, 80789115, 133415305, 160934816],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3053919, 3053919, 4304459, 6464554, 6464554, 6464554, 4304459, 6464554, 6464554, 6464554, 4304459, 6920120, 8978901, 4945235, 4945235, 2920281, 2389960]⟩,
⟨53724,96844795367,16825337091,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 80795613, 80795617, 133692131, 160941318],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 3052818, 3052818, 4042049, 6462583, 6462583, 6462583, 4014201, 6462583, 6462583, 6462583, 4014201, 6918049, 8535252, 4944848, 4944848, 2914199, 2389852]⟩,
⟨51492,94980080748,17792783908,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 81000514, 81870297, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 6137174, 6137174, 6137174, 4372119, 6137174, 6137174, 6137174, 4372119, 6575843, 9077882, 4932657, 4880903, 2921551, 2383687]⟩,
⟨54930,96837694904,16819486113,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 80789110, 80789115, 133690931, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 4015376, 6464554, 6464554, 6464554, 4015376, 6920120, 8537136, 4945235, 4945235, 2914225, 2389960]⟩,
⟨51440,96187402892,17358782388,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 80250510, 81388195, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6282989, 6282989, 6282989, 4521072, 6282989, 6282989, 6282989, 4521072, 6729357, 9298719, 4978772, 4909589, 2924348, 2385138]⟩,
⟨59598,97221528693,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 83340265, 85472770, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2738663, 2738663, 3953016, 5258018, 5258018, 5258018, 3953016, 5258018, 5258018, 5258018, 3953016, 5633847, 8440916, 4793438, 4666552, 2912826, 2379161]⟩,
⟨49350,96837694904,16819499511,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 80789110, 80789115, 135186386, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 6734903, 4945235, 4945235, 2881370, 2389960]⟩,
⟨29424,127799460784,35575836462,0,0,0,0,[200823016, 200823016, 200823016, 200823016, 200823016, 200823016, 149767404, 149767404, 202924353, 202924353, 160981740, 123876216, 123876216, 123876216, 160981740, 123876216, 123876216, 123876216, 160981740, 115896457, 69859219, 98797171, 101624479, 136378108, 163377868],[1864397, 1864397, 1864397, 1864397, 1864397, 1864397, 2576014, 2576014, 1839006, 1839006, 2389179, 3161616, 3161616, 3161616, 2389179, 3161616, 3161616, 3161616, 2389179, 3385140, 5749057, 4013626, 3894055, 2855189, 2349258]⟩,
⟨50208,96837694904,16819492187,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 80789110, 80789115, 134351676, 160934816],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3842561, 3842561, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3444248, 6464554, 6464554, 6464554, 3444248, 6920120, 7636067, 4945235, 4945235, 2899709, 2389960]⟩,
⟨47855,97737988304,17442747129,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 81481442, 81481446, 134250655, 161627147],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3941493, 3941493, 2953509, 2953509, 3907490, 6254727, 6254727, 6254727, 3525621, 6254727, 6254727, 6254727, 3525621, 6699663, 7761346, 4904041, 4904041, 2901928, 2378426]⟩,
⟨54277,104858438576,17636343650,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 81696553, 81696557, 133626316, 161495273],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2924963, 2924963, 4078656, 6189532, 6189532, 6189532, 4078656, 6189532, 6189532, 6189532, 4078656, 6631167, 8638623, 4891241, 4891241, 2915645, 2380623]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 96129066251719751 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 96129066251719751 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 96129066251719751 ≤ 98454721612830861 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248398382838,32681654457,0,309424410],
![0,0,0,0],
![605933059700,81816572788,4944630018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,908933020],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,258916660],
![0,0,0,0],
![204810551498,388565903187,59782623348,1966241743],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070321590491,68711537588,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![786147788529,92100901110,15664375157,603464391]
  | some i => match i.val with
    | 1 => ![449053924003,137290123529,15664375157,402136946]
    | 3 => ![414342916038,126816320332,18034339880,437540770]
    | 4 => ![414342916038,136985974871,15733196765,437540770]
    | 5 => ![763265975467,95792254241,15664375157,624071187]
    | 7 => ![831695892173,97712515347,16019016492,567054576]
    | 9 => ![749996635483,93694219172,15664375157,637522706]
    | 10 => ![822792695960,90007749521,17715802064,574050208]
    | 12 => ![725767125826,95129132142,16083741634,662084722]
    | 13 => ![850368143758,115439994904,17193198407,554735543]
    | 15 => ![1086316586195,89631274929,17167666940,507405469]
    | 16 => ![1459259371446,115256489701,27124463111,332468804]
    | 17 => ![880734381033,88229036084,16370943246,535108962]
    | 18 => ![860224475020,90302133668,16370943246,548365044]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137267041355,15660751896,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 138260331, 138260331, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 84937980, 89288382, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 7554012, 7554012, 2813837, 2813837, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4698372, 4460337, 2831419, 2312176]⟩,
⟨67524,126794939566,18030331632,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 154159801, 154159801, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 91920627, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2502835, 2502835, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4327329, 2833689, 2312176]⟩,
⟨67524,136962942104,15729562325,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 138722035, 138722035, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 89364820, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2803693, 2803693, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4456475, 2833689, 2312176]⟩,
⟨52162,95775913156,15660808375,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 111467888, 67543525, 67543525, 67543525, 111467888, 63192562, 44950949, 88365374, 89288382, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5762305, 5762305, 2813837, 2813837, 3717898, 5959341, 5959341, 5959341, 3534290, 5959341, 5959341, 5959341, 3534290, 6382619, 9051250, 4506977, 4460337, 2816167, 2312176]⟩,
⟨53724,97695862327,16015387921,0,0,0,0,[103713156, 103713156, 103713156, 103713156, 103713156, 103713156, 74428796, 74428796, 140639526, 140639526, 108016921, 68705820, 68705820, 68705820, 116183363, 68705820, 68705820, 68705820, 116183363, 64279985, 46638820, 89370704, 89682271, 138357888, 165997549],[3805721, 3805721, 3805721, 3805721, 3805721, 3805721, 5385135, 5385135, 2761567, 2761567, 3654334, 5853795, 5853795, 5853795, 3377103, 5853795, 5853795, 5853795, 3377103, 6270931, 8716593, 4456178, 4440434, 2811693, 2305613]⟩,
⟨51492,93678218900,15660811345,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 110553505, 67543525, 67543525, 67543525, 110553505, 63192562, 44623651, 88170429, 89288382, 138114767, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5845339, 5845339, 2813837, 2813837, 3717898, 5959341, 5959341, 5959341, 3566098, 5959341, 5959341, 5959341, 3566098, 6382619, 9118842, 4516828, 4460337, 2817035, 2312176]⟩,
⟨54930,89992348095,17711900575,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 152022814, 152022814, 115569839, 74266837, 74266837, 74266837, 115569839, 74266837, 74266837, 74266837, 115569839, 69482777, 46419213, 89239902, 91566837, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5433996, 5433996, 2538438, 2538438, 3394289, 5398033, 5398033, 5398033, 3394289, 5398033, 5398033, 5398033, 3394289, 5783241, 8758206, 4462787, 4345206, 2812276, 2301067]⟩,
⟨51440,95112898777,16080102349,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 141073751, 141073751, 108350425, 68917950, 68917950, 68917950, 108883860, 68917950, 68917950, 68917950, 108883860, 64478450, 44026014, 87814464, 89754159, 138042665, 166069437],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5996956, 5996956, 2752027, 2752027, 3642733, 5834532, 5834532, 5834532, 3624177, 5834532, 5834532, 5834532, 3624177, 6250547, 9242264, 4534815, 4436802, 2818619, 2304416]⟩,
⟨59598,115420462157,17189343233,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 148516802, 148516802, 114066995, 72554063, 72554063, 72554063, 117470044, 72554063, 72554063, 72554063, 117470044, 67880335, 47099379, 89645022, 90986398, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5292617, 5292617, 2596849, 2596849, 3443880, 5534439, 5534439, 5534439, 3341061, 5534439, 5534439, 5534439, 3341061, 5928755, 8629322, 4442316, 4374536, 2810473, 2300131]⟩,
⟨49350,89615934660,17163867889,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 91974580, 91974580, 148345519, 148345519, 113935442, 72470387, 72470387, 72470387, 133729147, 72470387, 72470387, 72470387, 133729147, 67802050, 52919211, 90958041, 90958041, 139115589, 166806957],[3405396, 3405396, 3405396, 3405396, 3405396, 3405396, 4324603, 4324603, 2599703, 2599703, 3448456, 5541103, 5541103, 5541103, 2913386, 5541103, 5541103, 5541103, 2913386, 5935864, 7656547, 4375969, 4375969, 2795047, 2292128]⟩,
⟨29424,115236986763,27119132451,0,0,0,0,[181970822, 181970822, 181970822, 170456466, 170456466, 181970822, 117673898, 117673898, 202924353, 202924353, 159428465, 105102620, 105102620, 105102620, 159428465, 105102620, 105102620, 105102620, 159428465, 98332206, 62118104, 98590479, 102016742, 140225393, 167566212],[2092194, 2092194, 2092194, 2231326, 2231326, 2092194, 3335351, 3335351, 1839006, 1839006, 2415057, 3755709, 3755709, 3755709, 2415057, 3755709, 3755709, 3755709, 2415057, 4033291, 6492975, 4022368, 3877465, 2770665, 2279479]⟩,
⟨50208,88213923600,16367266295,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 119562579, 69859219, 69859219, 69859219, 119562579, 65359085, 47848387, 90073145, 90073145, 138503817, 166388423],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5147804, 5147804, 2709696, 2709696, 3591256, 5749057, 5749057, 5749057, 3282447, 5749057, 5749057, 5749057, 3282447, 6160099, 8487394, 4420683, 4420683, 2808487, 2299101]⟩,
⟨47855,90286684422,16367275838,0,0,0,0,[107270669, 107270669, 107270669, 107270669, 107270669, 107270669, 76394674, 76394674, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 118149240, 69859219, 69859219, 69859219, 118149240, 65359085, 47342492, 89789826, 90073145, 138442783, 166346668],[3680292, 3680292, 3680292, 3680292, 3680292, 3680292, 5245614, 5245614, 2709696, 2709696, 3591256, 5749057, 5749057, 5749057, 3322036, 5749057, 5749057, 5749057, 3322036, 6160099, 8583255, 4434999, 4420683, 2809828, 2299797]⟩,
⟨47901,92085159664,15660806959,0,0,0,0,[98033267, 98033267, 98033267, 98033267, 98033267, 98033267, 71290095, 71290095, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 113044662, 67543525, 67543525, 67543525, 113044662, 63192562, 45515344, 88701539, 89288382, 138222346, 165603660],[4045933, 4045933, 4045933, 4045933, 4045933, 4045933, 5635101, 5635101, 2813837, 2813837, 3717898, 5959341, 5959341, 5959341, 3479442, 5959341, 5959341, 5959341, 3479442, 6382619, 8934694, 4489991, 4460337, 2814671, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 95387589087835856 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 95387589087835856 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 95387589087835856 ≤ 97667209618517320 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![162739958828,56690127191,2920096521,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1133906996],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964954,0,288691171],
![0,0,0,0],
![496111202867,411525236024,59264072580,1859472304],
![4027106634721,0,0,0],
![40669440652794,0,0,0],
![0,1069392642489,71273413045,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328742834,98570685992,15645583791,600254964]
  | some i => match i.val with
    | 1 => ![449053934375,137373169163,15645583750,402136946]
    | 3 => ![414342921106,126893197300,18016944506,437540901]
    | 4 => ![414342921106,137373169163,15645583750,437540901]
    | 5 => ![1066035403761,95982638759,16117920858,587897542]
    | 7 => ![1159060988087,96861310114,16829096893,519178177]
    | 9 => ![1046604164656,94996675656,17796694236,603185631]
    | 10 => ![1158657778299,96854076810,16823242761,519382056]
    | 12 => ![1003826429521,96203810832,17362629225,636840134]
    | 13 => ![1180055733071,115720409798,17133931625,508578566]
    | 15 => ![1379470460158,95982638759,16117920858,543907137]
    | 16 => ![1857972383191,119542813371,29532558417,313519335]
    | 17 => ![1128956791031,95982638759,16117920858,543907137]
    | 18 => ![1095846034118,95726781034,16610780813,564445002]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137350073498,15641963542,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 81142737, 86442987, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4924194, 4608822, 2831419, 2312176]⟩,
⟨67524,126871804046,18012939085,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80632784, 89076783, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4954537, 4471030, 2833689, 2312176]⟩,
⟨67524,137350073498,15641963542,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80632784, 86442987, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4954537, 4608822, 2833689, 2312176]⟩,
⟨52162,95966266747,16114280399,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 86146128, 86967597, 138473479, 166128270],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3053919, 3053919, 4304459, 6464554, 6464554, 6464554, 4304459, 6464554, 6464554, 6464554, 4304459, 6920120, 8978901, 4626486, 4577607, 2809154, 2303436]⟩,
⟨53724,96844795367,16825336729,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 132492066, 132492066, 98783586, 64725610, 64725610, 64725610, 98783586, 64725610, 64725610, 64725610, 98783586, 60556166, 47595822, 87512803, 87757478, 138750305, 166557054],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2940564, 2940564, 4014201, 6225162, 6225162, 6225162, 4014201, 6225162, 6225162, 6225162, 4014201, 6668601, 8535252, 4550058, 4537694, 2803072, 2296292]⟩,
⟨51492,94980463808,17792784042,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 67896796, 67896796, 67896796, 91034230, 67896796, 67896796, 67896796, 91034230, 63523074, 44821994, 85860655, 88832158, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 5927261, 5927261, 5927261, 4372119, 5927261, 5927261, 5927261, 4372119, 6348672, 9077882, 4643472, 4483391, 2810424, 2300106]⟩,
⟨54930,96837563238,16819486263,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 132452790, 132452790, 98755801, 64706423, 64706423, 64706423, 98755801, 64706423, 64706423, 64706423, 98755801, 60538215, 47585877, 87506879, 87750976, 138749105, 166556233],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2941427, 2941427, 4015376, 6227132, 6227132, 6227132, 4015376, 6227132, 6227132, 6227132, 4015376, 6670672, 8537136, 4550357, 4538023, 2803099, 2296305]⟩,
⟨51440,96187402892,17358782192,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 66474199, 66474199, 66474199, 88086434, 66474199, 66474199, 66474199, 88086434, 62192117, 43766851, 85232190, 88350055, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6056444, 6056444, 6056444, 4521072, 6056444, 6056444, 6056444, 4521072, 6485373, 9298719, 4680866, 4507751, 2813221, 2301557]⟩,
⟨59598,115700831499,17130086078,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 134537122, 134537122, 100230323, 65724670, 65724670, 65724670, 100230323, 65724670, 65724670, 65724670, 100230323, 61490870, 48113672, 87821245, 88096048, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2895635, 2895635, 3953016, 6124507, 6124507, 6124507, 3953016, 6124507, 6124507, 6124507, 3953016, 6560791, 8440916, 4534472, 4520586, 2801700, 2295580]⟩,
⟨49350,95966266747,16114292332,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 113971901, 62394813, 62394813, 62394813, 113971901, 58375513, 53032374, 86967597, 86967597, 139406200, 166128270],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3447187, 6464554, 6464554, 6464554, 3447187, 6920120, 7640387, 4577607, 4577607, 2788662, 2303436]⟩,
⟨29424,119522614145,29526836576,0,0,0,0,[180981510, 180981510, 180981510, 180981510, 180981510, 180981510, 135730900, 135730900, 202924353, 202924353, 146945235, 106359715, 106359715, 106359715, 146945235, 106359715, 106359715, 106359715, 146945235, 99508320, 64834950, 97780776, 101866814, 140830127, 167979932],[2104148, 2104148, 2104148, 2104148, 2104148, 2104148, 2869408, 2869408, 1839006, 1839006, 2623032, 3711980, 3711980, 3711980, 2623032, 3711980, 3711980, 3711980, 2623032, 3983551, 6213932, 4056611, 3883806, 2757379, 2272586]⟩,
⟨50208,95966266747,16114285009,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 127720972, 127720972, 96709117, 62394813, 62394813, 62394813, 96709117, 62394813, 62394813, 62394813, 96709117, 58375513, 46853281, 86967597, 86967597, 138660721, 166128270],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 3053919, 3053919, 4101934, 6464554, 6464554, 6464554, 4101934, 6464554, 6464554, 6464554, 4101934, 6920120, 8675955, 4577607, 4577607, 2805040, 2303436]⟩,
⟨47855,95710450585,16607074445,0,0,0,0,[106744247, 106744247, 106744247, 106744247, 106744247, 106744247, 83213128, 83213128, 131027441, 131027441, 94427463, 64010104, 64010104, 64010104, 94427463, 64010104, 64010104, 64010104, 94427463, 59886752, 46036578, 86584086, 87515001, 138562189, 166428358],[3698604, 3698604, 3698604, 3698604, 3698604, 3698604, 4801003, 4801003, 2972741, 2972741, 4200658, 6298650, 6298650, 6298650, 4200658, 6298650, 6298650, 6298650, 4200658, 6745812, 8830711, 4600427, 4549947, 2807205, 2298436]⟩,
⟨47901,98553893567,15642018646,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 124552189, 124552189, 91290897, 60846784, 60846784, 60723501, 91290897, 60846784, 60846784, 60846784, 91290897, 56927204, 44913866, 85915376, 86442987, 138426739, 165603660],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4990810, 4990810, 3142681, 3142681, 4359150, 6635081, 6635081, 6649301, 4359150, 6635081, 6635081, 6635081, 4359150, 7106526, 9058909, 4640216, 4608822, 2810181, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 96663583558699113 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 96663583558699113 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 96663583558699113 ≤ 98943204089380577 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10089947763,0,257153239],
![0,0,0,0],
![572023811706,99262048111,3318431014,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083488603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857533,0,268694467],
![0,0,0,0],
![291622393227,384404742293,61992862749,1797560790],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070564614440,67657217941,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640266033,530344506]
  | some i => match i.val with
    | 1 => ![449053924003,135211775345,16134654641,402136946]
    | 3 => ![414342918279,124892352699,18469686862,437540843]
    | 4 => ![414342918279,135211775345,16134654641,437803373]
    | 5 => ![1066035397987,97016228020,16793730616,577720473]
    | 7 => ![1159060983541,96861310114,16829097153,519178177]
    | 9 => ![1046604164656,97053557216,17796694091,590703644]
    | 10 => ![1158657774096,96854442199,16823242569,519381831]
    | 12 => ![1003826429521,97497807353,17362629379,619283726]
    | 13 => ![1180055738880,97238104648,21040211873,508578566]
    | 15 => ![1661196158713,96854442199,16823242569,519381831]
    | 16 => ![2150924209646,128697717398,34452152551,274012940]
    | 17 => ![1380696968370,96854442199,16823242569,519381831]
    | 18 => ![1346749737944,97754648878,17446588993,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135189030787,16130954986,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100233638, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90459382, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 3091305, 3091305, 3952876, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4698372, 4401166, 2831419, 2312176]⟩,
⟨67524,124871284471,18465607895,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 93052829, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4270119, 2833689, 2312176]⟩,
⟨67524,135189030787,16130954986,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100233638, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 55281999, 104303329, 57407626, 38340451, 84428028, 90459382, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3952876, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7319133, 3783512, 7044692, 10645157, 4728715, 4401166, 2833689, 2312176]⟩,
⟨52162,96999688108,16789980377,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 134927122, 134927122, 103629584, 65915178, 65915178, 65915178, 124099626, 65915178, 65915178, 65915178, 124099626, 61669108, 47596927, 89941372, 91191397, 138473479, 166335675],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 2887066, 2887066, 3809255, 6107208, 6107208, 6107208, 3155358, 6107208, 6107208, 6107208, 3155358, 6540233, 8535043, 4427342, 4364177, 2809154, 2299980]⟩,
⟨53724,96844795367,16825336989,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94785847, 94785847, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 91230677, 91230677, 138750305, 166374956],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4183272, 4183272, 2881854, 2881854, 3801549, 6096682, 6096682, 6096682, 3149245, 6096682, 6096682, 6096682, 3149245, 6527952, 8133011, 4362193, 4362193, 2803072, 2299326]⟩,
⟨51492,97037011240,17792783897,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 89655899, 92305357, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 2739241, 2739241, 3627183, 5808713, 5808713, 5808713, 2988980, 5808713, 5808713, 5808713, 2988980, 6223226, 8625862, 4441767, 4307889, 2810424, 2300106]⟩,
⟨54930,96837928568,16819486071,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 91224175, 91224175, 138749105, 166368453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4186985, 4186985, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8134734, 4362521, 4362521, 2803099, 2299434]⟩,
⟨51440,97481189211,17358782346,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 89027434, 91823255, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 2803217, 2803217, 3704982, 5937896, 5937896, 5937896, 3057029, 5937896, 5937896, 5937896, 3057029, 6359926, 8825800, 4473523, 4332249, 2813221, 2301557]⟩,
⟨59598,97221528693,21035731773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 91616489, 95907830, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2348629, 2348629, 3115853, 5020212, 5020212, 5020212, 2671955, 5020212, 5020212, 5020212, 2671955, 5364337, 8047603, 4342697, 4135821, 2801700, 2295580]⟩,
⟨49350,96837928568,16819499469,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 62276978, 91224175, 91224175, 140244560, 166368453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4186985, 4186985, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 6476657, 4362521, 4362521, 2770244, 2299434]⟩,
⟨29424,128676031010,34445631550,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177662160, 177662160, 202924353, 170456466, 194616130, 123788587, 123788587, 123788587, 202924353, 123788587, 123788587, 123788587, 202924353, 115814476, 74356455, 105879888, 110804052, 141701894, 168576337],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2144257, 2144257, 1839006, 2231326, 1939397, 3164070, 3164070, 3164070, 1839006, 3164070, 3164070, 3164070, 1839006, 3387436, 5390896, 3728671, 3557382, 2738227, 2262650]⟩,
⟨50208,96837928568,16819492145,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55358268, 91224175, 91224175, 139409850, 166368453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4186985, 4186985, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 7308457, 4362521, 4362521, 2788582, 2299434]⟩,
⟨47855,97737989013,17442746852,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 104739666, 104739666, 139306979, 139306979, 106993495, 68054846, 68054846, 68054846, 128128013, 68054846, 68054846, 68054846, 128128013, 63670945, 54520937, 91916506, 91916506, 139308829, 166939160],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3768334, 3768334, 2790842, 2790842, 3689934, 5912908, 5912908, 5912908, 3042517, 5912908, 5912908, 5912908, 3042517, 6333485, 7427815, 4327537, 4327537, 2790802, 2289926]⟩,
⟨54277,104858438576,17636343381,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 93909383, 93909383, 140606307, 140606307, 107991432, 68689600, 68689600, 68689600, 129323073, 68689600, 68689600, 68689600, 129323073, 64264809, 49345941, 90983120, 92131617, 138684490, 166512028],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4226837, 4226837, 2762296, 2762296, 3655220, 5855268, 5855268, 5855268, 3010186, 5855268, 5855268, 5855268, 3010186, 6272490, 8227494, 4374702, 4316668, 2804518, 2297042]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 98645276691304069 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 98645276691304069 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 98645276691304069 ≤ 100970932052415179 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84399759630,19841606592,0,403955327],
![0,0,0,0],
![325949087950,70104192400,2473257040,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052527915],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11873831923,0,293279273],
![0,0,0,0],
![563048075919,409041773274,59457889691,1834985458],
![4073946359808,0,0,0],
![40622600927706,0,0,0],
![0,1069841891213,71521071460,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![759598425424,92174482291,15650948002,623768067]
  | some i => match i.val with
    | 1 => ![449053924003,137349463748,15650948002,402136946]
    | 3 => ![414342916780,126871252733,18021910024,437540892]
    | 4 => ![414342916780,137061997518,15715994406,437540892]
    | 5 => ![763266007770,95854535596,15650948002,623767872]
    | 7 => ![828726001423,97462319087,16073628533,569388010]
    | 9 => ![749996659892,93756536447,15650948002,632692844]
    | 10 => ![822792593626,89393185535,17854488653,574050267]
    | 12 => ![725767212971,94679187605,16177702406,655441390]
    | 13 => ![850368040205,115439994904,17193198299,554735543]
    | 15 => ![1086316431930,89631274929,17167666832,507405469]
    | 16 => ![1368690970625,110237967317,27774525965,332468804]
    | 17 => ![880734342636,88229212716,16370943138,535108896]
    | 18 => ![861591423912,88613540533,16335854364,547481569]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137326371934,15647326922,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 81830877, 86167921, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 8089905, 8089905, 3372563, 3372563, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 4883249, 4625189, 2831419, 2312176]⟩,
⟨67524,126849863045,18017903795,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81320924, 88801274, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4913592, 4484951, 2833689, 2312176]⟩,
⟨67524,137038952402,15712362760,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81320924, 86240166, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4913592, 4620891, 2833689, 2312176]⟩,
⟨52162,95838184394,15647383401,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121590461, 121590461, 93386467, 59239383, 59399900, 59399900, 96938308, 59399900, 59399900, 59399900, 96938308, 55573524, 42835987, 85365889, 86167921, 138176053, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5736607, 5736607, 3225643, 3225643, 4253260, 6820480, 6801966, 6801966, 4092241, 6801966, 6801966, 6801966, 4092241, 7280752, 9507488, 4672911, 4625189, 2815688, 2312176]⟩,
⟨53724,97445706710,16069991091,0,0,0,0,[103342793, 103342793, 103342793, 103342793, 103342793, 103342793, 75422407, 75422407, 124426113, 124426113, 95564364, 60785186, 60785186, 60785186, 102345170, 60785186, 60785186, 60785186, 102345170, 56869573, 44450601, 86327586, 86637379, 138370849, 166073118],[3821384, 3821384, 3821384, 3821384, 3821384, 3821384, 5312899, 5312899, 3146212, 3146212, 4150347, 6642186, 6642186, 6642186, 3863575, 6642186, 6642186, 6642186, 3863575, 7113943, 9154580, 4615689, 4597256, 2811409, 2304354]⟩,
⟨51492,93740526053,15647386371,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 95842287, 59399900, 59399900, 59399900, 95842287, 55573524, 42508690, 85170945, 86167921, 138136566, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5834389, 5834389, 3225643, 3225643, 4253260, 6801966, 6801966, 6801966, 4138593, 6801966, 6801966, 6801966, 4138593, 7280752, 9580892, 4684511, 4625189, 2816556, 2312176]⟩,
⟨54930,89377883942,17850564635,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 86240418, 88615324, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5346815, 5346815, 2855291, 2855291, 3884302, 6043045, 6043045, 6043045, 3884302, 6043045, 6043045, 6043045, 3884302, 6471195, 9184803, 4620876, 4494347, 2811797, 2300818]⟩,
⟨51440,94663027331,16174047858,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 84814980, 86752970, 138064464, 166087846],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6016124, 6016124, 3126655, 3126655, 4230293, 6602844, 6602844, 6602844, 4230293, 6602844, 6602844, 6602844, 4230293, 7072871, 9720125, 4705691, 4590378, 2818140, 2304109]⟩,
⟨59598,115420462157,17189343125,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 86645538, 87880850, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5189190, 5189190, 2952758, 2952758, 3906380, 6253013, 6253013, 6253013, 3789446, 6253013, 6253013, 6253013, 3789446, 6697863, 9044339, 4596770, 4531460, 2809994, 2299883]⟩,
⟨49350,89615934660,17163867781,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 96698888, 96698888, 131765728, 131765728, 101201492, 64370769, 64370769, 64370769, 121191910, 64370769, 64370769, 64370769, 121191910, 60224183, 50804250, 87852493, 87852493, 139137387, 166821870],[3405396, 3405396, 3405396, 3405396, 3405396, 3405396, 4102366, 4102366, 2956521, 2956521, 3911944, 6261607, 6261607, 6261607, 3236807, 6261607, 6261607, 6261607, 3236807, 6706892, 7985349, 4532893, 4532893, 2794568, 2291880]⟩,
⟨29424,110219279609,27769089706,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170456466, 170456466, 120022472, 120022472, 202924353, 202924353, 146945235, 99133507, 99133507, 99133507, 146945235, 99133507, 99133507, 99133507, 146945235, 92747603, 57769211, 94260419, 99633198, 139977678, 167396742],[2228663, 2228663, 2228663, 2228663, 2231326, 2231326, 3269564, 3269564, 1839006, 1839006, 2623032, 3999402, 3999402, 3999402, 2623032, 3999402, 3999402, 3999402, 2623032, 4285542, 6998154, 4209099, 3978269, 2776107, 2282302]⟩,
⟨50208,88214100204,16367266187,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 86967597, 86967597, 138525615, 166403336],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5015610, 5015610, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3702197, 6529796, 6529796, 6529796, 3702197, 6996609, 8889657, 4577607, 4577607, 2808009, 2298853]⟩,
⟨47855,88598365589,16332192656,0,0,0,0,[107441143, 107441143, 107441143, 107441143, 107441143, 107441143, 78137031, 78137031, 126185317, 126185317, 96915506, 61644600, 61644600, 61644600, 105059794, 61644600, 61644600, 61644600, 105059794, 57673627, 45261251, 86810425, 86928625, 138468650, 166364364],[3674362, 3674362, 3674362, 3674362, 3674362, 3674362, 5125035, 5125035, 3096934, 3096934, 4093205, 6543060, 6543060, 6543060, 3757198, 6543060, 6543060, 6543060, 3757198, 7010457, 8987168, 4586959, 4579926, 2809260, 2299502]⟩,
⟨47901,92158728892,15647381985,0,0,0,0,[94713082, 94713082, 94713082, 94713082, 94713082, 94722542, 69712613, 69712613, 121590461, 121590461, 93386467, 59239383, 59399900, 59399900, 96635376, 59399900, 59399900, 59399900, 96635376, 55573524, 42745525, 85312008, 86167921, 138165139, 165603660],[4186349, 4186349, 4186349, 4186349, 4186349, 4185949, 5762370, 5762370, 3225643, 3225643, 4253260, 6820480, 6801966, 6801966, 4105052, 6801966, 6801966, 6801966, 4105052, 7280752, 9527776, 4676117, 4625189, 2815928, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 93797930301790748 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 93797930301790748 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 93797930301790748 ≤ 96077550832472212 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6250806593,0,277326057],
![0,0,0,0],
![334920521863,85506465420,1832837698,8680051],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1278618103],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12299489701,0,308051756],
![0,0,0,0],
![638476401635,406713472751,60726008891,1680366708],
![4114245850567,0,0,0],
![40582301436947,0,0,0],
![0,1070323756289,70822076754,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![813913927070,91783786938,15722242572,581036221]
  | some i => match i.val with
    | 1 => ![449053924003,137034383893,15722242553,402136946]
    | 3 => ![414342931664,126579577136,18087909338,437541027]
    | 4 => ![414342931664,136658338664,15807332604,437541027]
    | 5 => ![763266007770,95523839138,15722242572,620882490]
    | 7 => ![841189249811,98418458137,15864925386,560668309]
    | 9 => ![749996645107,93425649262,15722242572,632692844]
    | 10 => ![822792574239,88420289608,18074056822,574050339]
    | 12 => ![725767212971,93966836950,16326460636,655441390]
    | 13 => ![850368040205,115439994904,17193198082,554735543]
    | 15 => ![1071714253288,90667138198,17655244221,493753271]
    | 16 => ![1366923596273,110140026717,28293840457,332468804]
    | 17 => ![880734342636,88229346686,16370943121,535108930]
    | 18 => ![849861141984,88864410191,16636940993,555063175]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137011343263,15718609892,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 90454017, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 82422932, 86944272, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3691813, 3691813, 4401437, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4848021, 4578995, 2831419, 2312176]⟩,
⟨67524,126558234829,18083892388,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46319889, 36044806, 81912980, 89571744, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8777027, 11334972, 4878364, 4446019, 2833689, 2312176]⟩,
⟨67524,136635359120,15803686120,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81912980, 87038779, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4878364, 4574011, 2833689, 2312176]⟩,
⟨52162,95507541655,15718666389,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 42835987, 85957945, 86944272, 138176053, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3332593, 3332593, 4401437, 7028342, 7028342, 7028342, 3643739, 7028342, 7028342, 7028342, 3643739, 7526706, 9507488, 4637683, 4578995, 2815688, 2312176]⟩,
⟨53724,98401690440,15861321846,0,0,0,0,[104896984, 104896984, 104896984, 104896984, 104896984, 104896984, 89452577, 89452577, 118729576, 118729576, 91189203, 58002287, 58002287, 58002287, 109201885, 58002287, 58002287, 58002287, 109201885, 54265941, 44758019, 87102745, 87102745, 138407937, 165762133],[3762862, 3762862, 3762862, 3762862, 3762862, 3762862, 4452041, 4452041, 3305780, 3305780, 4364288, 6968156, 6968156, 6968156, 3613114, 6968156, 6968156, 6968156, 3613114, 7464230, 9091093, 4570778, 4570778, 2810594, 2309535]⟩,
⟨51492,93409692619,15718669360,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 42508690, 85763000, 86944272, 138136566, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3332593, 3332593, 4401437, 7028342, 7028342, 7028342, 3643739, 7028342, 7028342, 7028342, 3643739, 7526706, 9580892, 4649283, 4578995, 2816556, 2312176]⟩,
⟨54930,88405146056,18070097137,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 85882181, 85882181, 133550056, 133550056, 102571943, 65242457, 65242457, 65242457, 122833068, 65242457, 65242457, 65242457, 122833068, 61039719, 44304252, 86832473, 89556358, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4642191, 4642191, 2917320, 2917320, 3853985, 6172077, 6172077, 6172077, 3190836, 6172077, 6172077, 6172077, 3190836, 6612828, 9184803, 4585647, 4446796, 2811797, 2300818]⟩,
⟨51440,93950792394,16322781923,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121825893, 121825893, 93567303, 59514915, 59514915, 59514915, 112049733, 59514915, 59514915, 59514915, 112049733, 55681130, 41911053, 85407035, 87615358, 138064464, 166087846],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3219048, 3219048, 4244122, 6788700, 6788700, 6788700, 3514051, 6788700, 6788700, 6788700, 3514051, 7266903, 9720125, 4670463, 4544876, 2818140, 2304109]⟩,
⟨59598,115420462157,17189342908,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 127640607, 127640607, 98033242, 62355545, 62355545, 62355545, 117397833, 62355545, 62355545, 62355545, 117397833, 58338775, 44984417, 87237593, 88578016, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 3056170, 3056170, 4045934, 6468587, 6468587, 6468587, 3343084, 6468587, 6468587, 6468587, 3343084, 6924848, 9044339, 4563964, 4496232, 2809994, 2299883]⟩,
⟨49350,90651629658,17651365966,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 130740352, 130740352, 100413975, 63869847, 63869847, 63869847, 120248834, 63869847, 63869847, 63869847, 120248834, 59755530, 50444074, 89091196, 89091196, 139093934, 166792142],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 3910228, 3910228, 2979049, 2979049, 3945249, 6313056, 6313056, 6313056, 3263224, 6313056, 6313056, 6313056, 3263224, 6760947, 8042124, 4470301, 4470301, 2795523, 2292375]⟩,
⟨29424,110121354919,28288319838,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 202111893, 202111893, 155230261, 98736600, 98736600, 98736600, 170456466, 98736600, 98736600, 98736600, 180975124, 92376264, 57725615, 94826508, 100907151, 139972418, 167393144],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2657871, 2657871, 1848823, 1848823, 2485000, 4016188, 4016188, 4016188, 2231326, 4016188, 4016188, 4016188, 2104226, 4304306, 7003765, 4181552, 3924392, 2776223, 2282362]⟩,
⟨50208,88214234151,16367266170,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 122124315, 122124315, 93796502, 59660701, 59660701, 59660701, 112324207, 59660701, 59660701, 59660701, 112324207, 55817525, 45733426, 87664763, 87664763, 138525615, 166324151],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 4968150, 4968150, 3210689, 3210689, 4232541, 6771885, 6771885, 6771885, 3504503, 6771885, 6771885, 6771885, 3504503, 7249348, 8889657, 4542379, 4542379, 2808009, 2300172]⟩,
⟨47855,88849194495,16633230376,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 123908823, 123908823, 95167079, 60532477, 60532477, 60532477, 113965514, 60532477, 60532477, 60532477, 113965514, 56633143, 44971914, 87230146, 87960199, 138433743, 166340483],[3725246, 3725246, 3725246, 3725246, 3725246, 3725246, 4405443, 4405443, 3160702, 3160702, 4167149, 6671333, 6671333, 6671333, 3447410, 6671333, 6671333, 6671333, 3447410, 7144373, 9046921, 4564341, 4527451, 2810027, 2299900]⟩,
⟨47901,91768097006,15718664974,0,0,0,0,[101495731, 101495731, 101495731, 101495731, 101495731, 101495731, 86552104, 86552104, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 44085254, 86702033, 86944272, 138326771, 165603660],[3899500, 3899500, 3899500, 3899500, 3899500, 3899500, 4602330, 4602330, 3332593, 3332593, 4401437, 7028342, 7028342, 7028342, 3643739, 7028342, 7028342, 7028342, 3643739, 7526706, 9230030, 4593409, 4578995, 2812377, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 93362683319899357 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 93362683319899357 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 93362683319899357 ≤ 95642303850580821 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10401639740,0,257153239],
![0,0,0,0],
![572023811706,98950356134,3318431014,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083488603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857533,0,268694467],
![0,0,0,0],
![291622393227,334626639931,58464601988,1975773686],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145406875524,66611722206,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640266348,530344363]
  | some i => match i.val with
    | 1 => ![449053924003,134960408486,16191532693,402137230]
    | 3 => ![414342918279,124659657473,18522339823,437540843]
    | 4 => ![414342918279,134960408486,16191532693,438449825]
    | 5 => ![1066035397987,96854502130,16823242828,566251720]
    | 7 => ![1159060988969,96861310114,16829097302,519178177]
    | 9 => ![1046604164656,96741484108,17796694091,578179003]
    | 10 => ![1158657774096,96854502130,16823242828,519382217]
    | 12 => ![1003826429521,97186115376,17362629158,604436555]
    | 13 => ![1180055715947,97238140498,21040212069,508578566]
    | 15 => ![1661196158713,96854502130,16823242828,519382217]
    | 16 => ![2150924209646,128697717398,34452152551,274012940]
    | 17 => ![1380696968370,96854502130,16823242828,519382217]
    | 18 => ![1346749737944,97754652435,17446589317,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134937704761,16187823799,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100526708, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86603843, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 3091305, 3091305, 3940481, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4934591, 4599251, 2942546, 2395757]⟩,
⟨67524,124638627045,18518252302,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 89192597, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4465177, 2944815, 2395757]⟩,
⟨67524,134937704761,16187823799,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100526708, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 52798021, 38340451, 80359434, 86603843, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3940481, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7673853, 10645157, 4971234, 4599251, 2944815, 2395757]⟩,
⟨52162,96837988489,16819487795,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86939010, 87305463, 133415305, 161288526],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8535043, 4579308, 4560535, 2920281, 2384067]⟩,
⟨53724,96844795367,16825337138,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94698049, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 87311961, 87311966, 133692131, 161295028],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4186985, 4143080, 2881854, 2881854, 3801549, 6096682, 6096682, 6096682, 3149245, 6096682, 6096682, 6096682, 3149245, 6527952, 8133011, 4560207, 4560206, 2914199, 2383959]⟩,
⟨51492,96724988826,17792783897,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 86598328, 88386645, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 2739241, 2739241, 3627183, 5808713, 5808713, 5808713, 2988980, 5808713, 5808713, 5808713, 2988980, 6223226, 8625862, 4599579, 4505902, 2921551, 2383687]⟩,
⟨54930,96837988489,16819486330,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 87305459, 87305463, 133690931, 161288526],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8134734, 4560535, 4560535, 2914225, 2384067]⟩,
⟨51440,97169547867,17358782125,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 85848324, 87904543, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 2803217, 2803217, 3704982, 5937896, 5937896, 5937896, 3057029, 5937896, 5937896, 5937896, 3057029, 6359926, 8825800, 4644206, 4530263, 2924348, 2385138]⟩,
⟨59598,97221564537,21035731969,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 88206148, 91989119, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2348629, 2348629, 3115853, 5020212, 5020212, 5020212, 2671955, 5020212, 5020212, 5020212, 2671955, 5364337, 8047603, 4515023, 4323868, 2912826, 2379161]⟩,
⟨49350,96837988489,16819499728,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 62276978, 87305459, 87305463, 135186386, 161288526],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4027052, 4027052, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 6476657, 4560535, 4560535, 2881370, 2384067]⟩,
⟨29424,128676031010,34445631550,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177662160, 177662160, 202924353, 202924353, 194616130, 123788587, 123788587, 123788587, 202924353, 123788587, 123788587, 123788587, 170456466, 115814476, 74356455, 105959893, 106885340, 136643720, 163559582],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2144257, 2144257, 1839006, 1839006, 1939397, 3164070, 3164070, 3164070, 1839006, 3164070, 3164070, 3164070, 2231326, 3387436, 5390896, 3725888, 3693696, 2849353, 2346231]⟩,
⟨50208,96837988489,16819492404,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55358268, 87305459, 87305463, 134351676, 161288526],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4027052, 4027052, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 7308457, 4560535, 4560535, 2899709, 2384067]⟩,
⟨47855,97737992570,17442747176,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 106538615, 106538615, 139306979, 139306979, 106993495, 68054846, 68054846, 68054846, 128128013, 68054846, 68054846, 68054846, 128128013, 63670945, 54520937, 87997790, 87997795, 134250655, 161922405],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3705757, 3705757, 2790842, 2790842, 3689934, 5912908, 5912908, 5912908, 3042517, 5912908, 5912908, 5912908, 3042517, 6333485, 7427815, 4525551, 4525551, 2901928, 2373507]⟩,
⟨54277,104858438576,17636343697,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 93909383, 93909383, 140606307, 140606307, 107991432, 68689600, 68689600, 68689600, 129323073, 68689600, 68689600, 68689600, 129323073, 64264809, 49345941, 88182223, 88212906, 133626316, 161495273],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4226837, 4226837, 2762296, 2762296, 3655220, 5855268, 5855268, 5855268, 3010186, 5855268, 5855268, 5855268, 3010186, 6272490, 8227494, 4516232, 4514682, 2915645, 2380623]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 96805205952603991 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 96805205952603991 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 96805205952603991 ≤ 99130861313715101 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11143964673,0,257153239],
![0,0,0,0],
![572023811706,99079856732,4023752789,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1058963455],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857533,0,278609357],
![0,0,0,0],
![291622393227,334497139333,58006396493,1990383944],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145406875524,67093559223,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328734372,99573639571,15462579235,609549906]
  | some i => match i.val with
    | 1 => ![449053924003,138181938579,15462579055,402137230]
    | 3 => ![414342918279,127641890994,17847533475,437540843]
    | 4 => ![414342918279,138181938579,15462579055,437540843]
    | 5 => ![1066035397987,95982726914,16117920912,566251720]
    | 7 => ![1159060988969,96861310114,16829097036,519178177]
    | 9 => ![1046604164656,95999159175,17796694379,578179003]
    | 10 => ![1158657774096,96854076810,16823242516,519381792]
    | 12 => ![1003826429521,96443790443,17362629118,604436555]
    | 13 => ![1180055715947,115720409798,17133931948,508578566]
    | 15 => ![1379470460158,95982726914,16117920912,543907084]
    | 16 => ![1852293875395,119312046676,29604470708,314515200]
    | 17 => ![1128956791031,95982726914,16117920912,543907084]
    | 18 => ![1093750102418,95967694462,16664579917,552151748]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138158711535,15458988575,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100404944, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86068681, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 3091305, 3091305, 3945631, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4934591, 4631094, 2942546, 2395757]⟩,
⟨67524,127620376120,17843555573,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 55906759, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 88717575, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3783512, 7044692, 7044692, 7237863, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4489180, 2944815, 2395757]⟩,
⟨67524,138158711535,15458988575,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100404944, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 86068681, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3945631, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4631094, 2944815, 2395757]⟩,
⟨52162,95966354888,16114280453,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86796544, 86796549, 133415305, 161314772],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8535043, 4587785, 4587785, 2920281, 2383630]⟩,
⟨53724,96844795367,16825336872,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 139896206, 139896206, 107446045, 68342698, 68342698, 68342698, 128669955, 68342698, 68342698, 68342698, 128669955, 63940254, 49891467, 87586425, 87586430, 133692131, 161540299],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 2777897, 2777897, 3674192, 5886769, 5886769, 5886769, 3027336, 5886769, 5886769, 5886769, 3027336, 6305824, 8133011, 4546338, 4546338, 2914199, 2379873]⟩,
⟨51492,95982784479,17792784185,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 146387560, 146387560, 112431673, 71513884, 71513884, 71513884, 133695523, 71513884, 71513884, 71513884, 133695523, 66907161, 47117639, 86598328, 88661110, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 2635284, 2635284, 3500765, 5617279, 5617279, 5617279, 2914124, 5617279, 5617279, 5617279, 2914124, 6017128, 8625862, 4599579, 4492034, 2921551, 2383687]⟩,
⟨54930,96837563238,16819486018,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 139856930, 139856930, 107415879, 68323510, 68323510, 68323510, 128633831, 68323510, 68323510, 68323510, 128633831, 63922302, 49881522, 87579923, 87579927, 133690931, 161539478],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 2778760, 2778760, 3675241, 5888512, 5888512, 5888512, 3028348, 5888512, 5888512, 5888512, 3028348, 6307668, 8134734, 4546666, 4546666, 2914225, 2379886]⟩,
⟨51440,96427343520,17358782085,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 143475533, 143475533, 110195116, 70091287, 70091287, 70091287, 130162162, 70091287, 70091287, 70091287, 130162162, 65576204, 46062496, 85848324, 88179007, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 2699260, 2699260, 3578564, 5730575, 5730575, 5730575, 2991751, 5730575, 5730575, 5730575, 2991751, 6137989, 8825800, 4644206, 4516394, 2924348, 2385138]⟩,
⟨59598,115700831499,17130086401,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 141941262, 141941262, 109016732, 69341758, 69341758, 69341758, 130550902, 69341758, 69341758, 69341758, 130550902, 64874957, 50409317, 87924996, 87925000, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2732968, 2732968, 3619555, 5796046, 5796046, 5796046, 2983211, 5796046, 5796046, 5796046, 2983211, 6209823, 8047603, 4529230, 4529230, 2912826, 2379161]⟩,
⟨49350,95966354888,16114292386,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 96908524, 96908524, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55328019, 86796544, 86796549, 134348026, 161314772],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4093500, 4093500, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 7312562, 4587785, 4587785, 2899789, 2383630]⟩,
⟨29424,119291884937,29598737185,0,0,0,0,[180428395, 180428395, 180428395, 180428395, 180428395, 180428395, 152995884, 152995884, 202924353, 202924353, 173272262, 110212488, 110212488, 110212488, 200243942, 110212488, 110212488, 110212488, 200243942, 103112910, 66990535, 100724139, 101775636, 135755055, 162951616],[2110832, 2110832, 2110832, 2110832, 2110832, 2110832, 2522226, 2522226, 1839006, 1839006, 2197302, 3577960, 3577960, 3577960, 1871394, 3577960, 3577960, 3577960, 1871394, 3831106, 6009556, 3932132, 3887662, 2868877, 2356360]⟩,
⟨50208,95966354888,16114285063,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 93249639, 93249639, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49148926, 86796544, 86796549, 133602547, 161314772],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4260174, 4260174, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8261615, 4587785, 4587785, 2916167, 2383630]⟩,
⟨47855,95951324878,16660864810,0,0,0,0,[106540079, 106540079, 106540079, 106540079, 106540079, 106540079, 90341620, 90341620, 138792503, 138792503, 106598356, 67803511, 67803511, 67803511, 127654821, 67803511, 67803511, 67803511, 127654821, 63435801, 48280524, 86967597, 87403706, 133497778, 161407336],[3705706, 3705706, 3705706, 3705706, 3705706, 3705706, 4407117, 4407117, 2802145, 2802145, 3703679, 5935732, 5935732, 5935732, 3055772, 5935732, 5935732, 5935732, 3055772, 6357636, 8412018, 4577607, 4555571, 2918469, 2382088]⟩,
⟨47901,99556684222,15459043818,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 86755117, 86755117, 130728598, 130728598, 100404944, 63864096, 63864096, 63864096, 120238020, 63864096, 63864096, 63864096, 120238020, 59750151, 47209511, 86068677, 86068681, 133368565, 160586905],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4590250, 4590250, 2979307, 2979307, 3945631, 6313647, 6313647, 6313647, 3263526, 6313647, 6313647, 6313647, 3263526, 6761568, 8608454, 4631094, 4631094, 2921307, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 95544558317091340 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 95544558317091340 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 95544558317091340 ≤ 97824178847772804 := by decide +kernel
end p_31_31_17_0_0_v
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

namespace p_31_31_23_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6250806593,0,277326057],
![0,0,0,0],
![677020318912,116566032369,2473262076,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1203895442],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7805497523,193816337,270292723],
![0,0,0,0],
![389446978920,329767156276,59254959793,1833774849],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145586403411,66918386580,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![811269532654,91654437193,15745862891,584869894]
  | some i => match i.val with
    | 1 => ![449053924003,136929996883,15745862853,402136946]
    | 3 => ![414342916038,126482944038,18109774819,437540870]
    | 4 => ![414342916038,136524605139,15837593057,437540870]
    | 5 => ![763266007770,95414278298,15745862891,629939142]
    | 7 => ![839949529257,98130663644,15927744221,561469574]
    | 9 => ![749996646648,93316025234,15745862891,642398304]
    | 10 => ![822792561930,88290939863,18103266613,574050285]
    | 12 => ![725767212971,93872070936,16346250564,665146764]
    | 13 => ![850368040205,115439994904,17193198065,554735543]
    | 15 => ![1071714253288,90667138198,17655244184,493753271]
    | 16 => ![1459259263829,115256489701,27124462999,311738075]
    | 17 => ![880734342636,88228994984,16370943410,535108896]
    | 18 => ![849861141984,88864410191,16636940797,555063175]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136906973210,15742226356,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 122227255, 122227255, 93875565, 54538404, 54538404, 54538404, 112418886, 54538404, 54538404, 54538404, 113614807, 54538404, 39196622, 80968007, 86263240, 132401847, 160586905],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3207805, 3207805, 4228546, 7425321, 7425321, 7425321, 3501210, 7425321, 7425321, 7425321, 3459609, 7425321, 10405782, 4934591, 4619518, 2942546, 2395757]⟩,
⟨67524,126461617428,18105754317,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 138086118, 138086118, 106055825, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 88888763, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 2817664, 2817664, 3722551, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4971234, 4480530, 2944815, 2395757]⟩,
⟨67524,136501647319,15833941658,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 122842649, 122842649, 94348212, 52960399, 52960399, 52960399, 112984897, 52960399, 52960399, 52960399, 114180817, 52960399, 38340451, 80359434, 86365122, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3190567, 3190567, 4204663, 7650665, 7650665, 7650665, 3481521, 7650665, 7650665, 7650665, 3439920, 7650665, 10645157, 4971234, 4613455, 2944815, 2395757]⟩,
⟨52162,95397998613,15742282872,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 122227255, 122227255, 93875565, 59710973, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 45131632, 85186659, 86263240, 133117879, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3207805, 3207805, 4228546, 6766086, 6766086, 6766086, 3501210, 6766086, 6766086, 6766086, 3459609, 7166805, 9013937, 4683576, 4619518, 2926815, 2395757]⟩,
⟨53724,98113942697,15924130477,0,0,0,0,[104742375, 104742375, 104742375, 104742375, 104742375, 104742375, 89320731, 89320731, 123447449, 123447449, 94812724, 60307068, 60307068, 60307068, 113541164, 60307068, 60307068, 60307068, 114737084, 57016549, 47023082, 86465245, 86465250, 133346074, 160788915],[3768240, 3768240, 3768240, 3768240, 3768240, 3768240, 4458703, 4458703, 3173626, 3173626, 4182135, 6697332, 6697332, 6697332, 3462171, 6697332, 6697332, 6697332, 3420570, 7095026, 8643780, 4607498, 4607498, 2921802, 2392391]⟩,
⟨51492,93300086398,15742285843,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 122227255, 122227255, 93875565, 59710973, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 44804335, 84954014, 86263240, 133078392, 160586905],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3207805, 3207805, 4228546, 6766086, 6766086, 6766086, 3501210, 6766086, 6766086, 6766086, 3459609, 7166805, 9081528, 4697418, 4619518, 2927682, 2395757]⟩,
⟨54930,88275817323,18099302183,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 82175847, 80404006, 138042455, 138042455, 106022291, 67437088, 67437088, 67437088, 126964966, 67437088, 67437088, 67437088, 128160886, 63687272, 46599897, 86230313, 88881534, 133295018, 161268620],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4862723, 4968150, 2818623, 2818623, 3723718, 5969006, 5969006, 5969006, 3075095, 5969006, 5969006, 5969006, 3041596, 6331808, 8723968, 4621477, 4480896, 2922923, 2384399]⟩,
⟨51440,93856041773,16342568636,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126255096, 126255096, 96969113, 61678673, 61678673, 61678673, 116123506, 61678673, 61678673, 61678673, 117319426, 58299798, 44206698, 84529208, 86930072, 133006290, 161071091],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3094980, 3094980, 4090938, 6539130, 6539130, 6539130, 3378780, 6539130, 6539130, 6539130, 3345280, 6929865, 9204950, 4722695, 4579840, 2929267, 2387690]⟩,
⟨59598,115420462157,17189342891,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 86713780, 87870750, 133377077, 161324760],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 2952758, 2952758, 3906378, 6253013, 6253013, 6253013, 3232392, 6253013, 6253013, 6253013, 3198893, 6629316, 8595085, 4592710, 4531971, 2921120, 2383464]⟩,
⟨49350,90651629658,17651365929,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 88383925, 88383930, 134035760, 161775387],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 3910228, 3910228, 2884657, 2884657, 3805693, 6102343, 6102343, 6102343, 3152532, 6102343, 6102343, 6102343, 3119033, 6472904, 7682179, 4506040, 4506040, 2906649, 2375956]⟩,
⟨29424,115236986763,27119132339,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 155178522, 155178522, 198563286, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 97389208, 98901094, 135189017, 162564370],[2092194, 2092194, 2092194, 2092194, 2092194, 2092194, 2485862, 2485862, 1891702, 1891702, 2530408, 4089505, 4089505, 4089505, 2084239, 4089505, 4089505, 4089505, 2069788, 4356232, 6474417, 4073171, 4009231, 2881313, 2362811]⟩,
⟨50208,88213882506,16367266459,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 86957493, 86957497, 133467441, 161281162],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 4968150, 4968150, 3090340, 3090340, 4085557, 6529796, 6529796, 6529796, 3374512, 6529796, 6529796, 6529796, 3341012, 6920120, 8455568, 4578209, 4578208, 2919135, 2384190]⟩,
⟨47855,88849194495,16633230179,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 86704892, 87252932, 133375569, 161323728],[3725246, 3725246, 3725246, 3725246, 3725246, 3725246, 4405443, 4405443, 3040353, 3040353, 4027593, 6440257, 6440257, 6440257, 3328536, 6440257, 6440257, 6440257, 3295037, 6826045, 8597454, 4593239, 4563189, 2921154, 2383481]⟩,
⟨47901,91638768273,15742281457,0,0,0,0,[101165955, 101165955, 101165955, 101165955, 101165955, 101165955, 86270883, 86270883, 122227255, 122227255, 93875565, 59641902, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 46315670, 86028282, 86263240, 133260728, 160586905],[3913446, 3913446, 3913446, 3913446, 3913446, 3913446, 4619063, 4619063, 3207805, 3207805, 4228546, 6774053, 6766086, 6766086, 3501210, 6766086, 6766086, 6766086, 3459609, 7166805, 8777826, 4633498, 4619518, 2923677, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 92592199477835389 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 92592199477835389 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 92592199477835389 ≤ 94871820008516853 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84399759630,19841606592,0,403955327],
![0,0,0,0],
![325949087950,70104192400,2473257040,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052527915],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11873831923,0,298926115],
![0,0,0,0],
![563048075919,359127529474,53548292987,2180827109],
![2754130385323,0,0,0],
![40242648745076,0,0,0],
![0,1144508601758,72913789828,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![782434955890,92174571219,15650947785,618121030]
  | some i => match i.val with
    | 1 => ![449053924003,137349463748,15650947785,402136946]
    | 3 => ![414342916780,126871252733,18021910024,437540892]
    | 4 => ![414342916780,137061997518,15715994266,437540892]
    | 5 => ![763266007770,95854535596,15650947785,639054141]
    | 7 => ![828726001423,97462319087,16073628316,569388010]
    | 9 => ![749996648661,93756536447,15650947785,653543627]
    | 10 => ![822792561930,89393185535,17854488940,574050954]
    | 12 => ![725767212971,94679187605,16177702563,680002449]
    | 13 => ![850368040205,115439994904,17193198082,554735543]
    | 15 => ![1071714253288,90667136724,17655244184,493753271]
    | 16 => ![1368690970625,110237967317,28271456573,332072008]
    | 17 => ![880734342636,88229301645,16370943433,535109546]
    | 18 => ![852673221238,88792750369,16564760408,553245545]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137326371934,15647326705,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 74516479, 79604334, 132401847, 160586905],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 8089905, 8089905, 3372563, 3372563, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 5378152, 5023491, 2942546, 2395757]⟩,
⟨67524,126849863045,18017903795,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 73907906, 82237687, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 5426618, 4859043, 2944815, 2395757]⟩,
⟨67524,137038952402,15712362620,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 73907906, 79676579, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 5426618, 5018491, 2944815, 2395757]⟩,
⟨52162,95838184394,15647383184,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 96938308, 59399900, 59399900, 59399900, 96938308, 55573524, 42835987, 78735131, 79604334, 133117879, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5736607, 5736607, 3225643, 3225643, 4253260, 6801966, 6801966, 6801966, 4092241, 6801966, 6801966, 6801966, 4092241, 7280752, 9507488, 5083643, 5023491, 2926815, 2395757]⟩,
⟨53724,97445706710,16069990874,0,0,0,0,[103342793, 103342793, 103342793, 103342793, 103342793, 103342793, 75422407, 75422407, 124426113, 124426113, 95564364, 60785186, 60785186, 60785186, 102345170, 60785186, 60785186, 60785186, 102345170, 56869573, 44450601, 79882811, 80073792, 133312675, 161056363],[3821384, 3821384, 3821384, 3821384, 3821384, 3821384, 5312899, 5312899, 3146212, 3146212, 4150347, 6642186, 6642186, 6642186, 3863575, 6642186, 6642186, 6642186, 3863575, 7113943, 9154580, 5004219, 4991002, 2922535, 2387935]⟩,
⟨51492,93740526053,15647386154,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 95842287, 59399900, 59399900, 59399900, 95842287, 54789873, 42508690, 78502486, 79604334, 133078392, 160586905],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5834389, 5834389, 3225643, 3225643, 4253260, 6801966, 6801966, 6801966, 4138593, 6801966, 6801966, 6801966, 4138593, 7389410, 9580892, 5099743, 5023491, 2927682, 2395757]⟩,
⟨54930,89377883942,17850564922,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 79778785, 82051738, 133295018, 161268620],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5346815, 5346815, 2855291, 2855291, 3884302, 6043045, 6043045, 6043045, 3884302, 6043045, 6043045, 6043045, 3884302, 6471195, 9184803, 5011418, 4870107, 2922923, 2384399]⟩,
⟨51440,94663027331,16174048015,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 78077680, 80189384, 133006290, 161071091],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6016124, 6016124, 3126655, 3126655, 4230293, 6602844, 6602844, 6602844, 4230293, 6602844, 6602844, 6602844, 4230293, 7072871, 9720125, 5129142, 4983002, 2929267, 2387690]⟩,
⟨59598,115420462157,17189342908,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 80262252, 81317263, 133377077, 161324760],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5189190, 5189190, 2952758, 2952758, 3906380, 6253013, 6253013, 6253013, 3789446, 6253013, 6253013, 6253013, 3789446, 6697863, 9044339, 4977960, 4913810, 2921120, 2383464]⟩,
⟨49350,90651628185,17651365929,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 95492765, 95492765, 135036757, 135036757, 103713777, 65968747, 65968747, 65968747, 122415528, 65968747, 65968747, 65968747, 122415528, 61719224, 50444074, 81830438, 81830443, 134035760, 161775387],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4153375, 4153375, 2884658, 2884658, 3805695, 6102343, 6102343, 6102343, 3202531, 6102343, 6102343, 6102343, 3202531, 6534453, 8042124, 4883275, 4883275, 2906649, 2375956]⟩,
⟨29424,110219279609,28265939591,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170676873, 170676873, 120022472, 120022472, 206258129, 202924353, 146945235, 100762138, 100762138, 100762138, 146945235, 100762138, 100762138, 100762138, 146945235, 94271323, 57769211, 89349784, 93621537, 134919504, 162379987],[2228663, 2228663, 2228663, 2228663, 2228663, 2228663, 3269564, 3269564, 1811540, 1839006, 2623032, 3930525, 3930525, 3930525, 2623032, 3930525, 3930525, 3930525, 2623032, 4208548, 6998154, 4457235, 4241382, 2887234, 2365883]⟩,
⟨50208,88214189118,16367266482,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 80404006, 80404010, 133467441, 161386581],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5015610, 5015610, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3702197, 6529796, 6529796, 6529796, 3702197, 6996609, 8889657, 4968150, 4968149, 2919135, 2382434]⟩,
⟨47855,88777546313,16561061516,0,0,0,0,[106329039, 106329039, 106329039, 106329039, 106329039, 106329039, 77400406, 77400406, 127720987, 127720987, 98094964, 62394813, 62394813, 62394813, 104323169, 62394813, 62394813, 62394813, 104323169, 58375513, 45041278, 80302669, 80619277, 133383937, 161329453],[3713047, 3713047, 3713047, 3713047, 3713047, 3713047, 5176012, 5176012, 3053918, 3053918, 4043324, 6464554, 6464554, 6464554, 3782822, 6464554, 6464554, 6464554, 3782822, 6920120, 9032596, 4975163, 4955341, 2920970, 2383386]⟩,
⟨47901,92158817806,15647381768,0,0,0,0,[95609197, 97570272, 97570272, 97570272, 97570272, 97570272, 71598863, 71598863, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 98521626, 59399900, 59399900, 59399900, 98521626, 55573524, 43308803, 79071212, 79604334, 133174922, 160586905],[4148451, 4065514, 4065514, 4065514, 4065514, 4065514, 5610511, 5610511, 3225643, 3225643, 4253260, 6801966, 6801966, 6801966, 4025280, 6801966, 6801966, 6801966, 4025280, 7280752, 9401447, 5060385, 5023491, 2925562, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 92001469580784202 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 92001469580784202 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 92001469580784202 ≤ 94281090111465666 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277326057],
![0,0,0,0],
![334920521863,87240417385,1612176718,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1287298154],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13192161810,0,305004115],
![0,0,0,0],
![638476401635,354263774600,54756595346,2029236980],
![2789790898159,0,0,0],
![40206988232239,0,0,0],
![0,1145090614957,72973620810,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817664727186,94708326044,19633788685,578080036]
  | some i => match i.val with
    | 1 => ![449053924003,139148390451,15243895120,402136946]
    | 3 => ![414342918667,128536554426,17645093069,437541027]
    | 4 => ![414342918667,139148390451,15243895120,437541027]
    | 5 => ![763266007770,97564017694,15294886027,680301148]
    | 7 => ![824851416078,97687294866,16024521311,572432987]
    | 9 => ![749996645107,96190599488,15545544517,651973363]
    | 10 => ![822792589639,94479867283,16706642856,574050208]
    | 12 => ![725767212971,98403174110,15400032601,678432201]
    | 13 => ![850368040205,94479689078,21623211068,554735543]
    | 15 => ![1508810493785,94479693054,16024521311,572432987]
    | 16 => ![1704672718007,127466387357,35079827034,332468804]
    | 17 => ![1247946390453,94479693054,16024521311,572432987]
    | 18 => ![1125041720549,94787453043,18901548672,458856387]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139125006413,15240340164,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 86852314, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 79537882, 132401847, 160586905],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3691813, 3691813, 4584467, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 5332325, 5028089, 2942546, 2395757]⟩,
⟨67524,128514894219,17641148053,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46369225, 36044806, 74533126, 82204817, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8767678, 11334972, 5376826, 4860999, 2944815, 2395757]⟩,
⟨67524,139125006413,15240340164,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 86852314, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 79537882, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4584467, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5376826, 5028089, 2944815, 2395757]⟩,
⟨52162,97547388796,15291379266,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 113424973, 113424973, 87115049, 55410859, 55410859, 55410859, 104322960, 55410859, 55410859, 55410859, 104322960, 51841445, 42835987, 79360351, 79594516, 133117879, 160643539],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3466212, 3466212, 4570157, 7301688, 7301688, 7301688, 3782829, 7301688, 7301688, 7301688, 3782829, 7821853, 9507488, 5040375, 5024170, 2926815, 2394813]⟩,
⟨53724,97670645943,16020891846,0,0,0,0,[102859637, 102859637, 102859637, 102859637, 102859637, 102859637, 87715197, 87715197, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 44355033, 80404894, 80404899, 133301145, 161272812],[3841818, 3841818, 3841818, 3841818, 3841818, 3841818, 4539831, 4539831, 3317256, 3317256, 4380187, 6993914, 6993914, 6993914, 3626221, 6993914, 6993914, 6993914, 3626221, 7490968, 9174316, 4968097, 4968096, 2922789, 2384329]⟩,
⟨51492,96174193695,15542000009,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 115106577, 115106577, 88406590, 56232363, 56232363, 56232363, 105869620, 56232363, 56232363, 56232363, 105869620, 52610031, 42508690, 79127706, 79872914, 133078392, 160921938],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3407717, 3407717, 4504895, 7195956, 7195956, 7195956, 3729028, 7195956, 7195956, 7195956, 3729028, 7700699, 9580892, 5056475, 5004904, 2927682, 2390175]⟩,
⟨54930,94463739388,16702905299,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 122896079, 122896079, 94389249, 60037727, 60037727, 60037727, 113034040, 60037727, 60037727, 60037727, 113034040, 56170264, 44304252, 80404006, 81162510, 133295018, 161268620],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 3189071, 3189071, 4202589, 6728398, 6728398, 6728398, 3479811, 6728398, 6728398, 6728398, 3479811, 7203948, 9184803, 4968150, 4923018, 2922923, 2384399]⟩,
⟨51440,98386408896,15396504381,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114130375, 114130375, 87656827, 55755465, 55755465, 55755465, 104971756, 55755465, 55755465, 55755465, 104971756, 52163853, 41911053, 78702900, 79711299, 133006290, 160760322],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3441675, 3441675, 4542780, 7257335, 7257335, 7257335, 3760261, 7257335, 7257335, 7257335, 3760261, 7771031, 9720125, 5085874, 5016088, 2929267, 2392867]⟩,
⟨59598,94463561212,21618636264,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 119722292, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 80887472, 86623188, 133377077, 161324760],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4968150, 4968150, 2608684, 2608684, 3277973, 5747069, 5747069, 5747069, 3100885, 5747069, 5747069, 5747069, 3100885, 6023857, 9044339, 4939383, 4598100, 2921120, 2383464]⟩,
⟨49350,94463565187,16020907958,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 61225357, 80404894, 80404899, 135336472, 161453922],[3672168, 3672168, 3672168, 3672168, 3672168, 3672168, 4968150, 4968150, 3317256, 3317256, 4380187, 6993914, 6993914, 6993914, 3626221, 6993914, 6993914, 6993914, 3626221, 7490968, 6591416, 4968097, 4968096, 2878073, 2381312]⟩,
⟨29424,127444900993,35073204071,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 181275939, 181275939, 202924353, 202924353, 189058666, 120253684, 120253684, 120253684, 202924353, 120253684, 120253684, 120253684, 170456466, 112507279, 66056434, 95865628, 101569029, 135919319, 163063995],[2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 2100591, 2100591, 1839006, 1839006, 2006549, 3263088, 3263088, 3263088, 1839006, 3263088, 3263088, 3263088, 2231326, 3498135, 6094380, 4137606, 3896400, 2865268, 2354487]⟩,
⟨50208,94463565187,16020900635,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 54790963, 80404894, 80404899, 134560192, 161453922],[3672168, 3672168, 3672168, 3672168, 3672168, 3672168, 4968150, 4968150, 3317256, 3317256, 4380187, 6993914, 6993914, 6993914, 3626221, 6993914, 6993914, 6993914, 3626221, 7490968, 7389255, 4968097, 4968096, 2895128, 2381312]⟩,
⟨47855,94771275182,18897470182,0,0,0,0,[126805456, 126805456, 126805456, 126805456, 126805456, 126805456, 87626273, 87626273, 137621125, 137621125, 105698692, 67231274, 67231274, 67231274, 126577446, 67231274, 67231274, 67231274, 126577446, 62900422, 51759435, 83600318, 83600323, 134194452, 161883954],[3079564, 3079564, 3079564, 3079564, 3079564, 3079564, 4544324, 4544324, 2827880, 2827880, 3734974, 5987695, 5987695, 5987695, 3085950, 5987695, 5987695, 5987695, 3085950, 6412624, 7834780, 4777965, 4777965, 2903163, 2374147]⟩,
⟨54277,94692161037,19629542197,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 86950954, 86950954, 142533530, 142533530, 109471621, 67956004, 67956004, 67956004, 122566607, 67956004, 67956004, 67956004, 122566607, 64989062, 44177767, 80314099, 84413599, 133279758, 161258181],[3879719, 3879719, 3879719, 3879719, 3879719, 3879719, 4578598, 4578598, 2719956, 2719956, 3603731, 5921884, 5921884, 5921884, 3198300, 5921884, 5921884, 5921884, 3198300, 6198103, 9210924, 4974372, 4729574, 2923259, 2384573]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 92882035459021972 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 92882035459021972 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 92882035459021972 ≤ 95207690820133082 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5099639433,0,277326057],
![0,0,0,0],
![334920521863,85997707784,1902687433,8984631],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1278313524],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12429420576,0,312142256],
![0,0,0,0],
![638476401635,356220801597,54874739645,2020528641],
![2789790898159,0,0,0],
![40206988232239,0,0,0],
![0,1145090614957,72304063518,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![800848141439,92792149019,15504797155,598013946]
  | some i => match i.val with
    | 1 => ![449053924003,137995361110,15504797155,402136946]
    | 3 => ![414342918667,127469172575,17886615609,437541027]
    | 4 => ![414342918667,137889477230,15528755890,437541027]
    | 5 => ![763266007770,96532446179,15504797155,639054090]
    | 7 => ![833490094782,98915665517,15756396955,565644367]
    | 9 => ![749996645107,94434838011,15504797155,653543561]
    | 10 => ![822792589639,89428651689,17846524866,574050903]
    | 12 => ![725767212971,94705024583,16172306947,680002398]
    | 13 => ![850368040205,117551365597,16746954804,554735543]
    | 15 => ![1057171219098,90531132604,17345907115,502414812]
    | 16 => ![1366923596273,110140026717,27615455397,332468804]
    | 17 => ![867633229299,89380449168,16127422114,543576512]
    | 18 => ![835884809516,89838339989,16423711513,564096322]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137972164374,15501199817,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 89693517, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 80281538, 132401847, 160586905],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3691813, 3691813, 4439866, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 5332325, 4976625, 2942546, 2395757]⟩,
⟨67524,127447685757,17882631358,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 82926949, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5376826, 4818031, 2944815, 2395757]⟩,
⟨67524,137866297695,15525154660,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 80308148, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5376826, 4974783, 2944815, 2395757]⟩,
⟨52162,96515984854,15501256296,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 42835987, 79360351, 80281538, 133117879, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3360330, 3360330, 4439866, 7090601, 7090601, 7090601, 3675419, 7090601, 7090601, 7090601, 3675419, 7591334, 9507488, 5040375, 4976625, 2926815, 2395757]⟩,
⟨53724,98898817052,15752811045,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 118470088, 118470088, 90989906, 57875521, 57875521, 57875521, 108963221, 57875521, 57875521, 57875521, 108963221, 54071183, 44568111, 80560977, 80560982, 133326852, 160866349],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 4493412, 4493412, 3313049, 3313049, 4374359, 6984472, 6984472, 6984472, 3621416, 6984472, 6984472, 6984472, 3621416, 7492042, 9130312, 4958810, 4958809, 2922224, 2391101]⟩,
⟨51492,94418717431,15501259266,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 42508690, 79127706, 80281538, 133078392, 160586905],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3360330, 3360330, 4439866, 7090601, 7090601, 7090601, 3675419, 7090601, 7090601, 7090601, 3675419, 7591334, 9580892, 5056475, 4976625, 2927682, 2395757]⟩,
⟨54930,89413344335,17842602142,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 81790569, 81790569, 132492208, 132492208, 101759472, 64725672, 64725672, 64725672, 121860109, 64725672, 64725672, 64725672, 121860109, 60556224, 44304252, 80404006, 82882421, 133295018, 161268620],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4885647, 4885647, 2940561, 2940561, 3888346, 6225155, 6225155, 6225155, 3218090, 6225155, 6225155, 6225155, 3218090, 6668594, 9184803, 4968150, 4820681, 2922923, 2384399]⟩,
⟨51440,94688860112,16168653275,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121260320, 121260320, 93132919, 59238619, 59238619, 59238619, 111529545, 59238619, 59238619, 59238619, 111529545, 55422631, 41911053, 78702900, 81022920, 133006290, 161071091],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3234890, 3234890, 4266072, 6820568, 6820568, 6820568, 3532146, 6820568, 6820568, 6820568, 3532146, 7300173, 9720125, 5085874, 4931323, 2929267, 2387690]⟩,
⟨59598,117531489870,16743172119,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 125115482, 125115482, 96093842, 61121960, 61121960, 61121960, 115075342, 61121960, 61121960, 61121960, 115075342, 57184653, 44984417, 80887472, 81661163, 133377077, 161324760],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 3126902, 3126902, 4127955, 6603342, 6603342, 6603342, 3408804, 6603342, 6603342, 6603342, 3408804, 7073390, 9044339, 4939383, 4893347, 2921120, 2383464]⟩,
⟨49350,90515646158,17342079111,0,0,0,0,[116369066, 116369066, 116369066, 116369066, 116369066, 116369066, 94698049, 94698049, 129133695, 129133695, 99179996, 63084956, 63084956, 63084956, 118771106, 63084956, 63084956, 63084956, 118771106, 59021198, 50085360, 82326396, 82326401, 133992482, 161745780],[3371901, 3371901, 3371901, 3371901, 3371901, 3371901, 4186985, 4186985, 3014346, 3014346, 3997436, 6393671, 6393671, 6393671, 3304617, 6393671, 6393671, 6393671, 3304617, 6845646, 8099430, 4853765, 4853765, 2907600, 2376449]⟩,
⟨29424,110121354919,27610044978,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 198029387, 198029387, 152094728, 96742196, 96742196, 96742196, 170456466, 96742196, 96742196, 96742196, 180975124, 90510334, 57725615, 89944016, 93732466, 134914244, 162376389],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2657871, 2657871, 1898153, 1898153, 2537239, 4100535, 4100535, 4100535, 2231326, 4100535, 4100535, 4100535, 2104226, 4398592, 7003765, 4427208, 4235776, 2887349, 2365943]⟩,
⟨50208,89365149643,16123784722,0,0,0,0,[108194570, 108194570, 108194570, 108194570, 108194570, 108194570, 80404006, 80404006, 120959199, 120959199, 92901645, 59091513, 59091513, 59091513, 111252588, 59091513, 59091513, 59091513, 111252588, 55285002, 45410278, 80973063, 80973068, 133428455, 161278435],[3648154, 3648154, 3648154, 3648154, 3648154, 3648154, 4968150, 4968150, 3243325, 3243325, 4277758, 6837536, 6837536, 6837536, 3541780, 6837536, 6837536, 6837536, 3541780, 7318704, 8956392, 4934290, 4934290, 2919992, 2384236]⟩,
⟨47855,89822966083,16420035533,0,0,0,0,[104235518, 104235518, 104235518, 104235518, 104235518, 104235518, 88888501, 88888501, 122946928, 122946928, 94428303, 60062568, 60062568, 60062568, 113080808, 60062568, 60062568, 60062568, 113080808, 56193504, 44627181, 80633546, 81302147, 133333978, 161295274],[3785871, 3785871, 3785871, 3785871, 3785871, 3785871, 4480544, 4480544, 3187646, 3187646, 4200615, 6725533, 6725533, 6725533, 3478184, 6725533, 6725533, 6725533, 3478184, 7200957, 9118113, 4954492, 4914709, 2922067, 2383955]⟩,
⟨47901,92776295284,15501254880,0,0,0,0,[99866403, 99866403, 99866403, 99866403, 99866403, 99866403, 85162668, 85162668, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 43762975, 80019262, 80281538, 133229716, 160586905],[3968407, 3968407, 3968407, 3968407, 3968407, 3968407, 4685003, 4685003, 3360330, 3360330, 4439866, 7090601, 7090601, 7090601, 3675419, 7090601, 7090601, 7090601, 3675419, 7591334, 9299588, 4994776, 4976625, 2924358, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 91565854957509864 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 91565854957509864 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 91565854957509864 ≤ 93845475488191328 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6250806593,0,277326057],
![0,0,0,0],
![677020318912,116566032369,2473262076,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1211482547],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7805497523,193816337,271037728],
![0,0,0,0],
![389446978920,379818966033,62156451289,1678806556],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070735131396,68542349252,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![818223705349,91701343779,15737287000,577640508]
  | some i => match i.val with
    | 1 => ![449053924003,136967896847,15737287000,402136946]
    | 3 => ![414342916038,126518028777,18101835984,437540870]
    | 4 => ![414342916038,136573159992,15826606267,437540870]
    | 5 => ![763266007770,95454056734,15737287000,620826300]
    | 7 => ![841740465854,98386144326,15871978841,560311922]
    | 9 => ![749996645107,93355826611,15737287000,632692844]
    | 10 => ![822792561930,88337846449,18092661244,574050208]
    | 12 => ![725767212971,93906477790,16339065207,655441390]
    | 13 => ![850368040205,115439994904,17193198313,554735543]
    | 15 => ![1071714253288,90667138198,17655244322,493753271]
    | 16 => ![1459259287550,115256489701,27124463017,332468804]
    | 17 => ![880734342636,88229213601,16370943152,535109062]
    | 18 => ![849861141984,88864410191,16636940797,555063175]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136944867017,15733651895,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 122169722, 122169722, 93831377, 54538404, 54538404, 54538404, 112365970, 54538404, 54538404, 54538404, 113561891, 54538404, 39196622, 84937980, 89476294, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3209417, 3209417, 4230778, 7425321, 7425321, 7425321, 3503050, 7425321, 7425321, 7425321, 3461450, 7425321, 10405782, 4698372, 4450842, 2831419, 2312176]⟩,
⟨67524,126496696467,18097816772,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 138032858, 138032858, 106014920, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92102524, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 2818834, 2818834, 3723974, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4728715, 4318138, 2833689, 2312176]⟩,
⟨67524,136550194284,15822956653,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 122768941, 122768941, 94291602, 52960399, 52960399, 52960399, 112917104, 52960399, 52960399, 52960399, 114113025, 52960399, 38340451, 84428028, 89575498, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3192632, 3192632, 4207523, 7650665, 7650665, 7650665, 3483879, 7650665, 7650665, 7650665, 3442278, 7650665, 10645157, 4728715, 4445829, 2833689, 2312176]⟩,
⟨52162,95437770587,15733708374,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 122169722, 122169722, 93831377, 59682867, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 55403301, 45131632, 88472993, 89476294, 138176053, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3209417, 3209417, 4230778, 6769328, 6769328, 6769328, 3503050, 6769328, 6769328, 6769328, 3461450, 7302661, 9013937, 4501539, 4450842, 2815688, 2312176]⟩,
⟨53724,98369381879,15868374155,0,0,0,0,[104965722, 104965722, 104965722, 104965722, 104965722, 104965722, 89511194, 89511194, 123073333, 123073333, 94525388, 60124303, 60124303, 60124303, 113197069, 60124303, 60124303, 60124303, 114392990, 56845557, 47067260, 89625892, 89625892, 138409577, 165753258],[3760471, 3760471, 3760471, 3760471, 3760471, 3760471, 4449079, 4449079, 3184105, 3184105, 4195710, 6718413, 6718413, 6718413, 3474140, 6718413, 6718413, 6718413, 3432540, 7117034, 8635408, 4443283, 4443283, 2810558, 2309683]⟩,
⟨51492,93339881309,15733711344,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 122169722, 122169722, 93831377, 59682867, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 56432557, 44804335, 88278048, 89476294, 138136566, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3209417, 3209417, 4230778, 6769328, 6769328, 6769328, 3503050, 6769328, 6769328, 6769328, 3461450, 7170190, 9081528, 4511390, 4450842, 2816556, 2312176]⟩,
⟨54930,88322716289,18088698537,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 83521512, 83521512, 137971307, 137971307, 105967646, 67402330, 67402330, 67402330, 126899527, 67402330, 67402330, 67402330, 128095448, 63654754, 46599897, 89347521, 92092334, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4782654, 4782654, 2820187, 2820187, 3725618, 5972162, 5972162, 5972162, 3076928, 5972162, 5972162, 5972162, 3043429, 6335148, 8723968, 4457349, 4318653, 2811797, 2300818]⟩,
⟨51440,93890443039,16335384446,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126206893, 126206893, 96932091, 61655124, 61655124, 61655124, 116079171, 61655124, 61655124, 61655124, 117275092, 58277767, 44206698, 87922083, 90144670, 138064464, 166087846],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3096330, 3096330, 4092504, 6541846, 6541846, 6541846, 3380022, 6541846, 6541846, 6541846, 3346522, 6932700, 9204950, 4529377, 4417069, 2818140, 2304109]⟩,
⟨59598,115420462157,17189343139,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 89752641, 91093329, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 2952758, 2952758, 3906378, 6253013, 6253013, 6253013, 3232392, 6253013, 6253013, 6253013, 3198893, 6629316, 8595085, 4436878, 4369133, 2809994, 2299883]⟩,
⟨49350,90651629658,17651366067,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 91606509, 91606509, 139093934, 166792142],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 3910228, 3910228, 2884657, 2884657, 3805693, 6102343, 6102343, 6102343, 3152532, 6102343, 6102343, 6102343, 3119033, 6472904, 7682179, 4343202, 4343202, 2795523, 2292375]⟩,
⟨29424,115236986763,27119132357,0,0,0,0,[181970822, 181970822, 170456466, 181970822, 181970822, 181970822, 155178522, 155178522, 170456466, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 98698098, 102123673, 140247191, 167581125],[2092194, 2092194, 2231326, 2092194, 2092194, 2092194, 2485862, 2485862, 2231326, 1891702, 2530408, 4089505, 4089505, 4089505, 2084239, 4089505, 4089505, 4089505, 2069788, 4356232, 6474417, 4017816, 3872943, 2770186, 2279230]⟩,
⟨50208,88214101088,16367266201,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 90180076, 90180076, 138525615, 166307442],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 4968150, 4968150, 3090340, 3090340, 4085557, 6529796, 6529796, 6529796, 3374512, 6529796, 6529796, 6529796, 3341012, 6920120, 8455568, 4415280, 4415280, 2808009, 2300450]⟩,
⟨47855,88849194495,16633230179,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 89745194, 90475511, 138433743, 166340483],[3725246, 3725246, 3725246, 3725246, 3725246, 3725246, 4405443, 4405443, 3040353, 3040353, 4027593, 6440257, 6440257, 6440257, 3328536, 6440257, 6440257, 6440257, 3295037, 6826045, 8597454, 4437255, 4400351, 2810027, 2299900]⟩,
⟨47901,91685667238,15733706958,0,0,0,0,[102033162, 102033162, 102033162, 102033162, 102033162, 102033162, 87010407, 87010407, 122169722, 122169722, 93831377, 59631716, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 56432557, 46487203, 89280398, 89476294, 138339596, 165603660],[3876771, 3876771, 3876771, 3876771, 3876771, 3876771, 4575444, 4575444, 3209417, 3209417, 4230778, 6775228, 6769328, 6769328, 3503050, 6769328, 6769328, 6769328, 3461450, 7170190, 8745323, 4460741, 4450842, 2812095, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 94436308868954118 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 94436308868954118 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 94436308868954118 ≤ 96715929399635582 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![932869015756,102019148891,5959963265,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823369266],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861432,0,237566246],
![0,0,0,0],
![0,422925072305,68437542774,1642205849],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,994884876261,62024682762,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640265981,530344363]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700116,402136946]
    | 3 => ![414342921612,122973432010,18903891314,437540901]
    | 4 => ![414342921612,133138879075,16603700116,437540901]
    | 5 => ![1066035434027,96854439413,16823242648,566251720]
    | 7 => ![1159060988507,96861310114,16829096998,519178928]
    | 9 => ![1046604164656,94996409907,17796694123,578179003]
    | 10 => ![1158657778299,96854439413,16823242648,519382409]
    | 12 => ![1003826429521,96203810832,17362629458,604436555]
    | 13 => ![1180055716111,97238104648,21040211938,509369522]
    | 15 => ![1661196142717,96854439413,16823242648,519382409]
    | 16 => ![2303393481124,128697717398,32521222159,274012940]
    | 17 => ![1380696968370,96854439413,16823242648,519382409]
    | 18 => ![1346749636301,97754648168,17446589068,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924268,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 151373602, 151373602, 116261147, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101072092, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2549254, 2549254, 3374924, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 3917416, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 166804981, 166804981, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 103626842, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2292161, 2292161, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3809371, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924268,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 151373602, 151373602, 116261147, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101072092, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2549254, 2549254, 3374924, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3917416, 2737165, 2239589]⟩,
⟨52162,96837925782,16819487615,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 101315931, 142866985, 170204344],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 3955171, 3907104, 2712630, 2235527]⟩,
⟨53724,96844795367,16825336834,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 152885732, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69877170, 54354662, 101321279, 101322433, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2524061, 2524061, 3342392, 5364461, 5364461, 5364461, 2762059, 5364461, 5364461, 5364461, 2762059, 5747627, 7451560, 3906878, 3906829, 2706548, 2235418]⟩,
⟨51492,94980198103,17792783929,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 99940837, 102397113, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2415913, 2415913, 3202738, 5144236, 5144236, 5144236, 2685465, 5144236, 5144236, 5144236, 2685465, 5511342, 7862934, 3965259, 3861379, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486150,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 101315931, 101315931, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7452980, 3907104, 3907104, 2706574, 2235527]⟩,
⟨51440,96187402892,17358782425,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 99415727, 101915011, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2464428, 2464428, 3265387, 5242686, 5242686, 5242686, 2750227, 5242686, 5242686, 5242686, 2750227, 5617340, 8029259, 3987467, 3881768, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731838,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 181136993, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 101578995, 105999586, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2102270, 2102270, 2794936, 4765979, 4765979, 4765979, 2517167, 4765979, 4765979, 4765979, 2517167, 4826206, 7377609, 3895978, 3724507, 2705176, 2225282]⟩,
⟨49350,96837925782,16819499548,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66740172, 101315931, 101315931, 144638066, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6032291, 3907104, 3907104, 2673720, 2235527]⟩,
⟨29424,128676031010,32515014826,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166424662, 166424662, 202924353, 202924353, 198277555, 126117487, 126117487, 126117487, 202924353, 126117487, 126117487, 126117487, 202924353, 117993354, 82580408, 115368295, 118751184, 146549118, 173243587],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2298498, 2298498, 1839006, 1839006, 1895154, 3098834, 3098834, 3098834, 1839006, 3098834, 3098834, 3098834, 1839006, 3326403, 4838651, 3399934, 3305175, 2631734, 2197648]⟩,
⟨50208,96837925782,16819492224,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59821462, 101315931, 101315931, 143803356, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3842561, 3842561, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6753343, 3907104, 3907104, 2692058, 2235527]⟩,
⟨47855,97737988304,17442746927,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 157028323, 157028323, 120604206, 76712143, 76712143, 76712143, 144427259, 76712143, 76712143, 76712143, 144427259, 71770564, 58984132, 102008262, 102008262, 143702335, 170896675],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3941493, 3941493, 2455044, 2455044, 3253269, 5223643, 5223643, 5223643, 2678351, 5223643, 5223643, 5223643, 2678351, 5596837, 6849921, 3877824, 3877824, 2694277, 2226007]⟩,
⟨54277,104858438576,17636343329,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158327651, 158327651, 121602143, 77346897, 77346897, 77346897, 145622320, 77346897, 77346897, 77346897, 145622320, 72364428, 53809135, 101049788, 102223373, 143077996, 170868873],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2433397, 2433397, 3225316, 5179716, 5179716, 5179716, 2652096, 5179716, 5179716, 5179716, 2652096, 5549541, 7529463, 3918359, 3868726, 2707994, 2226343]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 101838709139436164 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 101838709139436164 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 101838709139436164 ≤ 104164364500547274 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,24717987687,0,293879437],
![0,0,0,0],
![932869015756,103263107777,6665285040,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798844117],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,242551226],
![0,0,0,0],
![0,421681113420,67857407960,1661746018],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,994884876261,62831817617,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328763553,98429745373,15671378028,579455764]
  | some i => match i.val with
    | 1 => ![449053936078,137259174293,15671378028,402136946]
    | 3 => ![414342921612,126787670018,18040822744,437540901]
    | 4 => ![414342921612,137259174293,15671378028,437540901]
    | 5 => ![1066035434027,95982504210,16117920730,566251720]
    | 7 => ![1159060988507,96861310114,16829097005,519178928]
    | 9 => ![1046604164656,95368543261,17796694084,578179003]
    | 10 => ![1158657778299,96854076810,16823242494,519381792]
    | 12 => ![1003826429521,96575944186,17362629253,604436555]
    | 13 => ![1180055716111,115720409798,17133931875,509369522]
    | 15 => ![1379470472431,95982504210,16117920730,543907276]
    | 16 => ![1975375273384,122534149149,28045719881,332468804]
    | 17 => ![1128956791031,95982504210,16117920730,543907276]
    | 18 => ![1091333660016,95645796657,16726598481,553371649]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137236097147,15667753630,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149850719, 149850719, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 100175632, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2574625, 2574625, 3408241, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 3955329, 2734895, 2239589]⟩,
⟨67524,126766293907,18036813443,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165746699, 165746699, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102807300, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2309793, 2309793, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3844031, 2737165, 2239589]⟩,
⟨67524,137236097147,15667753630,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149850719, 149850719, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 100175632, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2574625, 2574625, 3408241, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3955329, 2737165, 2239589]⟩,
⟨52162,95966132220,16114280271,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 100671593, 142866985, 170456466],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 3955171, 3934354, 2712630, 2231326]⟩,
⟨53724,96844795367,16825336841,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 101321279, 101461474, 143143811, 170913899],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2445227, 2445227, 3240593, 5203723, 5203723, 5203723, 2666445, 5203723, 5203723, 5203723, 2666445, 5575389, 7451560, 3906878, 3900948, 2706548, 2225799]⟩,
⟨51492,95352271006,17792783890,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 99940837, 102536154, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2337079, 2337079, 3100938, 5080906, 5080906, 5080906, 2685465, 5080906, 5080906, 5080906, 2685465, 5341662, 7862934, 3965259, 3855498, 2713900, 2228565]⟩,
⟨54930,96837563238,16819485996,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 101316329, 101454972, 143142611, 170913078],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2445882, 2445882, 3241438, 5205051, 5205051, 5205051, 2667238, 5205051, 5205051, 5205051, 2667238, 5576819, 7452980, 3907087, 3901223, 2706574, 2225809]⟩,
⟨51440,96559475795,17358782220,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 99415727, 102054052, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2385594, 2385594, 3163587, 5192424, 5192424, 5192424, 2750227, 5192424, 5192424, 5192424, 2750227, 5445102, 8029259, 3987467, 3875887, 2716697, 2229618]⟩,
⟨59598,115700831499,17130086328,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 101578995, 101800045, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2411156, 2411156, 3196595, 5134583, 5134583, 5134583, 2625121, 5134583, 5134583, 5134583, 2625121, 5500949, 7377609, 3895978, 3886630, 2705176, 2225282]⟩,
⟨49350,95966132220,16114292204,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 100671593, 100671593, 143799706, 170456466],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6756831, 3934354, 3934354, 2692138, 2231326]⟩,
⟨29424,122513463998,28040239568,0,0,0,0,[188151277, 170456466, 188151277, 188151277, 188151277, 188151277, 143821088, 143821088, 202924353, 232866919, 178851374, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 111341777, 113919425, 145573001, 172575791],[2017514, 2231326, 2017514, 2017514, 2017514, 2017514, 2691669, 2691669, 1839006, 1592319, 2129888, 3454518, 3454518, 3454518, 1839006, 3454518, 3454518, 3454518, 1839006, 3709431, 5380291, 3538677, 3449013, 2653179, 2205718]⟩,
⟨50208,95966132220,16114284880,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 100671593, 100671593, 143054227, 170456466],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7557597, 3934354, 3934354, 2708516, 2231326]⟩,
⟨47855,95629479363,16722873299,0,0,0,0,[106304716, 106304716, 106304716, 106304716, 106304716, 106304716, 82902190, 82902190, 156929915, 156929915, 120528624, 76664068, 76664068, 76664068, 144336747, 76664068, 76664068, 76664068, 144336747, 71725585, 52684120, 100489906, 101347632, 142942268, 170776016],[3713893, 3713893, 3713893, 3713893, 3713893, 3713893, 4819504, 4819504, 2456683, 2456683, 3255386, 5226970, 5226970, 5226970, 2680340, 5226970, 5226970, 5226970, 2680340, 5600419, 7690118, 3942038, 3905763, 2710976, 2227465]⟩,
⟨47901,98412975843,15667808693,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 149850719, 149850719, 115091509, 73205707, 73205707, 73205707, 137825635, 73205707, 73205707, 73205707, 137825635, 68490002, 51672706, 99986559, 100175632, 142820245, 169960505],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4990810, 4990810, 2574625, 2574625, 3408241, 5482542, 5482542, 5482542, 2823387, 5482542, 5482542, 5482542, 2823387, 5873393, 7848452, 3963325, 3955329, 2713657, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 100583689230868802 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 100583689230868802 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 100583689230868802 ≤ 102863309761550266 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248398382838,32681654457,0,309424410],
![0,0,0,0],
![991691090925,103052811371,6412262670,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,792097209],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861432,0,241309891],
![0,0,0,0],
![0,421017577495,67526897613,1676959650],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,995222831941,63271437918,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![812926524455,91001955255,15815290555,581803134]
  | some i => match i.val with
    | 1 => ![449053936078,136623168968,15815290555,402136946]
    | 3 => ![414342921612,126198907425,18174045423,437540770]
    | 4 => ![414342921612,136131518111,15926539033,437540770]
    | 5 => ![763265962914,95092242780,15815290555,624071187]
    | 7 => ![839429553830,97636556499,16035596591,561805470]
    | 9 => ![749996634997,92993813398,15815290555,637522706]
    | 10 => ![822792695960,90007749521,17715802125,574050208]
    | 12 => ![725767146609,95129132142,16083741639,662084722]
    | 13 => ![850368143758,115439994904,17193198403,554735543]
    | 15 => ![1071714151299,90667136724,17655244412,493753271]
    | 16 => ![1563193760096,111332619039,25808195910,327636747]
    | 17 => ![880734381033,88229005704,16370943242,535109580]
    | 18 => ![851274426704,89060485800,16600663428,554149590]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136600195137,15811642779,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 149118744, 149118744, 114529311, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 99687360, 141853527, 169960505],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 7554012, 7554012, 2586820, 2586820, 3427798, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 3975979, 2734895, 2239589]⟩,
⟨67524,126177626955,18170014481,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 164943009, 164943009, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102307155, 141750234, 169960505],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2323182, 2323182, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3865183, 2737165, 2239589]⟩,
⟨67524,136108624146,15922873186,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 149865081, 149865081, 115102529, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 99810920, 141750234, 169960505],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2574386, 2574386, 3407858, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3970753, 2737165, 2239589]⟩,
⟨52162,95076015408,15811699257,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 149118744, 149118744, 114529311, 72848112, 72848112, 72848112, 137152385, 72848112, 72848112, 72848112, 137152385, 68155442, 49414143, 98862547, 99687360, 142547760, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5762305, 5762305, 2586820, 2586820, 3427798, 5511021, 5511021, 5511021, 2838178, 5511021, 5511021, 5511021, 2838178, 5903773, 8215681, 4010861, 3975979, 2719643, 2239589]⟩,
⟨53724,97619915817,16031965327,0,0,0,0,[104677539, 104677539, 104677539, 104677539, 104677539, 104677539, 74961713, 74961713, 150596718, 150596718, 115664456, 73570138, 73570138, 73570138, 138511756, 73570138, 73570138, 73570138, 138511756, 68830958, 51292768, 99797476, 99932047, 142774408, 170205192],[3770495, 3770495, 3770495, 3770495, 3770495, 3770495, 5344781, 5344781, 2562197, 2562197, 3391638, 5453518, 5453518, 5453518, 2808313, 5453518, 5453518, 5453518, 2808313, 5842431, 7908342, 3971322, 3965631, 2714664, 2235513]⟩,
⟨51492,92977926903,15811702228,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 149118744, 149118744, 114529311, 72848112, 72848112, 72848112, 137135912, 72848112, 72848112, 72848112, 137135912, 68155442, 49086846, 98699662, 99687360, 142508273, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5845339, 5845339, 2586820, 2586820, 3427798, 5511021, 5511021, 5511021, 2838540, 5511021, 5511021, 5511021, 2838540, 5903773, 8272367, 4017750, 3975979, 2720511, 2239589]⟩,
⟨54930,89992348095,17711900636,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 161868775, 161868775, 124321861, 77708037, 77708037, 77708037, 142152246, 77708037, 77708037, 77708037, 142152246, 73982911, 50882408, 99593254, 101798198, 142724900, 170627307],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5433996, 5433996, 2374400, 2374400, 3149132, 5154723, 5154723, 5154723, 2728333, 5154723, 5154723, 5154723, 2728333, 5420645, 7973028, 3979959, 3886708, 2715751, 2229262]⟩,
⟨51440,95112898777,16080102354,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 150919712, 150919712, 115912529, 73727929, 73727929, 73727929, 135466268, 73727929, 73727929, 73727929, 135466268, 68978584, 48489208, 98402238, 99985520, 142436171, 170258665],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5996956, 5996956, 2556816, 2556816, 3384689, 5440952, 5440952, 5440952, 2875222, 5440952, 5440952, 5440952, 2875222, 5829025, 8375875, 4030329, 3963369, 2722095, 2234622]⟩,
⟨59598,115420462157,17189343229,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 158362763, 158362763, 121629099, 77364043, 77364043, 77364043, 144052452, 77364043, 77364043, 77364043, 144052452, 72380469, 51562573, 99931749, 101217759, 142806958, 170683447],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5292617, 5292617, 2432812, 2432812, 3224560, 5178529, 5178529, 5178529, 2686586, 5178529, 5178529, 5178529, 2686586, 5548264, 7865812, 3965643, 3911256, 2713949, 2228583]⟩,
⟨49350,90651628185,17651366157,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 90968341, 90968341, 161462508, 161462508, 124009831, 78878344, 78878344, 78878344, 148505600, 78878344, 78878344, 78878344, 148505600, 73797224, 57022230, 101730939, 101730939, 143465641, 171134074],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4375449, 4375449, 2381169, 2381169, 3157873, 5073732, 5073732, 5073732, 2597036, 5073732, 5073732, 5073732, 2597036, 5435433, 7094295, 3889552, 3889552, 2699478, 2223138]⟩,
⟨29424,111313753512,25803079070,0,0,0,0,[173140333, 173140333, 173140333, 173140333, 173140333, 173140333, 124835975, 124835975, 202924353, 202924353, 166018619, 105598688, 105598688, 105598688, 193172949, 105598688, 105598688, 105598688, 193172949, 98796319, 69144914, 108681896, 110786166, 144928187, 172134652],[2198896, 2198896, 2198896, 2198896, 2198896, 2198896, 3134731, 3134731, 1839006, 1839006, 2305262, 3738453, 3738453, 3738453, 1956835, 3738453, 3738453, 3738453, 1956835, 4013662, 5813921, 3631202, 3558004, 2667346, 2211048]⟩,
⟨50208,88213893225,16367266291,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52311581, 100304506, 100304506, 142897323, 170577651],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5147804, 5147804, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7747744, 3949879, 3949879, 2711963, 2229862]⟩,
⟨47855,89045238252,16596958703,0,0,0,0,[106154610, 106154610, 106154610, 106154610, 106154610, 106154610, 75777941, 75777941, 154387602, 154387602, 118576011, 75422079, 75422079, 75422079, 141998433, 75422079, 75422079, 75422079, 141998433, 70563601, 51584931, 99942876, 100559649, 142809656, 170685292],[3719115, 3719115, 3719115, 3719115, 3719115, 3719115, 5288294, 5288294, 2499039, 2499039, 3310082, 5312922, 5312922, 5312922, 2731712, 5312922, 5312922, 5312922, 2731712, 5692960, 7862288, 3965173, 3939088, 2713889, 2228561]⟩,
⟨47901,90986392326,15811697842,0,0,0,0,[101372596, 101372596, 101372596, 101372596, 101372596, 101372596, 73135405, 73135405, 149118744, 149118744, 114529311, 72746862, 72848112, 72848112, 137152385, 72848112, 72848112, 72848112, 137152385, 68155442, 50639054, 99472145, 99687360, 142695540, 169960505],[3904707, 3904707, 3904707, 3904707, 3904707, 3904707, 5488141, 5488141, 2586820, 2586820, 3427798, 5519084, 5511021, 5511021, 2838178, 5511021, 5511021, 5511021, 2838178, 5903773, 8011389, 3985081, 3975979, 2716396, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 98115679015781871 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 98115679015781871 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 98115679015781871 ≤ 100395299546463335 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11196819609,0,228611133],
![0,0,0,0],
![445849082445,85786044146,3080135367,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047347386],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730303],
![0,0,0,0],
![204810551498,443745020558,65846895184,1679769426],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,995070913479,66309963045,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939715859,106619338475,21601405443,458841332]
  | some i => match i.val with
    | 1 => ![449053936078,127901037311,17788895015,402136946]
    | 3 => ![414342919659,119761289183,19630721304,437541011]
    | 4 => ![414342919659,127901037311,17788895015,437540780]
    | 5 => ![1380180884469,105961615942,18195796775,538044793]
    | 7 => ![1510947868519,105763286668,18249948515,477101402]
    | 9 => ![1354109258888,106005248386,20655888715,550226644]
    | 10 => ![1509746511832,105744497335,18235437750,477508284]
    | 12 => ![1289632427342,106622098038,20346444291,584737388]
    | 13 => ![1520035165734,105907372244,19207941942,474028096]
    | 15 => ![2544734374954,105744497335,18235437750,477508284]
    | 16 => ![3202092132860,134940137262,47521215930,274012940]
    | 17 => ![2176743615081,105744497335,18235437750,477508284]
    | 18 => ![2117304008824,108275414975,19911272133,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127879480340,17784926639,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 96312565, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 3509799, 3509799, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4434699, 4118705, 2734895, 2239589]⟩,
⟨67524,119741054466,19626453734,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 58775380, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 98358224, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6873999, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4032190, 2737165, 2239589]⟩,
⟨67524,127879480340,17784926639,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 96312565, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4118705, 2737165, 2239589]⟩,
⟨52162,105943622903,18191818778,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 142734540, 142734540, 109626001, 69729300, 69729300, 69729300, 125830878, 69729300, 69729300, 69729300, 125830878, 65237536, 50092081, 95218072, 96764498, 143168014, 170412438],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2715540, 2715540, 3598361, 5760854, 5760854, 5760854, 3106863, 5760854, 5760854, 5760854, 3106863, 6172583, 8098266, 4164992, 4099592, 2706016, 2232060]⟩,
⟨53724,105745325847,18245957542,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 96823273, 96824643, 143557151, 170472582],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2707558, 2707558, 3588655, 5745269, 5745269, 5745269, 2959840, 5745269, 5745269, 5745269, 2959840, 6155529, 7599665, 4097106, 4097048, 2697467, 2231131]⟩,
⟨51492,105987248259,20651514061,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 94898035, 99496845, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2647030, 2647030, 3205716, 5148915, 5148915, 5148915, 3157188, 5148915, 5148915, 5148915, 3157188, 5516379, 8209643, 4178527, 3984036, 2707721, 2226240]⟩,
⟨54930,105726539566,18231451849,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 96808526, 96808526, 143553576, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 7603896, 4097730, 4097730, 2697546, 2231326]⟩,
⟨51440,106603997707,20342112555,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 94106563, 99153155, 142898560, 170278626],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2761814, 2761814, 3281644, 5219100, 5219100, 5219100, 3281644, 5219100, 5219100, 5219100, 3281644, 5591945, 8485451, 4216873, 3998571, 2711936, 2234289]⟩,
⟨59598,105889388017,19203759485,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 149524756, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 96934824, 97888656, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2580056, 2580056, 3416950, 5495222, 5495222, 5495222, 2875180, 5495222, 5495222, 5495222, 2875180, 5886920, 7567656, 4092388, 4052049, 2696873, 2222158]⟩,
⟨49350,105726539566,18231465246,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 78816597, 96808526, 96808526, 146633495, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3753830, 3753830, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 5078006, 4097730, 4097730, 2629881, 2231326]⟩,
⟨29424,134917436830,47512571935,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 200239588, 250671240, 202924353, 250671240, 165839924, 165839924, 165839924, 170456466, 165839924, 165839924, 165839924, 170456466, 155156984, 95030776, 117582566, 129335321, 148589662, 174639593],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1871446, 1445636, 1839006, 1445636, 2308239, 2308239, 2308239, 2231326, 2308239, 2308239, 2308239, 2231326, 2486221, 4172914, 3337909, 3009917, 2595635, 2180780]⟩,
⟨50208,105726539566,18231457922,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 69739851, 96808526, 96808526, 145538427, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3753830, 3753830, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 5759896, 4097730, 4097730, 2653939, 2231326]⟩,
⟨47855,108257046072,19907029619,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 154243210, 154243210, 118465135, 75351569, 75351569, 75351569, 141865655, 75351569, 75351569, 75351569, 141865655, 70497633, 68273732, 98669823, 98669823, 145361547, 172317762],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2501445, 2501445, 3313187, 5317801, 5317801, 5317801, 2734629, 5317801, 5317801, 5317801, 2734629, 5698213, 5893032, 4019012, 4019012, 2657825, 2208836]⟩,
⟨60285,106601238593,21596807778,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 162936768, 162936768, 127173694, 80890784, 80890784, 80890784, 138562523, 80890784, 80890784, 80890784, 138562523, 75680028, 54649285, 97486041, 100547001, 143717820, 170456466],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 2356607, 2356607, 3069249, 4939186, 4939186, 4939186, 2807198, 4939186, 4939186, 4939186, 2807198, 5295070, 7409487, 4069076, 3939623, 2693937, 2231326]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 106396868784664851 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 106396868784664851 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 106396868784664851 ≤ 108789785152882310 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11257423334,0,228611133],
![0,0,0,0],
![61478056742,60760831774,802579501,125041716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1140532739],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,465945816910,66224264492,1512332374],
![5667283198416,0,0,0],
![40505674666691,0,0,0],
![0,993616916481,68210149603,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405385,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,127901037311,17788895214,402137113]
    | 3 => ![414342937418,119700685458,19644434400,437540783]
    | 4 => ![414342937418,127901037311,17788895214,437540783]
    | 5 => ![1380180869925,105744497335,18235437949,538619892]
    | 7 => ![1510947868519,105763286668,18249948312,477101402]
    | 9 => ![1354109271456,105944582338,20655888988,553174188]
    | 10 => ![1509746511832,105744497335,18235437949,477508054]
    | 12 => ![1289632445804,106561162667,20346444394,589168723]
    | 13 => ![1520035165734,105907372244,19207942247,474028096]
    | 15 => ![2544734374954,105744497335,18235437949,477508054]
    | 16 => ![3460243376522,133560321926,44251887082,332468804]
    | 17 => ![2176743615081,105744497335,18235437949,477508054]
    | 18 => ![2117304008824,108275414975,19911271746,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127879480340,17784926838,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 87931957, 94202088, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4528878, 4212046, 2734895, 2239589]⟩,
⟨67524,119680460587,19640164601,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 96262977, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4550408, 4120802, 2737165, 2239589]⟩,
⟨67524,127879480340,17784926838,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 94202088, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4550408, 4212046, 2737165, 2239589]⟩,
⟨52162,105726539566,18231453512,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93354265, 94698049, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4254887, 4186985, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957339,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 94714165, 94714165, 143557151, 170472582],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 4040162, 6459670, 6459670, 6459670, 3642569, 6459670, 6459670, 6459670, 3642569, 6914988, 7951041, 4186304, 4186304, 2697467, 2231131]⟩,
⟨51492,105926592066,20651514334,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93034229, 97386368, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5711758, 5711758, 5711758, 4066478, 5711758, 5711758, 5711758, 4066478, 6117916, 8619093, 4271059, 4073292, 2707721, 2226240]⟩,
⟨54930,105726539566,18231452048,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 94698049, 94698049, 143553576, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 4043324, 6464554, 6464554, 6464554, 3645449, 6464554, 6464554, 6464554, 3645449, 6920120, 7955712, 4186985, 4186985, 2697546, 2231326]⟩,
⟨51440,106543072235,20342112658,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 92242757, 97042677, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5798622, 5798622, 5798622, 4267513, 5798622, 5798622, 5798622, 4267513, 6212549, 8924853, 4311052, 4087827, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759789,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95071017, 95778179, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3831404, 6137455, 6137455, 6137455, 3620786, 6137455, 6137455, 6137455, 3620786, 6576178, 7915709, 4171212, 4141305, 2696873, 2222158]⟩,
⟨49350,105726539566,18231465445,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 76520952, 94698049, 94698049, 146633495, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 5236875, 4186985, 4186985, 2629881, 2231326]⟩,
⟨29424,133537845637,44243774171,0,0,0,0,[170456466, 170456466, 202924353, 205309544, 202924353, 202924353, 197090776, 129133695, 250671240, 170456466, 202924353, 146945235, 147660677, 147660677, 202924353, 147660677, 147660677, 147660677, 242680181, 138148790, 99102608, 118887642, 123593702, 149357868, 175165150],[2231326, 2231326, 1839006, 1819355, 1839006, 1839006, 1909495, 3014346, 1445636, 2231326, 1839006, 2623032, 2611112, 2611112, 1839006, 2611112, 2611112, 2611112, 1511471, 2816287, 4000709, 3301352, 3169529, 2582837, 2174430]⟩,
⟨50208,105726539566,18231458121,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 67444206, 94698049, 94698049, 145538427, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 5968359, 4186985, 4186985, 2653939, 2231326]⟩,
⟨47855,108257046072,19907029232,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 96559345, 96559345, 145361547, 172317762],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2798384, 2798384, 3699106, 5928135, 5928135, 5928135, 3051361, 5928135, 5928135, 5928135, 3051361, 6349598, 6101495, 4108268, 4108268, 2657825, 2208836]⟩,
⟨60285,106601238593,21596807720,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 95622234, 98436523, 143717820, 171306598],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 2955973, 2955973, 3513148, 5464967, 5464967, 5464967, 3513148, 5464967, 5464967, 5464967, 3513148, 5854645, 7741114, 4147900, 4028879, 2693937, 2221054]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 105163364548721805 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 105163364548721805 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 105163364548721805 ≤ 107556280916939264 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12276226654,0,228611133],
![0,0,0,0],
![445849082445,85682816609,3823791633,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1026524811],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,260042167],
![0,0,0,0],
![204810551498,443848248094,65166427129,1703224290],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,994967685943,66990431100,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707576084,107215558991,17045238896,538864031]
  | some i => match i.val with
    | 1 => ![449053936078,131187545581,17045238896,402136946]
    | 3 => ![414342919659,121167044365,19312632580,437540780]
    | 4 => ![414342919659,131187545581,17045238896,437540874]
    | 5 => ![1380180884469,104882419299,17470977945,530100641]
    | 7 => ![1510947868519,105763286668,18249948369,477101402]
    | 9 => ![1354109258888,104925841343,20655888688,542282492]
    | 10 => ![1509746511832,105744241752,18235437666,477507738]
    | 12 => ![1289632427342,105542292583,20346444381,576793236]
    | 13 => ![1520035165734,105907372244,19207941938,474028096]
    | 15 => ![1741009573080,104768317828,17491781630,498330589]
    | 16 => ![2396412399271,129084375713,34187990357,332468804]
    | 17 => ![1448177625776,104768317828,17491781630,498330589]
    | 18 => ![1398634628008,104851177788,17993782233,521478807]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391322,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 95556791, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 3509799, 3509799, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4434699, 4150667, 2734895, 2239589]⟩,
⟨67524,121146581292,19308416681,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 98075114, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4044163, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391322,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 59367283, 92999873, 61354200, 38340451, 89369676, 95556791, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6805728, 4272795, 6576555, 10645157, 4456230, 4150667, 2737165, 2239589]⟩,
⟨52162,104864601569,17467117691,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 142860913, 142860913, 109723061, 69791037, 69791037, 69791037, 125830878, 69791037, 69791037, 69791037, 125830878, 65295295, 50092081, 95218072, 96029646, 143168014, 170433360],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2712763, 2712763, 3594985, 5755248, 5755248, 5755248, 3106863, 5755248, 5755248, 5755248, 3106863, 6166650, 8098266, 4164992, 4130670, 2706016, 2231711]⟩,
⟨53724,105745325847,18245957396,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 148086823, 148086823, 113736775, 72344022, 72344022, 72344022, 134841962, 72344022, 72344022, 72344022, 134841962, 67683824, 53317536, 96823273, 96894824, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2604013, 2604013, 3455366, 5551166, 5551166, 5551166, 2888937, 5551166, 5551166, 5551166, 2888937, 5946600, 7599665, 4097106, 4094080, 2697467, 2222382]⟩,
⟨51492,104908016559,20651514034,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 124034295, 80229210, 80229210, 80229210, 124034295, 80229210, 80229210, 80229210, 124034295, 75061070, 49449007, 94898035, 99567026, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2647030, 2647030, 3157188, 4980246, 4980246, 4980246, 3157188, 4980246, 4980246, 4980246, 3157188, 5337905, 8209643, 4178527, 3981068, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451765,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 147989475, 147989475, 113662008, 72296465, 72296465, 72296465, 134759176, 72296465, 72296465, 72296465, 134759176, 67639331, 53287903, 96808526, 96878707, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2605634, 2605634, 3457967, 5554954, 5554954, 5554954, 2890756, 5554954, 5554954, 5554954, 2890756, 5950641, 7603896, 4097730, 4094761, 2697546, 2222411]⟩,
⟨51440,105524367660,20342112645,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 78897140, 78897140, 78897140, 119591226, 78897140, 78897140, 78897140, 119591226, 74112233, 47858641, 94106563, 99223336, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2761814, 2761814, 3281644, 5072432, 5072432, 5072432, 3281644, 5072432, 5072432, 5072432, 3281644, 5410346, 8485451, 4216873, 3995603, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759481,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 154513750, 154513750, 118672920, 75483734, 75483734, 75483734, 135468169, 75483734, 75483734, 75483734, 135468169, 70621285, 53541682, 96934824, 97958837, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2496938, 2496938, 3307367, 5308655, 5308655, 5308655, 2875180, 5308655, 5308655, 5308655, 2875180, 5688366, 7567656, 4092388, 4049081, 2696873, 2222158]⟩,
⟨49350,104750518634,17487929929,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 106308224, 106308224, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 58992170, 96052752, 96052752, 144241769, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3713771, 3713771, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 6848994, 4129692, 4129692, 2682426, 2231326]⟩,
⟨29424,129062626515,34181512268,0,0,0,0,[170456466, 194184326, 170456466, 194184326, 194184326, 194184326, 165135657, 165135657, 202924353, 202924353, 195858911, 124579086, 124579086, 124579086, 195858911, 124579086, 124579086, 124579086, 170456466, 116554053, 75158129, 107692611, 114596707, 146192118, 172999351],[2231326, 1944614, 2231326, 1944614, 1944614, 1944614, 2319973, 2319973, 1839006, 1839006, 1924380, 3141927, 3141927, 3141927, 1924380, 3141927, 3141927, 3141927, 2231326, 3366719, 5331188, 3665615, 3425453, 2639578, 2200600]⟩,
⟨50208,104750518634,17487922606,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 130516502, 69859219, 69859219, 69859219, 130516502, 65359085, 51769268, 96052752, 96052752, 143370359, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3971501, 3971501, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2983966, 5749057, 5749057, 5749057, 2983966, 6160099, 7833230, 4129692, 4129692, 2701571, 2231326]⟩,
⟨47855,104833365133,17989851204,0,0,0,0,[113333136, 113333136, 113333136, 113333136, 113333136, 113333136, 96379261, 96379261, 146368272, 146368272, 112416857, 71504468, 71504468, 71504468, 127102515, 71504468, 71504468, 71504468, 127102515, 66898352, 50547255, 95444597, 96610308, 143222929, 170968026],[3469407, 3469407, 3469407, 3469407, 3469407, 3469407, 4115884, 4115884, 2635708, 2635708, 3501280, 5618029, 5618029, 5618029, 3071242, 5618029, 5618029, 5618029, 3071242, 6017927, 8025859, 4155412, 4106112, 2704810, 2225145]⟩,
⟨47901,107197362257,17041446385,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 129133695, 140004744, 107529405, 68395728, 68395728, 68395728, 124626799, 68395728, 68395728, 68395728, 124626799, 63989868, 49661089, 95003582, 95556791, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4227132, 4227132, 3014346, 2775513, 3671292, 5881954, 5881954, 5881954, 3140591, 5881954, 5881954, 5881954, 3140591, 6300729, 8172912, 4174064, 4150667, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 102495650639314458 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 102495650639314458 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 102495650639314458 ≤ 104775271169995922 := by decide +kernel
end p_31_9_1_0_0_v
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

namespace p_31_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12233602841,0,228611133],
![0,0,0,0],
![61478056742,60760831774,1546235766,125041716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119710164],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,465576100920,66224264492,1512332374],
![5704583060815,0,0,0],
![40468374804291,0,0,0],
![0,993986632472,68210149603,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828380432,105063777730,17717054098,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,131187545581,17045238949,402137096]
    | 3 => ![414342955154,121167044365,19312632633,437540783]
    | 4 => ![414342955154,131187545581,17045238949,437540783]
    | 5 => ![1380180869925,104768317828,17491781684,538619875]
    | 7 => ![1510947868519,105763286668,18249948422,477101402]
    | 9 => ![1354109289192,104968402831,20655888659,553174171]
    | 10 => ![1509746511832,105744241752,18235437729,477507738]
    | 12 => ![1289632427342,105584979042,20346444243,589168706]
    | 13 => ![1520035165734,105907372244,19207942030,474028096]
    | 15 => ![1956093151690,104768317828,17491781684,498330630]
    | 16 => ![2590777768102,132511820780,37855250230,274012940]
    | 17 => ![1514715428939,104768317828,17491781684,498330630]
    | 18 => ![1571844872327,105673852309,18181818090,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391375,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88389824, 94202088, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4505742, 4212046, 2734895, 2239589]⟩,
⟨67524,121146581292,19308416734,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87963737, 96720411, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4527272, 4101456, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391375,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87963737, 94202088, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4527272, 4212046, 2737165, 2239589]⟩,
⟨52162,104750518634,17487918050,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93812132, 94698049, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4231751, 4186985, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 95417334, 95540121, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 3878111, 6209344, 6209344, 6209344, 3642569, 6209344, 6209344, 6209344, 3642569, 6651982, 7951041, 4156565, 4151372, 2697467, 2222382]⟩,
⟨51492,104950571133,20651514005,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 93492096, 98212323, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5517655, 5517655, 5517655, 4066478, 5517655, 5517655, 5517655, 4066478, 5910851, 8619093, 4247922, 4038361, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451828,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 95402587, 95524004, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 3881273, 6214229, 6214229, 6214229, 3645449, 6214229, 6214229, 6214229, 3645449, 6657114, 7955712, 4157189, 4152054, 2697546, 2222411]⟩,
⟨51440,105567047185,20342112507,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 92700623, 97868633, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5598424, 5598424, 5598424, 4267513, 5598424, 5598424, 5598424, 4267513, 5997014, 8924853, 4287916, 4052896, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759573,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 95528884, 96604134, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3691878, 5916134, 5916134, 5916134, 3620786, 5916134, 5916134, 5916134, 3620786, 6336898, 7915709, 4151848, 4106374, 2696873, 2222158]⟩,
⟨49350,104750518634,17487929982,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 94698049, 94698049, 144881815, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 6504929, 4186985, 4186985, 2668365, 2231326]⟩,
⟨29424,132489514813,37848176416,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 178529297, 178529297, 202924353, 202924353, 182765721, 129133695, 129133695, 129133695, 182765721, 129133695, 129133695, 129133695, 182765721, 120815265, 77656644, 108672565, 117315114, 146770511, 173395049],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2133779, 2133779, 1839006, 1839006, 2082589, 3014346, 3014346, 3014346, 2082589, 3014346, 3014346, 3014346, 2082589, 3247357, 5158280, 3631527, 3345401, 2626871, 2195818]⟩,
⟨50208,104750518634,17487922659,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 104378338, 104378338, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 108614762, 62394813, 62394813, 62394813, 108614762, 58375513, 51114824, 94698049, 94698049, 143568362, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3780903, 3780903, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3633537, 6464554, 6464554, 6464554, 3633537, 6920120, 7936392, 4186985, 4186985, 2697221, 2231326]⟩,
⟨47855,105655906016,18177856516,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 95464450, 95464450, 143738368, 171222868],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3643961, 3643961, 2943680, 2943680, 3892957, 6232278, 6232278, 6232278, 3496596, 6232278, 6232278, 6232278, 3496596, 6676078, 7714266, 4154573, 4154573, 2693486, 2222065]⟩,
⟨54277,105045930540,17713118972,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 94875756, 94948252, 143425860, 170706669],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 3917147, 3917147, 3162613, 3162613, 3994235, 6388724, 6388724, 6388724, 3748325, 6388724, 6388724, 6388724, 3748325, 6840449, 8125705, 4179470, 4176404, 2700352, 2228303]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 102560939276578260 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 102560939276578260 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 102560939276578260 ≤ 104886594637689370 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12179310018,0,228611133],
![0,0,0,0],
![61478056742,60238972843,1817156145,125041716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1091895410],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11435553712,0,289307265],
![0,0,0,0],
![496111202867,466229998945,65953344114,1535110370],
![5708757008870,0,0,0],
![40464200856237,0,0,0],
![0,994028004618,68228344464,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707541238,107269851814,17027043964,546044231]
  | some i => match i.val with
    | 1 => ![449053940903,131267955799,17027043889,402136946]
    | 3 => ![414342921106,121241481679,19295789626,437540783]
    | 4 => ![414342921106,131267955799,17027043889,437540783]
    | 5 => ![1380180889294,104822610651,17473586623,536289747]
    | 7 => ![1510947868519,105763286668,18249948422,477101402]
    | 9 => ![1354109258888,105022695654,20655888724,550844043]
    | 10 => ![1509746511832,105744241752,18235437682,477507738]
    | 12 => ![1289632427689,105639271040,20346444248,586838578]
    | 13 => ![1520035165734,105907372244,19207942005,474028096]
    | 15 => ![1667504975559,104768360006,17491781684,498330630]
    | 16 => ![2132436997672,120696069856,37531078488,328260113]
    | 17 => ![1448177630601,104768360006,17491781684,498330630]
    | 18 => ![1419209663519,104770589565,17985243003,516943181]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245851892,17023199270,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88441061, 94181879, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4503153, 4213067, 2734895, 2239589]⟩,
⟨67524,121221006514,19291576463,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88014973, 96701704, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4524683, 4102247, 2737165, 2239589]⟩,
⟨67524,131245851892,17023199270,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88014973, 94181879, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4524683, 4213067, 2737165, 2239589]⟩,
⟨52162,104804802637,17469725945,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 99344049, 63223091, 63223091, 63223091, 99344049, 63223091, 63223091, 63223091, 99344049, 59150436, 47796436, 93863369, 94677840, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 3990498, 6379483, 6379483, 6379483, 3990498, 6379483, 6379483, 6379483, 3990498, 6830739, 8497238, 4229162, 4188006, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 103397413, 65767526, 65767526, 65767526, 108355132, 65767526, 65767526, 65767526, 108355132, 61530965, 51021891, 95468570, 95540121, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 3819074, 6120616, 6120616, 6120616, 3642569, 6120616, 6120616, 6120616, 3642569, 6556167, 7951041, 4154399, 4151372, 2697467, 2222382]⟩,
⟨51492,105004855137,20651514070,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 73652714, 73652714, 73652714, 97547466, 73652714, 73652714, 73652714, 97547466, 68908211, 47153362, 93543332, 98212323, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5446942, 5446942, 5446942, 4066478, 5446942, 5446942, 5446942, 4066478, 5835416, 8619093, 4245333, 4038361, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451781,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 103322645, 65719969, 65719969, 65719969, 108272346, 65719969, 65719969, 65719969, 108272346, 61486472, 50992258, 95453823, 95524004, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 3822236, 6124934, 6124934, 6124934, 3645449, 6124934, 6124934, 6124934, 3645449, 6561299, 7955712, 4155022, 4152054, 2697546, 2222411]⟩,
⟨51440,105621330364,20342112512,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 72638546, 72638546, 72638546, 93104397, 72638546, 72638546, 72638546, 93104397, 67959373, 45562996, 92751860, 97868633, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5527711, 5527711, 5527711, 4267513, 5527711, 5527711, 5527711, 4267513, 5921578, 8924853, 4285327, 4052896, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759548,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 108333558, 68907238, 68907238, 68907238, 108981339, 68907238, 68907238, 68907238, 108981339, 64468426, 51246037, 95580121, 96604134, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3643319, 5835504, 5835504, 5835504, 3620786, 5835504, 5835504, 5835504, 3620786, 6251577, 7915709, 4149681, 4106374, 2696873, 2222158]⟩,
⟨49350,104750560804,17487929982,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105227039, 105227039, 129538492, 129538492, 99490892, 63282723, 63282723, 63282723, 119143414, 63282723, 63282723, 63282723, 119143414, 59206226, 54883481, 94698049, 94698049, 144023034, 170476674],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3751381, 3751381, 3005453, 3005453, 3984288, 6373358, 6373358, 6373358, 3294188, 6373358, 6373358, 6373358, 3294188, 6824304, 7376043, 4186985, 4186985, 2687232, 2231082]⟩,
⟨29424,120675683290,37524057333,0,0,0,0,[172794065, 172794065, 172794065, 172794065, 172794065, 172794065, 146945235, 146945235, 170456466, 170456466, 151181659, 128959169, 128959169, 128959169, 146945235, 128959169, 128959169, 128959169, 146945235, 120651981, 66351349, 103097532, 116955067, 145406579, 172461937],[2203080, 2203080, 2203080, 2203080, 2203080, 2203080, 2623032, 2623032, 2231326, 2231326, 2552452, 3019235, 3019235, 3019235, 2623032, 3019235, 3019235, 3019235, 2623032, 3251931, 6067600, 3831757, 3355487, 2656836, 2207093]⟩,
⟨50208,104750560804,17487922659,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 122329315, 122329315, 99490892, 63282723, 63282723, 63282723, 104029672, 63282723, 63282723, 63282723, 104029672, 59206226, 49473623, 94698049, 94698049, 143370359, 170476674],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3971501, 3971501, 3204946, 3204946, 3984288, 6373358, 6373358, 6373358, 3793032, 6373358, 6373358, 6373358, 3793032, 6824304, 8205380, 4186985, 4186985, 2701571, 2231082]⟩,
⟨47855,104752790001,17981313362,0,0,0,0,[115000349, 113333136, 115000349, 115000349, 115000349, 115000349, 97797070, 97797070, 119981994, 119981994, 102033495, 64899985, 64899985, 64899985, 102033495, 64899985, 64899985, 64899985, 102033495, 60719309, 48759105, 94342457, 95246121, 143284156, 171009914],[3411412, 3469407, 3411412, 3411412, 3411412, 3411412, 4055922, 4055922, 3270698, 3270698, 3876757, 6207252, 6207252, 6207252, 3876757, 6207252, 6207252, 6207252, 3876757, 6649784, 8329130, 4204953, 4163806, 2703465, 2224639]⟩,
⟨47901,107251646260,17023254408,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 115403567, 115403567, 97096292, 61759600, 61759600, 61759600, 98139970, 61759600, 61759600, 61759600, 98139970, 57781219, 47365444, 93648878, 94181879, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4227132, 4227132, 3398946, 3398946, 4085559, 6529796, 6529796, 6529796, 4041420, 6529796, 6529796, 6529796, 4041420, 6996609, 8578906, 4240000, 4213067, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 101263129740723243 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 101263129740723243 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 101263129740723243 ≤ 103542750271404707 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![1383874241574,118246341808,7041243977,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825217315],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182377],
![0,0,0,0],
![0,457713250295,79164340730,1328393563],
![8493376447025,0,0,0],
![38573923764408,0,0,0],
![0,914318123722,54603124626,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717054278,492023403]
  | some i => match i.val with
    | 1 => ![449053918085,129214098833,17491781423,402136969]
    | 3 => ![414342916038,120959148601,19359678349,437540770]
    | 4 => ![414342916038,129214098833,17491781423,437540770]
    | 5 => ![1380180865694,104768172744,17491781526,524693522]
    | 7 => ![1510947868519,105763286668,18249948602,477101760]
    | 9 => ![1354109254038,103731874962,20655888596,535643274]
    | 10 => ![1509746511832,105744241752,18235437937,477507822]
    | 12 => ![1289632429170,104978567957,20346444384,562722740]
    | 13 => ![1520035165734,105907372244,19207942058,474028096]
    | 15 => ![1956093151690,104768172744,17491781526,498330560]
    | 16 => ![2860102680714,144887886060,34444414511,274012940]
    | 17 => ![1644777436443,104768172744,17491781526,498330560]
    | 18 => ![1612869289672,105673852309,18181817983,479009620]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129192328563,17487861311,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 111504922, 115173298, 147760845, 175818840],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 3533002, 3405396, 2609444, 2166531]⟩,
⟨67524,120938719300,19355454808,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 177116747, 177116747, 136032936, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 117247913, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2150848, 2150848, 2862772, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3545153, 3347284, 2611164, 2166531]⟩,
⟨67524,129192328563,17487861311,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 111155610, 115173298, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 3545153, 3405396, 2611164, 2166531]⟩,
⟨52162,104750373573,17487917893,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 129133695, 75224606, 74701164, 115173298, 115173298, 149075332, 175818840],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 3014346, 5326588, 5363443, 3405396, 3405396, 2587544, 2166531]⟩,
⟨53724,105745325847,18245957629,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 116015371, 116015371, 149464469, 176660912],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2244398, 2244398, 2988394, 4820301, 4820301, 4820301, 2471240, 4820301, 4820301, 4820301, 2471240, 5165705, 5139596, 3381809, 3381809, 2581061, 2156356]⟩,
⟨51492,103714244132,20651513942,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 115173298, 115173298, 148997748, 176735714],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2045772, 2045772, 2716040, 4396728, 4396728, 4396728, 2295133, 4396728, 4396728, 4396728, 2295133, 4699050, 5414658, 3405396, 3405396, 2588836, 2155452]⟩,
⟨54930,105726284024,18231452036,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 115999254, 115999254, 149460894, 176644796],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2246020, 2246020, 2990037, 4823130, 4823130, 4823130, 2472732, 4823130, 4823130, 4823130, 2472732, 5168784, 5141647, 3382260, 3382260, 2581120, 2156550]⟩,
⟨51440,104960734608,20342112648,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 170456466, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 115038970, 117548145, 148805878, 176604449],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2070857, 2231326, 2751069, 4494982, 4494982, 4494982, 2354748, 4494982, 4494982, 4494982, 2354748, 4755507, 5541315, 3410069, 3338874, 2592033, 2157038]⟩,
⟨59598,105889388017,19203759601,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 117079384, 117079384, 149491511, 177073514],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2163148, 2163148, 2879949, 4633484, 4633484, 4633484, 2372758, 4633484, 4633484, 4633484, 2372758, 4963223, 5124084, 3352004, 3352004, 2580610, 2151370]⟩,
⟨49350,104750373573,17487929825,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 115173298, 115173298, 150789133, 175818840],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4479637, 3405396, 3405396, 2558991, 2166531]⟩,
⟨29424,144863569674,34437894767,0,0,0,0,[202924353, 202924353, 231078418, 202924353, 202924353, 231078418, 173403768, 173403768, 250671240, 202924353, 202924353, 135964272, 135964272, 135964272, 202924353, 135964272, 135964272, 135964272, 146945235, 127205838, 111204456, 130843307, 134002056, 153479287, 179801689],[1839006, 1839006, 1607054, 1839006, 1839006, 1607054, 2195713, 2195713, 1445636, 1839006, 1839006, 2864281, 2864281, 2864281, 1839006, 2864281, 2864281, 2864281, 2623032, 3068348, 3543454, 2976787, 2907390, 2514172, 2118405]⟩,
⟨50208,104750373573,17487922502,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 115173298, 115173298, 149862719, 175818840],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3725969, 3725969, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4919143, 3405396, 3405396, 2574426, 2166531]⟩,
⟨47855,105655906016,18177856409,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 115939700, 115939700, 149767767, 176585242],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2252013, 2252013, 2996107, 4833587, 4833587, 4833587, 2478244, 4833587, 4833587, 4833587, 2478244, 5180162, 4965973, 3383928, 3383928, 2576007, 2157270]⟩,
⟨54277,105045930540,17713119152,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 115423502, 115423502, 149333178, 176069043],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2303960, 2303960, 3058171, 4924220, 4924220, 4924220, 2526022, 4924220, 4924220, 4924220, 2526022, 5278785, 5214907, 3398388, 3398388, 2583248, 2163507]⟩]  -- adjusted tangent
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 109730025816717978 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 109730025816717978 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 109730025816717978 ≤ 112055681177829088 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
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
![0,490586205840,74851204469,1454985645],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,909242974512,61746362759,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226101955,117022672971,20487773036,421925588]
  | some i => match i.val with
    | 1 => ![449053907347,131298626201,17020103989,402137066]
    | 3 => ![414342921272,131298635088,17020103989,437540770]
    | 4 => ![414342921272,131298635088,17020103989,437540770]
    | 5 => ![1842476007501,117920590773,18233870048,532512392]
    | 7 => ![2032392764441,116494077173,20113360133,430148001]
    | 9 => ![1845116530814,117507975544,24199667768,488895268]
    | 10 => ![2029779504400,116457573223,20087497055,430716798]
    | 12 => ![1706725617109,117988524342,24488136468,532496032]
    | 13 => ![2017632727974,116288107355,19967288192,434543322]
    | 15 => ![2904606603339,115336791387,19293566029,448152242]
    | 16 => ![4001620455544,139731480678,47327142267,274012940]
    | 17 => ![2497025768348,115336791387,19293566029,448152242]
    | 18 => ![2478231279293,116410769331,20054354552,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260498,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 102526396, 107239528, 147760845, 175818840],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 3855911, 3681376, 2609444, 2166531]⟩,
⟨67524,131276526197,17016260498,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107239528, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 3870684, 3681376, 2611164, 2166531]⟩,
⟨67524,131276526197,17016260498,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107239528, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 3870684, 3681376, 2611164, 2166531]⟩,
⟨52162,117900655067,18229885867,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153741931, 153741931, 118080127, 75106676, 75106676, 75106676, 139308715, 75106676, 75106676, 75106676, 139308715, 70268515, 61916512, 108436597, 108587620, 149508516, 177085148],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2509796, 2509796, 3323972, 5334749, 5334749, 5334749, 2790804, 5334749, 5334749, 5334749, 2790804, 5716460, 6513680, 3639735, 3634482, 2580327, 2151230]⟩,
⟨53724,116474373196,20109066460,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166350935, 166350935, 127764362, 81266484, 81266484, 81266484, 149848420, 81266484, 81266484, 81266484, 149848420, 76031527, 66600940, 110347813, 110675110, 150073671, 177471790],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2299726, 2299726, 3052703, 4916831, 4916831, 4916831, 2574664, 4916831, 4916831, 4916831, 2574664, 5270745, 6044935, 3573253, 3561867, 2570911, 2146558]⟩,
⟨51492,117488106865,24194717447,0,0,0,0,[122501437, 122501437, 122501437, 122501437, 122501437, 122501437, 103876526, 103876526, 166835017, 166835017, 139455253, 94658879, 94658879, 94658879, 139455253, 94658879, 94658879, 94658879, 139455253, 88561221, 61981641, 108463169, 115213644, 149516374, 177090524],[3200125, 3200125, 3200125, 3200125, 3200125, 3200125, 3798812, 3798812, 2291661, 2291661, 2787585, 4188964, 4188964, 4188964, 2787585, 4188964, 4188964, 4188964, 2787585, 4497081, 6506990, 3638811, 3404266, 2580196, 2151165]⟩,
⟨54930,116437875177,20083210298,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 166177427, 166177427, 127631101, 81181721, 81181721, 81181721, 149703387, 81181721, 81181721, 81181721, 149703387, 75952224, 66536480, 110321514, 110646385, 150065894, 177466470],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2302617, 2302617, 3056436, 4921875, 4921875, 4921875, 2577080, 4921875, 4921875, 4921875, 2577080, 5276233, 6050788, 3574167, 3562867, 2571041, 2146622]⟩,
⟨51440,117968577601,24483131937,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 107070480, 115534037, 149104550, 176808781],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2444738, 2444738, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 4452386, 4452386, 2956316, 4452386, 6897903, 3687256, 3395292, 2587057, 2154569]⟩,
⟨59598,116268436837,19962982383,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165370977, 165370977, 127011714, 80787751, 80787751, 80787751, 149029285, 80787751, 80787751, 80787751, 146945235, 75583632, 66236872, 110199276, 110512873, 150029748, 177441741],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2316052, 2316052, 3073786, 4945316, 4945316, 4945316, 2588311, 4945316, 4945316, 4945316, 2623032, 5301742, 6077995, 3578420, 3567511, 2571643, 2146921]⟩,
⟨49350,115317275404,19289421638,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 88114693, 109764591, 109764591, 152669207, 178343903],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2391354, 2391354, 3171025, 5094400, 5094400, 5094400, 2606403, 5094400, 5094400, 5094400, 2606403, 5457685, 4519644, 3593540, 3593540, 2527668, 2136020]⟩,
⟨29424,139708001919,47318529798,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 208239999, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 130165022, 140900604, 155933703, 181480840],[1839006, 1839006, 1839006, 1839006, 1795212, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 3405396, 2991688, 2755831, 2473281, 2098115]⟩,
⟨50208,115317275404,19289414315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 146945235, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 78061434, 109764591, 109764591, 151456327, 178343903],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2391354, 2623032, 3171025, 5094400, 5094400, 5094400, 2606403, 5094400, 5094400, 5094400, 2606403, 5457685, 5130266, 3593540, 3593540, 2547875, 2136020]⟩,
⟨47855,116391078887,20050088796,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 165955082, 165955082, 127460331, 81073100, 81073100, 81073100, 152637681, 81073100, 81073100, 81073100, 152637681, 75850600, 77597854, 110609575, 110609575, 151400398, 178379450],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2306321, 2306321, 3061220, 4928338, 4928338, 4928338, 2528194, 4928338, 4928338, 4928338, 2528194, 5283266, 5162348, 3564147, 3564147, 2548807, 2135590]⟩,
⟨60285,117002883127,20483356274,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 168862773, 168862773, 129693558, 82493579, 82493579, 82493579, 151948033, 82493579, 82493579, 82493579, 151948033, 77179575, 67534125, 110728547, 111090959, 150186255, 177548813],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2257878, 2257878, 3002046, 4843817, 4843817, 4843817, 2539683, 4843817, 4843817, 4843817, 2539683, 5191295, 5960194, 3560009, 3547402, 2569035, 2145627]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 115077044965355605 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 115077044965355605 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 115077044965355605 ≤ 117469961333573064 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14619354095,0,200583871],
![0,0,0,0],
![641099344983,93168621634,4642592851,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907842937],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8380220434,0,238108784],
![0,0,0,0],
![0,488505304784,74665972200,1447347449],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,910529437800,61931595028,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1823403170690,116388870251,18092013696,532072808]
  | some i => match i.val with
    | 1 => ![449053907347,131120848650,17060330691,402137066]
    | 3 => ![414342921272,131120857538,17060330691,437540770]
    | 4 => ![414342921272,131120857538,17060330691,437540770]
    | 5 => ![1842475977301,115922577763,18233870232,521458354]
    | 7 => ![2032392764441,116494171849,20113360041,430148001]
    | 9 => ![1843575769859,117586196185,24222185916,481540998]
    | 10 => ![2029779504400,116457573223,20087497077,430716066]
    | 12 => ![1707127861572,116815054981,24533304038,524529518]
    | 13 => ![2017632727974,116287857945,19967288261,433355907]
    | 15 => ![2331980190251,115481113395,18414863370,508937693]
    | 16 => ![3275574459008,137513923576,40681319177,274012940]
    | 17 => ![1949555070213,115336941799,19293566153,448152101]
    | 18 => ![1884704514215,115691803752,19889892076,468583038]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131098768639,17056480666,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 102526396, 107033796, 147760845, 175818840],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3055404, 3055404, 3699587, 5647955, 5647955, 5647955, 3699587, 5647955, 5647955, 5647955, 3699587, 6049852, 8566579, 3855911, 3688532, 2609444, 2166531]⟩,
⟨67524,131098777525,17056480666,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 115173298, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107033796, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3405396, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 3870684, 3688532, 2611164, 2166531]⟩,
⟨67524,131098777525,17056480666,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107033796, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 3119958, 3119958, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 6049852, 8728814, 3870684, 3688532, 2611164, 2166531]⟩,
⟨52162,115902966623,18229886050,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153472061, 153472061, 117872856, 74974837, 74974837, 74974837, 139308715, 74974837, 74974837, 74974837, 139308715, 70145170, 61916512, 108337210, 108337210, 149508516, 177085148],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2514293, 2514293, 3329778, 5343873, 5343873, 5343873, 2790804, 5343873, 5343873, 5343873, 2790804, 5726283, 6513680, 3643192, 3643192, 2580327, 2151230]⟩,
⟨53724,116474467857,20109066368,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166081065, 166081065, 127557091, 81134646, 81134646, 81134646, 149848420, 81134646, 81134646, 81134646, 149848420, 75908181, 66600940, 110347813, 110424700, 150073671, 176872358],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2304222, 2304222, 3058509, 4924676, 4924676, 4924676, 2574664, 4924676, 4924676, 4924676, 2574664, 5279281, 6044935, 3573253, 3570578, 2570911, 2153801]⟩,
⟨51492,117566314800,24217231937,0,0,0,0,[122399145, 122399145, 122399145, 122399145, 122399145, 122399145, 103791022, 103791022, 166732726, 166732726, 139369749, 94600841, 94600841, 94600841, 139369749, 94600841, 94600841, 94600841, 139369749, 88506922, 61943639, 108447664, 114988244, 149511789, 177087387],[3202990, 3202990, 3202990, 3202990, 3202990, 3202990, 3802428, 3802428, 2293365, 2293365, 2789463, 4191897, 4191897, 4191897, 2789463, 4191897, 4191897, 4191897, 2789463, 4499825, 6510894, 3639350, 3411834, 2580272, 2151202]⟩,
⟨54930,116437875177,20083210320,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165907557, 165907557, 127423830, 81049883, 81049883, 81049883, 149703387, 81049883, 81049883, 81049883, 149703387, 75828878, 66536480, 110321514, 110395975, 150065894, 177466470],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2307113, 2307113, 3062242, 4929719, 4929719, 4929719, 2577080, 4929719, 4929719, 4929719, 2577080, 5284769, 6050788, 3574167, 3571577, 2571041, 2146622]⟩,
⟨51440,116795298863,24528292170,0,0,0,0,[113340054, 113340054, 113340054, 113340054, 113340054, 113340054, 96218644, 96218644, 157673635, 157673635, 131797371, 89460892, 89460892, 89460892, 131797371, 89460892, 89460892, 89460892, 131797371, 89460892, 58578054, 107074527, 115333793, 149105747, 176809600],[3469166, 3469166, 3469166, 3469166, 3469166, 3469166, 4122677, 4122677, 2444293, 2444293, 2955826, 4451620, 4451620, 4451620, 2955826, 4451620, 4451620, 4451620, 2955826, 4451620, 6896758, 3687115, 3400901, 2587037, 2154559]⟩,
⟨59598,116268187467,19962982452,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165101107, 165101107, 126804443, 80655912, 80655912, 80655912, 149029285, 80655912, 80655912, 80655912, 149029285, 75460286, 66236872, 110199276, 110262463, 150029748, 177441741],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2320548, 2320548, 3079592, 4953161, 4953161, 4953161, 2588311, 4953161, 4953161, 4953161, 2588311, 5310278, 6077995, 3578420, 3576222, 2571643, 2146921]⟩,
⟨49350,115461573969,18410861719,0,0,0,0,[123540363, 123540363, 123540363, 123540363, 123540363, 123540363, 113626612, 113626612, 154686295, 154686295, 118805438, 75568021, 75568021, 75568021, 142273179, 75568021, 75568021, 75568021, 142273179, 70700142, 73990470, 108538233, 108538233, 150965184, 177323277],[3171023, 3171023, 3171023, 3171023, 3171023, 3171023, 3459198, 3459198, 2494063, 2494063, 3303655, 5302822, 5302822, 5302822, 2725676, 5302822, 5302822, 5302822, 2725676, 5682085, 5420043, 3636200, 3636200, 2556058, 2148352]⟩,
⟨29424,137490805047,40673786284,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 183261834, 202924353, 202924353, 170456466, 148543721, 148543721, 148543721, 170456466, 148543721, 148543721, 148543721, 202924353, 138974953, 97264871, 122858499, 133268887, 153773134, 175818840],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2076595, 1839006, 1839006, 2231326, 2596401, 2596401, 2596401, 2231326, 2596401, 2596401, 2596401, 1839006, 2798137, 4078430, 3190123, 2923497, 2509277, 2166531]⟩,
⟨50208,115317425793,19289414439,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 160581283, 160581283, 123333031, 78447867, 78447867, 78447867, 145251222, 78447867, 78447867, 78447867, 145251222, 73394477, 64557691, 109514181, 109514181, 149827162, 177303145],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3596744, 3596744, 2395850, 2395850, 3176831, 5103523, 5103523, 5103523, 2660249, 5103523, 5103523, 5103523, 2660249, 5467508, 6242408, 3602251, 3602251, 2575018, 2148595]⟩,
⟨47855,115672230101,19885653036,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 164581877, 164581877, 126405653, 80402256, 80402256, 80402256, 141652248, 80402256, 80402256, 80402256, 141652248, 75222969, 62958108, 108861561, 110176501, 149634180, 177171119],[3126502, 3126502, 3126502, 3126502, 3126502, 3126502, 3721935, 3721935, 2329199, 2329199, 3090763, 4968271, 4968271, 4968271, 2739317, 4968271, 4968271, 4968271, 2739317, 5326701, 6406699, 3624952, 3579212, 2578233, 2150191]⟩,
⟨47901,116369183364,18088051142,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 152520384, 152520384, 117141929, 74509920, 74509920, 74509920, 138250243, 74509920, 74509920, 74509920, 138250243, 69710201, 61446068, 108179654, 108179654, 147657552, 176964698],[3240506, 3240506, 3240506, 3240506, 3240506, 3240506, 3849774, 3849774, 2530148, 2530148, 3350252, 5378674, 5378674, 5378674, 2814058, 5378674, 5378674, 5378674, 2814058, 5762589, 6565959, 3648673, 3648673, 2611164, 2152685]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 111735335714401442 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 111735335714401442 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 111735335714401442 ≤ 114014956245082906 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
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
![214209976015,1451793346637,136972825586,1488616336],
![7914060014215,0,0,0],
![39411633701044,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773014,421925588]
  | some i => match i.val with
    | 1 => ![449053938145,131298626203,17020103928,402137289]
    | 3 => ![414342953615,131298635088,17020103928,437540770]
    | 4 => ![414342953615,131298635088,17020103928,437540770]
    | 5 => ![1842475970507,116840713189,18233869987,543458285]
    | 7 => ![2032392774093,116494077173,20113360340,430148001]
    | 9 => ![1829049468123,118323696759,24434496608,494462393]
    | 10 => ![2029779504400,116457573223,20087496981,430716066]
    | 12 => ![1706725617109,117583155950,24678348031,541317053]
    | 13 => ![2017632727974,116287857945,19967288192,433355907]
    | 15 => ![2936342998656,116840453964,18233870108,543458285]
    | 16 => ![3894582651205,165659893781,49908746715,332468804]
    | 17 => ![2352126691041,115336712929,19293566046,448151568]
    | 18 => ![2436715054119,116410769331,20054354441,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517313,17016260437,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 94698049, 170456466, 145283841, 173368310],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 4186985, 2231326, 2659532, 2196141]⟩,
⟨67524,131276526197,17016260437,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4204636, 2196136, 2661802, 2196141]⟩,
⟨67524,131276526197,17016260437,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4204636, 2196136, 2661802, 2196141]⟩,
⟨52162,116820952903,18229885806,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 100608249, 174716837, 147031512, 174634618],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6040864, 6040864, 6040864, 3805009, 6040864, 6040864, 6040864, 3805009, 6468886, 7893490, 3937033, 2179847, 2621595, 2180840]⟩,
⟨53724,116474373196,20109066667,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 102519466, 176804328, 147596667, 175021260],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5514408, 5514408, 5514408, 3436829, 5514408, 5514408, 5514408, 3436829, 5907387, 7216670, 3856204, 2154623, 2612179, 2176168]⟩,
⟨51492,118303695571,24429508141,0,0,0,0,[121434697, 121434697, 121434697, 121434697, 121434697, 121434697, 102984852, 102984852, 123204248, 123204248, 102984852, 86967597, 86967597, 86967597, 102984852, 86967597, 86967597, 86967597, 102984852, 81365387, 51055811, 100473130, 181603678, 146991557, 174607284],[3230006, 3230006, 3230006, 3230006, 3230006, 3230006, 3836522, 3836522, 3180438, 3180438, 3836522, 4577607, 4577607, 4577607, 3836522, 4577607, 4577607, 4577607, 3836522, 4910946, 7945694, 3942747, 2096631, 2622260, 2181170]⟩,
⟨54930,116437875177,20083210224,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 102493166, 176775602, 147588890, 175015940],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5521159, 5521159, 5521159, 3441874, 5521159, 5521159, 5521159, 3441874, 5914589, 7224967, 3857316, 2154970, 2612308, 2176232]⟩,
⟨51440,117563275059,24673312602,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 99242133, 181874516, 146627546, 174358251],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4537224, 4537224, 4537224, 4123621, 4537224, 4537224, 4537224, 4123621, 4866456, 8453916, 3994808, 2093358, 2630011, 2184180]⟩,
⟨59598,116268187467,19962982383,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 102370928, 146945235, 147552744, 174991211],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5552534, 5552534, 5552534, 3465322, 5552534, 5552534, 5552534, 3465322, 5948060, 7263528, 3862486, 2623032, 2612911, 2176531]⟩,
⟨49350,116820693720,18229897858,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 111616317, 170456466, 150286644, 174716402],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 2854212, 2854212, 3766996, 6040864, 6040864, 6040864, 3116830, 6040864, 6040864, 6040864, 3116830, 6468886, 5109052, 3529127, 2231326, 2567363, 2179852]⟩,
⟨29424,165632203102,49899714879,0,0,0,0,[250671240, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 250671240, 217614588, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 217614588, 159476139, 102003618, 121259507, 146945235, 153138176, 178812397],[1445636, 2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1445636, 1717978, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1717978, 2414262, 3878020, 3234913, 2623032, 2519855, 2130359]⟩,
⟨50208,115317196960,19289414332,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 105737090, 175893808, 148548132, 175672190],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2698024, 2698024, 3577062, 5728384, 5728384, 5728384, 2951072, 5728384, 5728384, 5728384, 2951072, 6135652, 6304014, 3733638, 2165625, 2596327, 2168303]⟩,
⟨47855,116391078887,20050088685,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 106588340, 176738792, 148799850, 175844399],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2594868, 2594868, 3440702, 5529809, 5529809, 5529809, 2847938, 5529809, 5529809, 5529809, 2847938, 5923817, 6095482, 3704027, 2155415, 2592133, 2166222]⟩,
⟨60285,117002883127,20483356252,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 102900199, 177220176, 147709251, 175098283],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2792830, 2792830, 3371895, 5416682, 5416682, 5416682, 3371895, 5416682, 5416682, 5416682, 3371895, 5803135, 7096564, 3840102, 2149598, 2610303, 2175238]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 111666390675414885 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 111666390675414885 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 111666390675414885 ≤ 114059307043632344 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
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
![78139656496,515191475846,70307042444,1559804053],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,908438683526,67515861940,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481890227,115349788563,19302738193,447950012]
  | some i => match i.val with
    | 1 => ![449053924003,131133641802,17057435943,402137716]
    | 3 => ![414342916038,131133650690,17057435943,437540770]
    | 4 => ![414342916038,131133650690,17057435943,437540770]
    | 5 => ![1842475970507,117624383916,18233870099,544342423]
    | 7 => ![2032392774093,116494077173,20113360000,430148001]
    | 9 => ![1880039993983,115734991764,23689248891,474931342]
    | 10 => ![2029779504400,116457573223,20087497062,430716066]
    | 12 => ![1706725617109,116831642252,24678348000,541317480]
    | 13 => ![2017632727974,116287857945,19967288196,433355907]
    | 15 => ![2455378271727,115336716599,19293566388,448151977]
    | 16 => ![3310657098679,141177759628,44503103829,332468804]
    | 17 => ![2086403142376,115336716599,19293566069,448151977]
    | 18 => ![2057753670156,116410769331,20054354602,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131111559713,17053586388,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 96323350, 100831526, 147760845, 175818840],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 3949347, 3949347, 4762885, 5998452, 5998452, 5998452, 4762885, 5998452, 5998452, 5998452, 4762885, 6424006, 10405782, 4118248, 3927590, 2609444, 2166531]⟩,
⟨67524,131111568599,17053586388,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 95974038, 100831526, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4133021, 3927590, 2611164, 2166531]⟩,
⟨67524,131111568599,17053586388,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 95974038, 100831526, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4046810, 4046810, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6424006, 10645157, 4133021, 3927590, 2611164, 2166531]⟩,
⟨52162,117604496328,18229885917,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111574116, 70968441, 70968441, 70968441, 116446479, 70968441, 70968441, 70968441, 116446479, 66396854, 53682636, 102138155, 102138155, 149508516, 177085148],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2790801, 2790801, 3530595, 5660718, 5660718, 5660718, 3369733, 5660718, 5660718, 5660718, 3369733, 6063468, 7547527, 3872330, 3872330, 2580327, 2151230]⟩,
⟨53724,116474373196,20109066327,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121258351, 77128249, 77128249, 77128249, 126986184, 77128249, 77128249, 77128249, 126986184, 72159865, 58367065, 104144767, 104225645, 150073671, 177471790],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2540186, 2540186, 3234946, 5194847, 5194847, 5194847, 3074501, 5194847, 5194847, 5194847, 3074501, 5565833, 6921207, 3789028, 3786215, 2570911, 2146558]⟩,
⟨51492,115715411097,23684381485,0,0,0,0,[124820081, 124820081, 124820081, 124820081, 124820081, 124820081, 105814651, 105814651, 141802799, 141802799, 118531142, 88847805, 88847805, 88847805, 118531142, 88847805, 88847805, 88847805, 118531142, 83124480, 54609176, 102611573, 108197273, 149620299, 177161623],[3135177, 3135177, 3135177, 3135177, 3135177, 3135177, 3730940, 3730940, 2736010, 2736010, 3311338, 4482600, 4482600, 4482600, 3311338, 4482600, 4482600, 4482600, 3311338, 4806278, 7415215, 3852309, 3648060, 2578464, 2150305]⟩,
⟨54930,116437875177,20083210305,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121125090, 77043486, 77043486, 77043486, 126841151, 77043486, 77043486, 77043486, 126841151, 72080562, 58302604, 104118468, 104196920, 150065894, 177466470],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2543077, 2543077, 3238678, 5200713, 5200713, 5200713, 3078564, 5200713, 5200713, 5200713, 3078564, 5572149, 6929504, 3789943, 3787214, 2571041, 2146622]⟩,
⟨51440,116811883441,24673312571,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86157319, 50334258, 100867434, 109295834, 149104550, 176808781],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2988809, 2988809, 3623170, 4463866, 4463866, 4463866, 3623170, 4463866, 4463866, 4463866, 3623170, 4625820, 8059435, 3926071, 3609846, 2587057, 2154569]⟩,
⟨59598,116268187467,19962982387,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120505703, 76649516, 76649516, 76649516, 126167050, 76649516, 76649516, 76649516, 126167050, 71711970, 58002996, 103996230, 104063408, 150029748, 177441741],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2556513, 2556513, 3256028, 5227977, 5227977, 5227977, 3097446, 5227977, 5227977, 5227977, 3097446, 5601503, 6968065, 3794195, 3791858, 2571643, 2146921]⟩,
⟨49350,115317200629,19289421998,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 140152176, 74441470, 74441470, 74441470, 140152176, 69646161, 68800294, 103315126, 103315126, 151332392, 178302440],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3353872, 3353872, 2532483, 2532483, 3353267, 5384125, 5384125, 5384125, 2772273, 5384125, 5384125, 5384125, 2772273, 5768404, 5845216, 3822554, 3822554, 2549940, 2136521]⟩,
⟨29424,141154045930,44494950109,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 185208804, 185208804, 202924353, 202924353, 197925295, 157062776, 157062776, 157062776, 170456466, 157062776, 157062776, 157062776, 197925295, 146945235, 89896336, 117008507, 131314568, 153877533, 180074143],[2231326, 1839006, 1839006, 1839006, 2231326, 2231326, 2053069, 2053069, 1839006, 1839006, 1899411, 2454470, 2454470, 2454470, 2231326, 2454470, 2454470, 2454470, 1899411, 2623032, 4429617, 3353990, 2966433, 2507537, 2115112]⟩,
⟨50208,115317200629,19289414355,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 129983567, 74441470, 74441470, 74441470, 129983567, 69646161, 59699268, 103315126, 103315126, 150234395, 177581747],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3353872, 3353872, 2532483, 2532483, 3353267, 5384125, 5384125, 5384125, 2995675, 5384125, 5384125, 5384125, 2995675, 5768404, 6767437, 3822554, 3822554, 2568233, 2145229]⟩,
⟨47855,116391078887,20050088846,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120954320, 76934865, 76934865, 76934865, 128393623, 76934865, 76934865, 76934865, 128393623, 71978938, 58992609, 104160110, 104160110, 150149140, 177523421],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3391283, 3391283, 2512134, 2512134, 3243462, 5208230, 5208230, 5208230, 3035077, 5208230, 5208230, 5208230, 3035077, 5580242, 6848943, 3788494, 3788494, 2569654, 2145934]⟩,
⟨54277,115330270469,19298545482,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117081552, 74471531, 74471531, 74471531, 122440422, 74471531, 74471531, 74471531, 122440422, 69674285, 56346676, 103320462, 103325313, 149829920, 177305032],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2633262, 2633262, 3351944, 5381731, 5381731, 5381731, 3201834, 5381731, 5381731, 5381731, 3201834, 5765850, 7181243, 3822329, 3822124, 2574972, 2148573]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 111739107035107792 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 111739107035107792 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 111739107035107792 ≤ 114064762396218902 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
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
![214209976015,1452638904146,136972825586,1485200310],
![7914060014215,0,0,0],
![39411633701044,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950481876385,115349862332,19302738288,447950012]
  | some i => match i.val with
    | 1 => ![449053938145,131133641802,17057435854,402137289]
    | 3 => ![414342953615,131133650690,17057435854,437540770]
    | 4 => ![414342953615,131133650690,17057435854,437540770]
    | 5 => ![1842475970507,116863613961,18233870297,543874937]
    | 7 => ![2032392774093,116494077173,20113359973,430148001]
    | 9 => ![1826494998091,116028091780,24471828534,495441083]
    | 10 => ![2029779504400,116457573223,20087497118,430716066]
    | 12 => ![1706725617109,116831594873,24678347902,541317053]
    | 13 => ![2017632727974,116287857945,19967288326,433355907]
    | 15 => ![2487114823764,116863613961,18233869991,543874937]
    | 16 => ![3447324443586,146584843722,42772296248,332468804]
    | 17 => ![2048675080040,115336712929,19293566218,448151540]
    | 18 => ![2026920274658,116411197561,20054354800,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131111559713,17053586299,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 94698049, 173368745, 145283841, 173368310],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 4688500, 4688500, 5647273, 6436517, 6436517, 6436517, 5647273, 6436517, 6436517, 6436517, 5647273, 6890662, 11067780, 4186985, 2196136, 2659532, 2196141]⟩,
⟨67524,131111568599,17053586299,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4204636, 2196136, 2661802, 2196141]⟩,
⟨67524,131111568599,17053586299,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 4825623, 4825623, 5807927, 6436517, 6436517, 6436517, 5807927, 6436517, 6436517, 6436517, 5807927, 6890662, 11334972, 4204636, 2196136, 2661802, 2196141]⟩,
⟨52162,116843849956,18229886115,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66523419, 66523419, 66523419, 103729988, 66523419, 66523419, 66523419, 103729988, 62238165, 51386991, 100608249, 174675374, 147031512, 174634618],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 3155468, 3155468, 3805009, 6051974, 6051974, 6051974, 3805009, 6051974, 6051974, 6051974, 3805009, 6480643, 7893490, 3937033, 2180348, 2621595, 2180840]⟩,
⟨53724,116474373196,20109066300,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72683227, 72683227, 72683227, 114269693, 72683227, 72683227, 72683227, 114269693, 68001176, 56071420, 102519466, 176762864, 147596667, 175021260],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2848014, 2848014, 3436829, 5524152, 5524152, 5524152, 3436829, 5524152, 5524152, 5524152, 3436829, 5917782, 7216670, 3856204, 2155124, 2612179, 2176168]⟩,
⟨51492,116008463501,24466834003,0,0,0,0,[121265112, 121265112, 121265112, 121265112, 121265112, 121265112, 102843098, 102843098, 123034663, 123034663, 102843098, 86967597, 86967597, 86967597, 102843098, 86967597, 86967597, 86967597, 102843098, 81365387, 50992808, 100447425, 181603678, 146983956, 174602083],[3234756, 3234756, 3234756, 3234756, 3234756, 3234756, 3842517, 3842517, 3185189, 3185189, 3842517, 4577607, 4577607, 4577607, 3842517, 4577607, 4577607, 4577607, 3842517, 4910946, 7955626, 3943834, 2096631, 2622387, 2181233]⟩,
⟨54930,116437875177,20083210361,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72598464, 72598464, 72598464, 114124660, 72598464, 72598464, 72598464, 114124660, 67921874, 56006959, 102493166, 170456466, 147588890, 175015940],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2851826, 2851826, 3441874, 5530903, 5530903, 5530903, 3441874, 5530903, 5530903, 5530903, 3441874, 5924983, 7224967, 3857316, 2231326, 2612308, 2176232]⟩,
⟨51440,116811836068,24673312473,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87644440, 87644440, 87644440, 96196324, 87644440, 87644440, 87644440, 96196324, 81998630, 48038613, 99242133, 181833053, 146627546, 174358251],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 3408541, 3408541, 4123621, 4543406, 4543406, 4543406, 4123621, 4543406, 4543406, 4543406, 4123621, 4873267, 8453916, 3994808, 2093859, 2630011, 2184180]⟩,
⟨59598,116268187467,19962982517,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72204494, 72204494, 72204494, 113450558, 72204494, 72204494, 72204494, 113450558, 67553281, 55707351, 102370928, 176600627, 147552744, 174991211],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2869543, 2869543, 3465322, 5562279, 5562279, 5562279, 3465322, 5562279, 5562279, 5562279, 3465322, 5958455, 7263528, 3862486, 2157084, 2612911, 2176531]⟩,
⟨49350,116843849956,18229897742,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136172112, 136172112, 104585782, 66523419, 66523419, 66523419, 125244702, 66523419, 66523419, 66523419, 125244702, 62238165, 67287453, 107095535, 170456466, 148949830, 174674938],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3498047, 3498047, 2859714, 2859714, 3773687, 6051974, 6051974, 6051974, 3123282, 6051974, 6051974, 6051974, 3123282, 6480643, 5982594, 3686384, 2231326, 2589635, 2180353]⟩,
⟨29424,146560251674,42764423687,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 192793347, 192793347, 202924353, 230645176, 170456466, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 192793347, 137479435, 90971683, 116758548, 170456466, 151807224, 177901847],[1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1961422, 1961422, 1839006, 1610624, 2231326, 2623032, 2623032, 2623032, 2231326, 2623032, 2623032, 2623032, 1961422, 2830993, 4375280, 3360991, 2231326, 2542029, 2141361]⟩,
⟨50208,115317196960,19289414504,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110045958, 69996448, 69996448, 69996448, 115173298, 69996448, 69996448, 69996448, 115173298, 65487472, 56473032, 102683321, 175852345, 147645120, 175054408],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2824264, 2824264, 3583753, 5738128, 5738128, 5738128, 3405396, 5738128, 5738128, 5738128, 3405396, 6146912, 7164980, 3849274, 2166126, 2611372, 2175768]⟩,
⟨47855,116391507048,20050089044,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113965986, 113965986, 136341348, 136341348, 113965986, 72489843, 72489843, 72489843, 113965986, 72489843, 72489843, 72489843, 113965986, 67820250, 55936435, 102464393, 176697329, 147580382, 174459541],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3447393, 3447393, 2855996, 2855996, 3447393, 5539553, 5539553, 5539553, 3447393, 5539553, 5539553, 5539553, 3447393, 5934212, 7234043, 3858533, 2155916, 2612450, 2182956]⟩,
⟨54277,115330344227,19298545577,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70026509, 70026509, 70026509, 109723931, 70026509, 70026509, 70026509, 109723931, 65515597, 54051031, 101695160, 175862532, 147352916, 174854502],[3006367, 3006367, 3006367, 3006367, 3006367, 3006367, 3594955, 3594955, 2967491, 2967491, 3594955, 5735734, 5735734, 5735734, 3594955, 5735734, 5735734, 5735734, 3594955, 6144024, 7494919, 3891065, 2166003, 2616240, 2178183]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 109610567550578765 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 109610567550578765 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 109610567550578765 ≤ 111936222911689875 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42840709911,0,221477884],
![0,0,0,0],
![375461881579,63032321439,4492330613,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1012606631],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![78139656496,516490005531,69333915190,1532356716],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,907919169704,67651002509,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245989,108328713556,31520787443,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,132168634401,16823242432,402136946]
    | 3 => ![414342916038,122075257509,19107126188,437540839]
    | 4 => ![414342916038,132168634401,16823242432,437540839]
    | 5 => ![1066035433505,96854184656,16823242432,568778589]
    | 7 => ![1159060989081,96861310114,16829096974,519178512]
    | 9 => ![1046604164656,94996319663,17796694099,579173247]
    | 10 => ![1158657774096,96854184656,16823242432,519381993]
    | 12 => ![1003826304322,95689660704,17362629207,605105194]
    | 13 => ![1180055715947,97238104648,21040212178,511136509]
    | 15 => ![3805726495970,96854184656,16823242478,519381993]
    | 16 => ![3246485137216,128697733433,47221651161,332468804]
    | 17 => ![2975616090499,96854184656,16823242478,519381993]
    | 18 => ![2712724661585,128697717398,44032364863,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819430920,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 143000495, 143000495, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 65359085, 39196622, 96323350, 100681430, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2709697, 2709697, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6160099, 10405782, 4118248, 3933938, 2609444, 2166531]⟩,
⟨67524,122054646902,19102943672,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 103218068, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2692130, 2692130, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4133021, 3826659, 2611164, 2166531]⟩,
⟨67524,132146384184,16819430920,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143000495, 143000495, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 65359085, 38340451, 95974038, 100681430, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2709697, 2709697, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6160099, 10645157, 4133021, 3933938, 2611164, 2166531]⟩,
⟨52162,96837671066,16819487399,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 99750621, 100681430, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2709697, 2709697, 3846286, 5749057, 5749057, 5749057, 3846286, 5749057, 5749057, 5749057, 3846286, 6160099, 8535043, 3973303, 3933938, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336810,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 100686778, 100687932, 149051129, 175825342],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2708834, 2708834, 3657825, 5747529, 5747529, 5747529, 3657825, 5747529, 5747529, 5747529, 3657825, 6158255, 8133011, 3933712, 3933663, 2587947, 2166452]⟩,
⟨51492,94980107873,17792783905,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 99555074, 101762612, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2579950, 2579950, 3891893, 5494975, 5494975, 5494975, 3891893, 5494975, 5494975, 5494975, 3891893, 5886656, 8625862, 3981573, 3888213, 2593522, 2157777]⟩,
⟨54930,96837671066,16819485934,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 100681430, 100681430, 149049929, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2709697, 2709697, 3658603, 5749057, 5749057, 5749057, 3658603, 5749057, 5749057, 5749057, 3658603, 6160099, 8134734, 3933938, 3933938, 2587967, 2166531]⟩,
⟨51440,95673336284,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 99124583, 101280510, 148589181, 176417920],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2630197, 2630197, 3992294, 5608271, 5608271, 5608271, 3992294, 5608271, 5608271, 5608271, 3992294, 6007518, 8825800, 3999780, 3908602, 2595643, 2159292]⟩,
⟨59598,97221528693,21035732078,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 100898057, 105365086, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2221242, 2221242, 3617295, 4773233, 4773233, 4773233, 3617295, 4773233, 4773233, 4773233, 3617295, 5114488, 8047603, 3924776, 3746579, 2586906, 2154494]⟩,
⟨49350,96837671066,16819499378,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 115173298, 100681430, 100681430, 156927082, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2709697, 2709697, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 3405396, 3933938, 3933938, 2456731, 2166531]⟩,
⟨29424,128676047043,47213055829,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 169486441, 169486441, 169486441, 202924353, 169486441, 169486441, 169486441, 202924353, 158568602, 101379221, 121693450, 134443988, 155262890, 181021914],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2247487, 2247487, 2247487, 1839006, 2247487, 2247487, 2247487, 1839006, 2429382, 3904427, 3222758, 2897681, 2484457, 2103660]⟩,
⟨50208,96837671066,16819492054,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2709697, 2709697, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 4186985, 3933938, 3933938, 2497886, 2166531]⟩,
⟨47855,128676031010,44024204017,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 173302558, 173302558, 202924353, 202924353, 194139353, 159033928, 159033928, 159033928, 194139353, 159033928, 159033928, 159033928, 194139353, 148789412, 88213654, 116321983, 130901748, 153674525, 179935258],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2196936, 2196936, 1839006, 1839006, 1945158, 2421630, 2421630, 2421630, 1945158, 2421630, 2421630, 2421630, 1945158, 2592307, 4514644, 3373220, 2975503, 2510919, 2116791]⟩,
⟨75098,108310335995,31514505129,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 59799114, 104729034, 117005532, 150246441, 177589988],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1839006, 1839006, 2990739, 3701423, 3701423, 3701423, 2990739, 3701423, 3701423, 3701423, 2990739, 3701423, 6755920, 3768704, 3354073, 2568033, 2145129]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 116911076641512770 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 116911076641512770 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 116911076641512770 ≤ 119430285215695633 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,56408234893,0,1201468612],
![0,0,0,0],
![448500846003,58944938943,3443360016,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7594235436,0,254730303],
![0,0,0,0],
![78139656496,515161232636,67582060217,1606416232],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,907730924055,69846217045,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102369577,93758170020,27961077904,453014653]
  | some i => match i.val with
    | 1 => ![449053924003,129492202070,17428853431,402136946]
    | 3 => ![414342916038,119597631662,19667752447,437540770]
    | 4 => ![414342916038,128314127918,17695422801,437540770]
    | 5 => ![763265975467,88687980937,17428853431,620826079]
    | 7 => ![854603948958,89222387521,17872213399,551998273]
    | 9 => ![749996631530,88687980937,17428853431,632692844]
    | 10 => ![822792695960,86896525984,18417920948,574050208]
    | 12 => ![725767125826,88687980937,17428853431,655441390]
    | 13 => ![850368143758,87235338469,23154321665,554735543]
    | 15 => ![2497781989280,87374003292,17872213399,551998273]
    | 16 => ![3124028227760,124567304574,48566597346,332468804]
    | 17 => ![2072990134927,87374003292,17872213399,551998273]
    | 18 => ![1702509528113,118910628876,33780197696,296932456]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129470386624,17424943542,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 140026127, 140026127, 83853751, 68406160, 68406160, 68406160, 83853751, 68406160, 68406160, 68406160, 83853751, 63999628, 39196622, 96323350, 98243274, 147760845, 175818840],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 2775043, 2775043, 4762885, 5881006, 5881006, 5881006, 4762885, 5881006, 5881006, 5881006, 4762885, 6299726, 10405782, 4118248, 4037052, 2609444, 2166531]⟩,
⟨67524,119577423531,19663478861,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 155046309, 155046309, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 100729949, 147657552, 175818840],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2488065, 2488065, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4133021, 3931886, 2611164, 2166531]⟩,
⟨67524,128292503843,17691469609,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 141814471, 141814471, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64817000, 38340451, 95974038, 98539344, 147657552, 175818840],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2735753, 2735753, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6215775, 10645157, 4133021, 4024530, 2611164, 2166531]⟩,
⟨52162,88672793900,17425000020,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 140026127, 140026127, 96800668, 68406160, 68406160, 68406160, 96800668, 68406160, 68406160, 68406160, 96800668, 63999628, 44950949, 98243274, 98243274, 148455078, 175818840],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 2775043, 2775043, 4098062, 5881006, 5881006, 5881006, 4098062, 5881006, 5881006, 5881006, 4098062, 6299726, 9051250, 4037052, 4037052, 2597877, 2166531]⟩,
⟨53724,89207113673,17868283787,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 76979401, 76979401, 143000510, 143000510, 101869598, 69859219, 69859219, 69859219, 101869598, 69859219, 69859219, 69859219, 101869598, 65359085, 47203862, 98735700, 98735700, 148726882, 176311266],[3704672, 3704672, 3704672, 3704672, 3704672, 3704672, 5205148, 5205148, 2709696, 2709696, 3883688, 5749057, 5749057, 5749057, 3883688, 5749057, 5749057, 5749057, 3883688, 6160099, 8609524, 4016226, 4016226, 2593349, 2160581]⟩,
⟨51492,88672793900,17425002991,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 140026127, 140026127, 96064267, 68406160, 68406160, 68406160, 96064267, 68406160, 68406160, 68406160, 96064267, 63999628, 44623651, 98243274, 98243274, 148415591, 175818840],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 2775043, 2775043, 4129205, 5881006, 5881006, 5881006, 4129205, 5881006, 5881006, 5881006, 4129205, 6299726, 9118842, 4037052, 4037052, 2598535, 2166531]⟩,
⟨54930,86881629959,18413905404,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 146661520, 146661520, 100104182, 71647713, 71647713, 71647713, 100104182, 71647713, 71647713, 71647713, 100104182, 67032369, 46419213, 99270121, 99341800, 148632218, 176485642],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2629265, 2629265, 3958351, 5606621, 5606621, 5606621, 3958351, 5606621, 5606621, 5606621, 3958351, 6005758, 8758206, 3993624, 3990593, 2594926, 2158474]⟩,
⟨51440,88672793900,17424995641,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 140026127, 140026127, 94719616, 68406160, 68406160, 68406160, 94719616, 68406160, 68406160, 68406160, 94719616, 63999628, 44026014, 98243274, 98243274, 148343489, 175818840],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 2775043, 2775043, 4186073, 5881006, 5881006, 5881006, 4186073, 5881006, 5881006, 5881006, 4186073, 6299726, 9242264, 4037052, 4037052, 2599736, 2166531]⟩,
⟨59598,87220387406,23149498141,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 178436785, 178436785, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 81555419, 47099379, 99547624, 104602372, 148714276, 176541782],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2134897, 2134897, 3893630, 4798431, 4798431, 4798431, 3893630, 4798431, 4798431, 4798431, 3893630, 4899639, 8629322, 3981888, 3773110, 2593559, 2157795]⟩,
⟨49350,87359029703,17868299899,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 110278255, 110278255, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 87733981, 98735700, 98735700, 153616655, 176311266],[3704672, 3704672, 3704672, 3704672, 3704672, 3704672, 3575672, 3575672, 2709696, 2709696, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 4538882, 4016226, 4016226, 2511884, 2160581]⟩,
⟨29424,124546289149,48557783535,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103180778, 122428473, 132826989, 155480240, 181170610],[1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3828236, 3202169, 2933206, 2480836, 2101863]⟩,
⟨50208,87359029703,17868292575,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 110278255, 110278255, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 77256199, 98735700, 98735700, 152352558, 176311266],[3704672, 3704672, 3704672, 3704672, 3704672, 3704672, 3575672, 3575672, 2709696, 2709696, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 5185992, 4016226, 4016226, 2532944, 2160581]⟩,
⟨47855,118890532345,33773702255,0,0,0,0,[190194277, 190194277, 190194277, 190194277, 190194277, 190194277, 124035135, 124035135, 202924353, 202924353, 148925332, 121995774, 121995774, 121995774, 148925332, 121995774, 121995774, 121995774, 148925332, 114137150, 68118038, 108123102, 116404199, 151250081, 178276613],[1992827, 1992827, 1992827, 1992827, 1992827, 1992827, 3157164, 3157164, 1839006, 1839006, 2590043, 3214289, 3214289, 3214289, 2590043, 3214289, 3214289, 3214289, 2590043, 3441439, 5907170, 3650640, 3370917, 2551312, 2136833]⟩,
⟨66114,93742159360,27955421021,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 101336244, 109941085, 149243179, 176903622],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4599007, 4599007, 1839006, 1839006, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 4356851, 4356851, 3533238, 4356851, 7878305, 3906245, 3587401, 2584747, 2153423]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 108046059185438777 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 108046059185438777 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 108046059185438777 ≤ 110464689715706286 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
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
![360531163741,1454411836389,136090293112,1623890905],
![7480468011248,0,0,0],
![39845225704011,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738272894,108328713556,31520787291,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,132168634401,16823242475,402137081]
    | 3 => ![414342916038,122075257509,19107126188,437540925]
    | 4 => ![414342916038,132168634401,16823242451,437540925]
    | 5 => ![1066035406800,96854258425,16823242475,566251720]
    | 7 => ![1159061017367,96861310114,16829097259,519178491]
    | 9 => ![1046604164656,95427575246,17796694160,578179003]
    | 10 => ![1158657775636,96854258425,16823242475,519381934]
    | 12 => ![1003826273535,96063659849,17362629207,604436555]
    | 13 => ![1180055721529,97238104648,21040212026,511136488]
    | 15 => ![3068686453247,96854258425,16823242475,519381934]
    | 16 => ![3443248441147,145188127876,48829352710,274012940]
    | 17 => ![3443248441147,96854258425,16823242475,519381934]
    | 18 => ![2753304279369,131045364811,43501703863,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819430963,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 65560191, 65560191, 65560191, 63016956, 65560191, 65560191, 65560191, 63016956, 53236692, 36900977, 90334620, 173368745, 145283841, 173368310],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6139443, 6139443, 6139443, 6400655, 6139443, 6139443, 6139443, 6400655, 7611209, 11067780, 4407471, 2196136, 2659532, 2196141]⟩,
⟨67524,122054646902,19102943672,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 89985308, 175905383, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 4425122, 2165485, 2661802, 2196141]⟩,
⟨67524,132146384184,16819430939,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 61336986, 36044806, 89985308, 173368745, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6578541, 11334972, 4425122, 2196136, 2661802, 2196141]⟩,
⟨52162,96837744824,16819487442,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93761891, 173368745, 146297299, 173368310],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4234290, 2196136, 2637267, 2196141]⟩,
⟨53724,96844795367,16825337095,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239712, 134239712, 87079766, 65579378, 65579378, 65579378, 87079766, 65579378, 65579378, 65579378, 87079766, 61354937, 47595822, 94698049, 173375248, 146574125, 173374812],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2902169, 2902169, 4571939, 6137701, 6137701, 6137701, 4571939, 6137701, 6137701, 6137701, 4571939, 6576470, 8535252, 4186985, 2196058, 2631185, 2196063]⟩,
⟨51492,95411293401,17792783966,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140731067, 140731067, 80838806, 68750564, 68750564, 68750564, 80838806, 68750564, 68750564, 68750564, 80838806, 64321845, 44821994, 93566345, 174449927, 146239475, 174092759],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2759555, 2759555, 4942278, 5849732, 5849732, 5849732, 4942278, 5849732, 5849732, 5849732, 4942278, 6266632, 9077882, 4244171, 2183072, 2638537, 2187388]⟩,
⟨54930,96837744824,16819485977,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134200436, 134200436, 87057389, 65560191, 65560191, 65560191, 87057389, 65560191, 65560191, 65560191, 87057389, 61336986, 47585877, 94693991, 173368745, 146572925, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2903031, 2903031, 4573070, 6139443, 6139443, 6139443, 4573070, 6139443, 6139443, 6139443, 4573070, 6578541, 8537136, 4187190, 2196136, 2631211, 2196141]⟩,
⟨51440,96047274676,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327967, 67327967, 67327967, 78464793, 67327967, 67327967, 67327967, 78464793, 62990887, 43766851, 93135853, 173967825, 146112177, 173967390],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5978915, 5978915, 5978915, 5102352, 5978915, 5978915, 5978915, 5102352, 6403332, 9298719, 4265923, 2188897, 2641334, 2188902]⟩,
⟨59598,97221528693,21035731926,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380814, 79380814, 79380814, 88244898, 79380814, 79380814, 79380814, 88244898, 74267323, 48113672, 94909328, 178052401, 146636601, 174364446],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2490692, 2490692, 4513065, 5038959, 5038959, 5038959, 4513065, 5038959, 5038959, 5038959, 4513065, 5397994, 8440916, 4178050, 2139542, 2629813, 2184105]⟩,
⟨49350,96837744824,16819499375,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 113915453, 173368745, 152256793, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 4186985, 3449151, 2196136, 2534539, 2196141]⟩,
⟨29424,145163762717,48820496216,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 117684838, 202924353, 153371415, 178971964],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3335045, 1839006, 2515969, 2128430]⟩,
⟨50208,96837744824,16819492051,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 103936881, 117684838, 173368745, 153371415, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 3796259, 3335045, 2196136, 2515969, 2196141]⟩,
⟨47855,131023297062,43493629220,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175554574, 175554574, 202924353, 202924353, 175554574, 152995721, 152995721, 152995721, 170456466, 152995721, 152995721, 152995721, 175554574, 143140166, 86918930, 110741623, 202999675, 151318278, 177567342],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2169724, 2169724, 1839006, 1839006, 2169724, 2522229, 2522229, 2522229, 2231326, 2522229, 2522229, 2522229, 2169724, 2706628, 4580503, 3559554, 1838385, 2550175, 2145403]⟩,
⟨75098,108310335995,31514504977,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113729671, 113729671, 113729671, 109371421, 113729671, 113729671, 113729671, 109371421, 106403524, 57503469, 98740305, 189692847, 147769437, 175139458],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1971369, 1971369, 3607217, 3455613, 3455613, 3455613, 3607217, 3455613, 3455613, 3455613, 3607217, 3710456, 7032357, 4016031, 1998886, 2609300, 2174740]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 114696604491024864 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 114696604491024864 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 114696604491024864 ≤ 117215813065207727 := by decide +kernel
end pk1_10_10_8_0_v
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

namespace pk1_10_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42991473629,0,221477884],
![0,0,0,0],
![787420532709,84023443034,5988163095,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893525871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264529,0,237566246],
![0,0,0,0],
![0,490139369791,73007490983,1466860233],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,912103811261,62481594235,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738248078,108328713556,31520787083,378214530]
  | some i => match i.val with
    | 1 => ![449053911388,132168634401,16823242810,402136946]
    | 3 => ![414342921272,122075257507,19107126562,437540839]
    | 4 => ![414342921272,132168634401,16823242810,437540839]
    | 5 => ![1066035433505,96854184656,16823242810,568778589]
    | 7 => ![1159060991170,96861310114,16829097004,519178268]
    | 9 => ![1046604164656,94996305327,17796694285,579173247]
    | 10 => ![1158657780891,96854184656,16823242810,519381949]
    | 12 => ![1003826304322,95538892575,17362629207,605105194]
    | 13 => ![1180055722742,97238104648,21040211907,509640590]
    | 15 => ![2641796952095,96854184656,16823242810,519381949]
    | 16 => ![3327569744976,128697717398,46021799069,332468804]
    | 17 => ![2641796952095,96854184656,16823242810,519381949]
    | 18 => ![2863107272479,128697717398,40683350744,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819431298,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 153035641, 153035641, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 106422930, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2521564, 2521564, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5742170, 8566579, 3855911, 3709781, 2609444, 2166531]⟩,
⟨67524,122054646900,19102944046,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 168357616, 168357616, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 108959568, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2266294, 2266294, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 3870684, 3621543, 2611164, 2166531]⟩,
⟨67524,132146384184,16819431298,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 153035641, 153035641, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 106422930, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2521564, 2521564, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5742170, 8728814, 3870684, 3709781, 2611164, 2166531]⟩,
⟨52162,96837671066,16819487777,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 105953667, 106422930, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 3726105, 3709781, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336840,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153074917, 153074917, 117567808, 74780807, 74780807, 74780807, 130778797, 74780807, 74780807, 74780807, 130778797, 69963639, 58125343, 106429432, 106429432, 149051129, 175825342],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2520909, 2520909, 3338323, 5357301, 5357301, 5357301, 2978204, 5357301, 5357301, 5357301, 2978204, 5740741, 6952318, 3709555, 3709555, 2587947, 2166452]⟩,
⟨51492,94980093539,17792784091,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159566272, 159566272, 122553436, 77951994, 77951994, 77951994, 124537837, 77951994, 77951994, 77951994, 124537837, 72930546, 55351515, 105758120, 107504112, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2412761, 2412761, 3198668, 5137840, 5137840, 5137840, 3143083, 5137840, 5137840, 5137840, 3143083, 5504456, 7309326, 3732907, 3672172, 2593522, 2157777]⟩,
⟨54930,96837671066,16819486312,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 130756420, 74761620, 74761620, 74761620, 130756420, 69945687, 58115398, 106422930, 106422930, 149049929, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2978696, 5358629, 5358629, 5358629, 2978696, 5742170, 6953598, 3709781, 3709781, 2587967, 2166531]⟩,
⟨51440,95522592647,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156654244, 156654244, 120316879, 76529396, 76529396, 76529396, 122163824, 76529396, 76529396, 76529396, 122163824, 71599589, 54296372, 105327629, 107022009, 148589181, 176417920],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2461276, 2461276, 3261318, 5236290, 5236290, 5236290, 3209582, 5236290, 5236290, 5236290, 3209582, 5610453, 7459884, 3747882, 3688942, 2595643, 2159292]⟩,
⟨59598,97221528693,21035731807,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181326178, 170456466, 131943929, 88582243, 88582243, 88582243, 131943929, 88582243, 88582243, 88582243, 131943929, 82876025, 58643193, 107101103, 111106585, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2099984, 2231326, 2952606, 4496019, 4496019, 4496019, 2952606, 4496019, 4496019, 4496019, 2952606, 4821061, 6889245, 3686191, 3546858, 2586906, 2154494]⟩,
⟨49350,96837671066,16819499710,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 106422930, 106422930, 153463458, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 3709781, 3709781, 2514436, 2166531]⟩,
⟨29424,128676031010,46013398645,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 128712487, 138852850, 155504182, 181186990],[1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 3529239, 3026145, 2800819, 2480437, 2101666]⟩,
⟨50208,96837671066,16819492386,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 106422930, 106422930, 153463458, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4186985, 3709781, 3709781, 2514436, 2166531]⟩,
⟨47855,128676031010,40675733926,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 181648252, 202924353, 202924353, 202924353, 152960327, 152960327, 152960327, 202924353, 152960327, 152960327, 152960327, 202924353, 143107055, 100156819, 124038395, 132923603, 154122034, 180241414],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2096092, 1839006, 1839006, 1839006, 2522818, 2522818, 2522818, 1839006, 2522818, 2522818, 2522818, 1839006, 2707356, 3956125, 3157073, 2931083, 2503464, 2113091]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 110932080, 122747031, 150246441, 177589988],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1839006, 1839006, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 3797796, 3797796, 2520984, 3797796, 5914893, 3552929, 3193246, 2568033, 2145129]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 118187837075778040 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 118187837075778040 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 118187837075778040 ≤ 120707045649960903 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![547110984531,80782910309,4492330613,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,940205077],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![204810551498,516490005531,69333915190,1532356716],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,907919169704,67651002509,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738245155,108328713556,31520787443,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,132168634402,16823242397,402136946]
    | 3 => ![414342916038,122075257509,19107126188,437540901]
    | 4 => ![414342916038,132168634402,16823242397,437540901]
    | 5 => ![1066035433505,96854184656,16823242436,566251720]
    | 7 => ![1159060988743,96861310114,16829096974,519178512]
    | 9 => ![1046604164656,94996319663,17796694099,578179003]
    | 10 => ![1158657778956,96854184656,16823242436,519381993]
    | 12 => ![1003826304322,96203810832,17362629207,604436555]
    | 13 => ![1180055716111,97238104648,21040212178,511136509]
    | 15 => ![2975616090499,96854184656,16823242436,519381993]
    | 16 => ![3090654368778,129402065092,47517626658,332468804]
    | 17 => ![2975616090499,96854184656,16823242436,519381993]
    | 18 => ![2770086005545,128697717398,43070958072,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384185,16819430885,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 96323350, 100681430, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2888926, 2888926, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4118248, 3933938, 2609444, 2166531]⟩,
⟨67524,122054646902,19102943672,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 103218068, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4133021, 3826659, 2611164, 2166531]⟩,
⟨67524,132146384185,16819430885,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 100681430, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4133021, 3933938, 2611164, 2166531]⟩,
⟨52162,96837671066,16819487403,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 99750621, 100681430, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3302125, 5749057, 5749057, 5749057, 3302125, 6160099, 8535043, 3973303, 3933938, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336810,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 100686778, 100687932, 149051129, 175825342],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2708834, 2708834, 3590207, 5747529, 5747529, 5747529, 3122562, 5747529, 5747529, 5747529, 3122562, 6158255, 8133011, 3933712, 3933663, 2587947, 2166452]⟩,
⟨51492,94980107873,17792783905,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 99555074, 101762612, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2579950, 2579950, 3416780, 5494975, 5494975, 5494975, 3339632, 5494975, 5494975, 5494975, 3339632, 5886656, 8625862, 3981573, 3888213, 2593522, 2157777]⟩,
⟨54930,96837671066,16819485938,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 100681430, 100681430, 149049929, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3123340, 5749057, 5749057, 5749057, 3123340, 6160099, 8134734, 3933938, 3933938, 2587967, 2166531]⟩,
⟨51440,96187402892,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 99124583, 101280510, 148589181, 176417920],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2630197, 2630197, 3494579, 5608271, 5608271, 5608271, 3426269, 5608271, 5608271, 5608271, 3426269, 6007518, 8825800, 3999780, 3908602, 2595643, 2159292]⟩,
⟨59598,97221528693,21035732078,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 100898057, 105365086, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2221242, 2221242, 3082037, 4778086, 4778086, 4778086, 3082037, 4778086, 4778086, 4778086, 3082037, 5114488, 8047603, 3924776, 3746579, 2586906, 2154494]⟩,
⟨49350,96837671066,16819499336,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4186985, 3933938, 3933938, 2497886, 2166531]⟩,
⟨29424,129380264287,47508983246,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 97535551, 120125257, 134772719, 154799169, 180704666],[1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 4066982, 3266685, 2890459, 2492182, 2107494]⟩,
⟨50208,96837671066,16819492012,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 4186985, 3933938, 3933938, 2497886, 2166531]⟩,
⟨47855,128676031010,43062953401,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 170456466, 202924353, 202924353, 170456466, 155883030, 155883030, 155883030, 202924353, 155883030, 155883030, 155883030, 202924353, 145841485, 89628511, 116899236, 129833944, 153845221, 180052037],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1891449, 2231326, 1839006, 1839006, 2231326, 2474125, 2474125, 2474125, 1839006, 2474125, 2474125, 2474125, 1839006, 2647281, 4443151, 3357050, 2998962, 2508076, 2115380]⟩,
⟨75098,108310335995,31514505129,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 170456466, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 104729034, 117005532, 150246441, 177589988],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3403286, 3403286, 1839006, 2231326, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 3924500, 3924500, 2522993, 3924500, 6755920, 3768704, 3354073, 2568033, 2145129]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 116234316974564682 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 116234316974564682 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 116234316974564682 ≤ 118753525548747545 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255723686635,32263666682,0,299746641],
![0,0,0,0],
![221562033997,53232176541,2562506450,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1073045050],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11558955451,0,280180018],
![0,0,0,0],
![496111202867,1451009501692,137265139528,1662310275],
![7408605587313,0,0,0],
![39917088127946,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102348402,93758170020,27961077929,453014541]
  | some i => match i.val with
    | 1 => ![449053924003,134629145458,16266489056,402136946]
    | 3 => ![414342921106,124353000797,18591728807,437540788]
    | 4 => ![414342921106,133634807682,16491483322,437540788]
    | 5 => ![763266007770,93047007652,16266489158,629883809]
    | 7 => ![833490094782,94137108733,16799444434,565644376]
    | 9 => ![749996645107,93047007652,16266489158,639774678]
    | 10 => ![822792586670,91215549453,17443299848,574050214]
    | 12 => ![725767212971,94254030076,16266489158,664336694]
    | 13 => ![850368040205,91064765704,22345023949,554735543]
    | 15 => ![2472976441906,90212695598,17441335549,499742880]
    | 16 => ![3062719163104,124567313246,44181324951,274012940]
    | 17 => ![2043555053617,90212695598,17441335549,499742880]
    | 18 => ![1636735422651,124567304574,35468444120,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134606495545,16262767985,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89611437, 173368745, 145283841, 173368310],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7554012, 7554012, 3138749, 3138749, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4444013, 2196136, 2659532, 2196141]⟩,
⟨67524,124332020184,18587630015,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89262125, 175951316, 145180548, 173368310],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4461664, 2164930, 2661802, 2196141]⟩,
⟨67524,133612319293,16487725702,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89262125, 173618639, 145180548, 173368310],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4461664, 2193117, 2661802, 2196141]⟩,
⟨52162,93031112517,16262824565,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126318716, 126318716, 85485842, 61709769, 61709769, 61709769, 85485842, 61709769, 61709769, 61709769, 85485842, 57734598, 42835987, 92032883, 173368745, 145999873, 173368310],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720475, 5720475, 3093198, 3093198, 4665774, 6535543, 6535543, 6535543, 4665774, 6535543, 6535543, 6535543, 4665774, 7002609, 9507488, 4321657, 2196136, 2643801, 2196141]⟩,
⟨53724,94121036517,16795689087,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 75057209, 75057209, 129894171, 129894171, 90324947, 63456467, 63456467, 63456467, 90324947, 63456467, 63456467, 63456467, 90324947, 59368778, 44568111, 92739579, 173960682, 146208846, 173960246],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 5338172, 5338172, 2997639, 2997639, 4407959, 6355513, 6355513, 6355513, 4407959, 6355513, 6355513, 6355513, 4407959, 6805556, 9130312, 4285947, 2188984, 2639210, 2188989]⟩,
⟨51492,93031112517,16262827536,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126318716, 126318716, 84571458, 61709769, 61709769, 61709769, 84571458, 61709769, 61709769, 61709769, 84571458, 57734598, 42508690, 91899348, 173368745, 145960386, 173368310],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5799500, 5799500, 3093198, 3093198, 4720181, 6535543, 6535543, 6535543, 4720181, 6535543, 6535543, 6535543, 4720181, 7002609, 9580892, 4328404, 2196136, 2644669, 2196141]⟩,
⟨54930,91199951827,17439442625,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 134213629, 134213629, 89587792, 65566628, 65566628, 65566628, 89587792, 65566628, 65566628, 65566628, 89587792, 61343009, 44304252, 92631926, 174675792, 146177012, 174050025],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5393795, 5393795, 2902742, 2902742, 4445208, 6138859, 6138859, 6138859, 4445208, 6138859, 6138859, 6138859, 4445208, 6577846, 9184803, 4291387, 2180343, 2639910, 2187904]⟩,
⟨51440,94237938867,16262820186,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126318716, 126318716, 82901814, 61709769, 61709769, 61709769, 82901814, 61709769, 61709769, 61709769, 82901814, 57734598, 41911053, 91655516, 173368745, 145888284, 173368310],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5951118, 5951118, 3093198, 3093198, 4819527, 6535543, 6535543, 6535543, 4819527, 6535543, 6535543, 6535543, 4819527, 7002609, 9720125, 4340725, 2196136, 2646253, 2196141]⟩,
⟨59598,91049192572,22340331891,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 92909429, 180119983, 146259071, 174106165],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5257684, 5257684, 2312912, 2312912, 4349190, 5115280, 5115280, 5115280, 4349190, 5115280, 5115280, 5115280, 4349190, 5351794, 9044339, 4277365, 2114559, 2638107, 2187226]⟩,
⟨49350,90197260880,17437492043,0,0,0,0,[117009271, 117009271, 117009271, 117009271, 117009271, 117009271, 107619598, 107619598, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85007176, 109238456, 174673610, 151087633, 174673175],[3353968, 3353968, 3353968, 3353968, 3353968, 3353968, 3668155, 3668155, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 4694255, 3611842, 2180369, 2554018, 2180374]⟩,
⟨29424,124546297819,44173223502,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 153197372, 153197372, 153197372, 202924353, 153197372, 153197372, 153197372, 202924353, 143328827, 99553587, 115173298, 202924353, 152842591, 178610177],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2518869, 2518869, 2518869, 1839006, 2518869, 2518869, 2518869, 1839006, 2702483, 3981636, 3405396, 1839006, 2524780, 2132802]⟩,
⟨50208,90197260880,17437484719,0,0,0,0,[117009271, 117009271, 117009271, 117009271, 117009271, 117009271, 107619598, 107619598, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 74415201, 104916999, 174673610, 149809760, 174673175],[3353968, 3353968, 3353968, 3353968, 3353968, 3353968, 3668155, 3668155, 2903031, 2903031, 3832860, 6139443, 6139443, 6139443, 3174080, 6139443, 6139443, 6139443, 3174080, 6578541, 5386217, 3762166, 2180369, 2575308, 2180374]⟩,
⟨47855,124546289149,35461674434,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 130408479, 130408479, 202924353, 202924353, 145676217, 124641925, 124641925, 124641925, 145676217, 124641925, 124641925, 124641925, 145676217, 116612842, 64380714, 100822993, 194695754, 148599145, 175707090],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2986340, 2986340, 1839006, 1839006, 2650912, 3140167, 3140167, 3140167, 2650912, 3140167, 3140167, 3140167, 2650912, 3365073, 6260586, 3927951, 1938435, 2595477, 2167881]⟩,
⟨66114,93742159360,27955421046,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 170456466, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 94698049, 186357558, 146787973, 174468005],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4501799, 4501799, 2231326, 2022687, 3804772, 4487181, 4487181, 4487181, 3804772, 4487181, 4487181, 4487181, 3804772, 4701702, 8223611, 4186985, 2039188, 2626487, 2182853]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 105350905008871275 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 105350905008871275 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 105350905008871275 ≤ 107769535539138784 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12146829324,0,257153239],
![0,0,0,0],
![572023811706,97205166549,3318431014,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083488603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857533,0,268694467],
![0,0,0,0],
![291622393227,512473339134,70507814789,1411835223],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,907919169704,67651002509,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738243842,108328713556,31520787443,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,132168634402,16823242397,402136946]
    | 3 => ![414342918279,122075257509,19107126188,437540843]
    | 4 => ![414342918279,132168634402,16823242397,437540843]
    | 5 => ![1066035433505,96854184656,16823242461,566251720]
    | 7 => ![1159060988969,96861310114,16829096960,519178512]
    | 9 => ![1046604164656,94996319663,17796694091,578179003]
    | 10 => ![1158657774096,96854184656,16823242461,519381993]
    | 12 => ![1003826304322,95440925792,17362629207,604436555]
    | 13 => ![1180055715947,97238104648,21040212178,511136509]
    | 15 => ![2975616090499,96854184656,16823242461,519381993]
    | 16 => ![3350178041608,128697721436,48691526550,332468804]
    | 17 => ![2662206834516,96854184656,16823242461,519381993]
    | 18 => ![2770852070437,130693939113,43051297842,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384185,16819430885,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 103781648, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 100681430, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 3091305, 3091305, 3802824, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4118248, 3933938, 2609444, 2166531]⟩,
⟨67524,122054646902,19102943672,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 103218068, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4133021, 3826659, 2611164, 2166531]⟩,
⟨67524,132146384185,16819430885,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 103781648, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 100681430, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3802824, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4133021, 3933938, 2611164, 2166531]⟩,
⟨52162,96837671066,16819487428,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 99750621, 100681430, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8535043, 3973303, 3933938, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336796,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 100686778, 100687932, 149051129, 175825342],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 2881854, 2881854, 3801549, 6096682, 6096682, 6096682, 3149245, 6096682, 6096682, 6096682, 3149245, 6527952, 8133011, 3933712, 3933663, 2587947, 2166452]⟩,
⟨51492,94980107873,17792783897,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 99555074, 101762612, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 2739241, 2739241, 3627183, 5808713, 5808713, 5808713, 2988980, 5808713, 5808713, 5808713, 2988980, 6223226, 8625862, 3981573, 3888213, 2593522, 2157777]⟩,
⟨54930,96837671066,16819485963,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 100681430, 100681430, 149049929, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8134734, 3933938, 3933938, 2587967, 2166531]⟩,
⟨51440,95424641778,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 99124583, 101280510, 148589181, 176417920],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 2803217, 2803217, 3704982, 5937896, 5937896, 5937896, 3057029, 5937896, 5937896, 5937896, 3057029, 6359926, 8825800, 3999780, 3908602, 2595643, 2159292]⟩,
⟨59598,97221528693,21035732078,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 100898057, 105365086, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2348629, 2348629, 3115853, 5020212, 5020212, 5020212, 2671955, 5020212, 5020212, 5020212, 2671955, 5364337, 8047603, 3924776, 3746579, 2586906, 2154494]⟩,
⟨49350,96837671066,16819499361,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 100681430, 100681430, 154456838, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 4186985, 3933938, 3933938, 2497886, 2166531]⟩,
⟨29424,128676035048,48682692445,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 198468541, 198468541, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 122736959, 136076533, 155571460, 181233017],[2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1892847, 1892847, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3193528, 2861814, 2479316, 2101109]⟩,
⟨50208,96837671066,16819492037,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 86967597, 100681430, 100681430, 153524194, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 4577607, 3933938, 3933938, 2513424, 2166531]⟩,
⟨47855,130671928452,43043296365,0,0,0,0,[207295603, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 202924353, 142181717, 89647404, 116906944, 129812108, 153847500, 180053597],[1802992, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2539296, 2539296, 2539296, 1839006, 2539296, 2539296, 2539296, 1839006, 2727685, 4442196, 3356835, 2999442, 2508038, 2115361]⟩,
⟨75098,108310335995,31514505129,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 170456466, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 104729034, 117005532, 150246441, 177589988],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 1839006, 1839006, 2162384, 4091408, 4091408, 4091408, 2231326, 4091408, 4091408, 4091408, 2162384, 4091408, 6755920, 3768704, 3354073, 2568033, 2145129]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 115770098908305294 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 115770098908305294 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 115770098908305294 ≤ 118289307482488157 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84399759630,14373743262,0,403955327],
![0,0,0,0],
![325949087950,69264245068,2606308309,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047901513],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12278782763,0,293300684],
![0,0,0,0],
![563048075919,1448284905271,138045104763,1570124460],
![7408605587313,0,0,0],
![39917088127946,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102348402,93955012259,27922180855,453014541]
  | some i => match i.val with
    | 1 => ![449053924003,138269694854,15442721961,402136946]
    | 3 => ![414342916780,127723128697,17829151374,437540979]
    | 4 => ![414342916780,138269694854,15442721961,437540892]
    | 5 => ![763266007770,96909631654,15442722061,638044245]
    | 7 => ![822603282864,98079214578,15938974438,574199103]
    | 9 => ![749996645107,97188643602,15442722061,638044245]
    | 10 => ![822792586670,95078173455,16571641053,574050208]
    | 12 => ![725767212971,98198752768,15442722061,655441644]
    | 13 => ![850368040205,94927389706,21528649030,554735543]
    | 15 => ![2439126662739,94537076440,16237891818,539735252]
    | 16 => ![3240427304760,140404594795,49403643926,274012940]
    | 17 => ![2002312819378,94537076440,16237891818,539735252]
    | 18 => ![1627289802508,124567304574,34050530408,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138246453554,15439134707,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 89611437, 173368745, 145283841, 173368310],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 8089905, 8089905, 3372563, 3372563, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 4444013, 2196136, 2659532, 2196141]⟩,
⟨67524,127701600626,17825176458,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 50701064, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89262125, 176019277, 145180548, 173368310],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 8001614, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4461664, 2164109, 2661802, 2196141]⟩,
⟨67524,138246453554,15439134707,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89262125, 173368745, 145180548, 173368310],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4461664, 2196136, 2661802, 2196141]⟩,
⟨52162,96893109058,15439191285,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 96938308, 59153525, 59153525, 59153525, 96938308, 55343019, 42835987, 92032883, 173368745, 145999873, 173368310],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5736607, 5736607, 3239770, 3239770, 4272832, 6830383, 6830383, 6830383, 4092241, 6830383, 6830383, 6830383, 4092241, 7310419, 9507488, 4321657, 2196136, 2643801, 2196141]⟩,
⟨53724,98062501990,15935358869,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124415361, 124415361, 95556107, 60779934, 60779934, 60779934, 101839450, 60779934, 60779934, 60779934, 101839450, 56864659, 44299582, 92630020, 173919917, 146176449, 173919482],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5347897, 5347897, 3146513, 3146513, 4150696, 6642792, 6642792, 6642792, 3884963, 6642792, 6642792, 6642792, 3884963, 7114575, 9185768, 4291483, 2189476, 2639922, 2189481]⟩,
⟨51492,97172075682,15439194256,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 95842287, 59153525, 59153525, 59153525, 95842287, 55343019, 42508690, 91899348, 173368745, 145960386, 173368310],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5834389, 5834389, 3239770, 3239770, 4272832, 6830383, 6830383, 6830383, 4138593, 6830383, 6830383, 6830383, 4138593, 7310419, 9580892, 4328404, 2196136, 2644669, 2196141]⟩,
⟨54930,95061948369,16567925426,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 128659755, 128659755, 98815976, 62853424, 62853424, 62853424, 101855090, 62853424, 62853424, 62853424, 101855090, 58804582, 44304252, 92631926, 174622600, 146177012, 174050025],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5346815, 5346815, 3027622, 3027622, 4012831, 6417451, 6417451, 6417451, 3884302, 6417451, 6417451, 6417451, 3884302, 6870630, 9184803, 4291387, 2180985, 2639910, 2187904]⟩,
⟨51440,98182020761,15439186906,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 93840977, 59153525, 59153525, 59153525, 93840977, 54969319, 41911053, 91655516, 173368745, 145888284, 173368310],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6016124, 6016124, 3239770, 3239770, 4272832, 6830383, 6830383, 6830383, 4230293, 6830383, 6830383, 6830383, 4230293, 7363785, 9720125, 4340725, 2196136, 2646253, 2196141]⟩,
⟨59598,94911189113,21524089587,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 92909429, 180128193, 146259071, 174106165],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5189190, 5189190, 2451977, 2451977, 3789446, 5392891, 5392891, 5392891, 3789446, 5392891, 5392891, 5392891, 3789446, 5651346, 9044339, 4277365, 2114459, 2638107, 2187226]⟩,
⟨49350,94520939251,16234243804,0,0,0,0,[108935684, 108935684, 108935684, 108935684, 108935684, 108935684, 100193906, 100193906, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84172247, 108897811, 174251915, 150986903, 174251480],[3622374, 3622374, 3622374, 3622374, 3622374, 3622374, 3954556, 3954556, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 4743934, 3623692, 2185464, 2555696, 2185470]⟩,
⟨29424,140381006693,49394694141,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 116961654, 202924353, 153371415, 178971964],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1445636, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 3796259, 3355302, 1839006, 2515969, 2128430]⟩,
⟨50208,94520939251,16234236480,0,0,0,0,[108935684, 108935684, 108935684, 108935684, 108935684, 108935684, 100193906, 100193906, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 73397933, 104501960, 174251915, 149687031, 174251480],[3622374, 3622374, 3622374, 3622374, 3622374, 3622374, 3954556, 3954556, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 5467233, 3776603, 2185464, 2577353, 2185470]⟩,
⟨47855,124546289149,34043991054,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 141382231, 141382231, 202924353, 202924353, 168304994, 120138435, 120138435, 120138435, 168304994, 120138435, 120138435, 120138435, 168304994, 112399454, 64147729, 100727936, 194035854, 148571037, 175687860],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2745250, 2745250, 1839006, 1839006, 2267170, 3266316, 3266316, 3266316, 2267170, 3266316, 3266316, 3266316, 2267170, 3501886, 6284515, 3931971, 1946408, 2595945, 2168113]⟩,
⟨66114,93938969623,27916530291,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 94698049, 187229288, 146787973, 174468005],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4328851, 4328851, 2123548, 2123548, 3303435, 4705954, 4705954, 4705954, 3303435, 4705954, 4705954, 4705954, 3303435, 4926276, 8223611, 4186985, 2028654, 2626487, 2182853]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 104955299900045218 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 104955299900045218 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 104955299900045218 ≤ 107373930430312727 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116301471],
![0,0,0,0],
![132099428964,85991795318,542319613,228312829],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1317214257],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13072819860,0,303275517],
![0,0,0,0],
![638476401635,1445226840116,138763038583,1284013959],
![7480468011248,0,0,0],
![39845225704011,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738272894,116506973788,29911601802,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,132320951210,16788776919,402137042]
    | 3 => ![414342918667,122216260161,19075221039,437541049]
    | 4 => ![414342918667,132320951210,16788776837,437541049]
    | 5 => ![1066035397987,96819852723,16788776921,566251720]
    | 7 => ![1159061017367,96861311690,16829096899,519178491]
    | 9 => ![1046604164656,94996252304,17796694072,605548369]
    | 10 => ![1158657775636,96854076810,16823242563,519381792]
    | 12 => ![1003826429521,95107686057,17362629373,604436606]
    | 13 => ![1180055721529,97238105871,21040212192,511136488]
    | 15 => ![3068686453247,96819852723,16788776921,520580422]
    | 16 => ![3068686453247,138050787807,51467632621,332468804]
    | 17 => ![3068686453247,96819852723,16788776921,520580422]
    | 18 => ![2590334448273,128347877701,44293850229,275522613]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132298676250,16784971006,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 89299922, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 46970332, 36900977, 90334620, 173368745, 145283841, 173368310],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 5193562, 5193562, 4781905, 4781905, 4459754, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8653775, 11067780, 4407471, 2196136, 2659532, 2196141]⟩,
⟨67524,122195626649,19071043706,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89985308, 175908227, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4425122, 2165451, 2661802, 2196141]⟩,
⟨67524,132298676250,16784970924,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89985308, 173368745, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4425122, 2196136, 2661802, 2196141]⟩,
⟨52162,96803344711,16785027487,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 45301282, 93761891, 173368745, 146297299, 173368310],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 3931358, 3931358, 3374685, 3374685, 4459754, 7122823, 7122823, 7122823, 3691815, 7122823, 7122823, 7122823, 3691815, 7624782, 8978901, 4234290, 2196136, 2637267, 2196141]⟩,
⟨53724,96844796943,16825336735,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116540187, 116540187, 89507674, 56932725, 56932725, 56932725, 107188202, 56932725, 56932725, 56932725, 107188202, 53265277, 47595822, 94698049, 173413527, 146574125, 173413092],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 3922404, 3922404, 3367108, 3367108, 4449257, 7105815, 7105815, 7105815, 3683161, 7105815, 7105815, 7105815, 3683161, 7607127, 8535252, 4186985, 2195595, 2631185, 2195600]⟩,
⟨51492,94980040525,17792783878,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94493302, 60103911, 60103911, 60103911, 113158646, 60103911, 60103911, 60103911, 113158646, 56232184, 39826286, 93566345, 174488207, 146239475, 174092759],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4455852, 4455852, 3417851, 3417851, 4197331, 6720765, 6720765, 6720765, 3475477, 6720765, 6720765, 6720765, 3475477, 7195979, 10240817, 4244171, 2182609, 2638537, 2187388]⟩,
⟨54930,96837563238,16819486065,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116500911, 116500911, 89477508, 56769006, 56913538, 56913538, 107152078, 56913538, 56913538, 56913538, 107152078, 53247326, 47585877, 94693991, 173407025, 146572925, 173406590],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3923960, 3923960, 3368208, 3368208, 4450781, 7126887, 7108284, 7108284, 3684417, 7108284, 7108284, 7108284, 3684417, 7609691, 8537136, 4187190, 2195674, 2631211, 2195679]⟩,
⟨51440,95091456176,17358782340,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 90308490, 89512966, 110648344, 110648344, 92256745, 58681314, 58681314, 58681314, 110480300, 58681314, 58681314, 58681314, 110480300, 54901227, 43766851, 93135853, 174006105, 146112177, 174005670],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4408791, 4448989, 3562799, 3562799, 4310345, 6884848, 6884848, 6884848, 3568644, 6884848, 6884848, 6884848, 3568644, 7373509, 9298719, 4265923, 2188435, 2641334, 2188440]⟩,
⟨59598,97221529916,21035732092,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 111205807, 70734161, 70734161, 70734161, 133172387, 70734161, 70734161, 70734161, 133172387, 66177663, 48113672, 94909328, 178090681, 146636601, 174364446],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 3841388, 3841388, 3051298, 3051298, 3543407, 5679376, 5679376, 5679376, 2925617, 5679376, 5679376, 5679376, 2925617, 6083372, 8440916, 4178050, 2139079, 2629813, 2184105]⟩,
⟨49350,96803344711,16785039419,0,0,0,0,[112631412, 112631412, 112631412, 112631412, 112631412, 112631412, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 94698049, 113915453, 173368745, 152256793, 173368310],[3493817, 3493817, 3493817, 3493817, 3493817, 3493817, 3931358, 3931358, 3374685, 3374685, 4459754, 7122823, 7122823, 7122823, 3691815, 7122823, 7122823, 7122823, 3691815, 7624782, 4186985, 3449151, 2196136, 2534539, 2196141]⟩,
⟨29424,138027582067,51458347554,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 203270751, 203270751, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 113915453, 202924353, 152256793, 178209412],[1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1836152, 1836152, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4186985, 3449151, 1839006, 2534539, 2137645]⟩,
⟨50208,96803344711,16785032096,0,0,0,0,[112631412, 112631412, 112631412, 112631412, 112631412, 112631412, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 94698049, 113915453, 173368745, 152256793, 173368310],[3493817, 3493817, 3493817, 3493817, 3493817, 3493817, 3931358, 3931358, 3374685, 3374685, 4459754, 7122823, 7122823, 7122823, 3691815, 7122823, 7122823, 7122823, 3691815, 7624782, 4186985, 3449151, 2196136, 2534539, 2196141]⟩,
⟨47855,128326248143,44285646906,0,0,0,0,[202085843, 202085843, 202085843, 202085843, 202085843, 202085843, 183109872, 183109872, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 82899169, 109101587, 202924353, 150833312, 177235560],[1849138, 1849138, 1849138, 1849138, 1849138, 1849138, 2078431, 2078431, 1839006, 1839006, 1839006, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 2623032, 2231326, 2830993, 4819684, 3616603, 1839006, 2558255, 2149412]⟩,
⟨75098,116487267717,29905580892,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 157296907, 157296907, 164896072, 164896072, 156916409, 99809100, 99809100, 99809100, 180017393, 99809100, 99809100, 99809100, 180017393, 93379677, 57503469, 98740305, 187943855, 147769437, 175139458],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 2450569, 2450569, 2323964, 2323964, 2456908, 3970830, 3970830, 3970830, 2115798, 3970830, 3970830, 3970830, 2115798, 4253603, 7032357, 4016031, 2020020, 2609300, 2174740]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 113259518479139682 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 113259518479139682 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 113259518479139682 ≤ 115778727053322545 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11880761049,0,257153239],
![0,0,0,0],
![207527754680,68812525280,2315937031,3595228],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1181177024],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11544212802,0,282993074],
![0,0,0,0],
![563048075919,1452019550461,136954955605,1524199468],
![7480468011248,0,0,0],
![39845225704011,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738272894,108328713556,31520787291,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,132168634402,16823242397,402136946]
    | 3 => ![414342918279,122075257509,19107126188,437540881]
    | 4 => ![414342918279,132168634402,16823242397,437540881]
    | 5 => ![1066035399583,96854258425,16823242468,566251720]
    | 7 => ![1159061017367,96861310114,16829097259,519178491]
    | 9 => ![1046604164656,95262324906,17796694049,578179003]
    | 10 => ![1158657777937,96854258425,16823242471,519381879]
    | 12 => ![1003826270876,95706995354,17362629207,604436555]
    | 13 => ![1180055721529,97238104648,21040212026,511136488]
    | 15 => ![3443248441147,96854258425,16823242471,519381879]
    | 16 => ![3068686453247,143349296796,49694015203,332468804]
    | 17 => ![3451364092171,96854258425,16823242471,519381879]
    | 18 => ![2755277239796,128697717398,43451060601,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384185,16819430885,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 90334620, 173368745, 145283841, 173368310],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 4379841, 4379841, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 4407471, 2196136, 2659532, 2196141]⟩,
⟨67524,122054646902,19102943672,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89985308, 175905383, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4425122, 2165485, 2661802, 2196141]⟩,
⟨67524,132146384185,16819430885,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89122158, 173368745, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨52162,96837744824,16819487435,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 93761891, 173368745, 146297299, 173368310],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 3156598, 3156598, 4021279, 6430501, 6430501, 6430501, 3752535, 6430501, 6430501, 6430501, 3752535, 6884342, 8978901, 4234290, 2196136, 2637267, 2196141]⟩,
⟨53724,96844795367,16825337095,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 94698049, 173375248, 146574125, 173374812],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 3033808, 3033808, 4020004, 6428531, 6428531, 6428531, 3485254, 6428531, 6428531, 6428531, 3485254, 6882272, 8535252, 4186985, 2196058, 2631185, 2196063]⟩,
⟨51492,95246069905,17792783855,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 93566345, 174449927, 146239475, 174092759],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 3209617, 3209617, 3810978, 6107066, 6107066, 6107066, 3810978, 6107066, 6107066, 6107066, 3810978, 6540066, 9077882, 4244171, 2183072, 2638537, 2187388]⟩,
⟨54930,96837744824,16819485973,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 94693991, 173368745, 146572925, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3486412, 6430501, 6430501, 6430501, 3486412, 6884342, 8537136, 4187190, 2196136, 2631211, 2196141]⟩,
⟨51440,95690668119,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 93135853, 173967825, 146112177, 173967390],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 3326338, 3326338, 3960410, 6248936, 6248936, 6248936, 3960410, 6248936, 6248936, 6248936, 3960410, 6693579, 9298719, 4265923, 2188897, 2641334, 2188902]⟩,
⟨59598,97221528693,21035731926,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 94909328, 178052401, 146636601, 174364446],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2881910, 2881910, 3424932, 5235073, 5235073, 5235073, 3424932, 5235073, 5235073, 5235073, 3424932, 5609143, 8440916, 4178050, 2139542, 2629813, 2184105]⟩,
⟨49350,96837744824,16819499371,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 103936881, 117684838, 173368745, 153371415, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 3796259, 3335045, 2196136, 2515969, 2196141]⟩,
⟨29424,143325230344,49685018250,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 113915453, 202924353, 152256793, 178209412],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1445636, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 4186985, 3449151, 1839006, 2534539, 2137645]⟩,
⟨50208,96837744824,16819492047,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 104137059, 117766509, 173368745, 153395566, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 3789296, 3332757, 2196136, 2515567, 2196141]⟩,
⟨47855,128676031010,43442994185,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 202924353, 202924353, 202924353, 149995914, 149995914, 149995914, 170456466, 149995914, 149995914, 149995914, 202924353, 140333598, 86967597, 110761479, 202943427, 151324149, 177571359],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1900023, 1900023, 1839006, 1839006, 1839006, 2572206, 2572206, 2572206, 2231326, 2572206, 2572206, 2572206, 1839006, 2768288, 4577607, 3558863, 1838848, 2550078, 2145354]⟩,
⟨75098,108310335995,31514504977,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 172243401, 170456466, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 98740305, 189692847, 147769437, 175139458],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 2209734, 2231326, 2642583, 3785147, 3785147, 3785147, 2642583, 3785147, 3785147, 3785147, 2642583, 3975253, 7032357, 4016031, 1998886, 2609300, 2174740]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 113661548819462546 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 113661548819462546 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 113661548819462546 ≤ 116180757393645409 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78395281212,0,0,540810104],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250922388779,36198081072,0,304015246],
![0,0,0,0],
![991691090925,100292415731,5169121340,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773336162],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8715746126,0,237566247],
![0,0,0,0],
![0,488121567292,71007601780,1535135133],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,912008201864,65085620729,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102388833,95119175512,27692073521,453014961]
  | some i => match i.val with
    | 1 => ![449053911388,131218887416,17038146861,402136946]
    | 3 => ![414342921612,121196058116,19306067474,437540819]
    | 4 => ![414342921612,129207920650,17493179349,437540819]
    | 5 => ![763265959145,89420103713,17038146951,626972403]
    | 7 => ![843338141090,90404963163,17614084626,559279780]
    | 9 => ![749996633632,89399879739,17038146951,640373196]
    | 10 => ![822792715215,87386308432,18307402097,574050227]
    | 12 => ![725767134486,90558826679,17038146951,664935211]
    | 13 => ![850367934209,87235521436,23154321559,554735543]
    | 15 => ![2524124246282,87473133084,17614084626,559279780]
    | 16 => ![3426759378876,124567304574,46840840480,274012940]
    | 17 => ![2096816192368,87473133084,17614084626,559279780]
    | 18 => ![1827796305314,110140026717,30121640038,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131196791479,17034300440,140361184,2767682,103142248,3829866,[65773344, 65773344, 65773344, 65773344, 65773344, 65773344, 53637224, 53637224, 148982658, 148982658, 114424791, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 103530719, 147760845, 175818840],[6120087, 6120087, 6120087, 6120087, 6120087, 6120087, 7554012, 7554012, 2589088, 2589088, 3431433, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 3855911, 3813437, 2609444, 2166531]⟩,
⟨67524,121175590330,19301852641,129511539,3006045,95169554,4167044,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 164197540, 164197540, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106049627, 147657552, 175818840],[6566099, 6566099, 6566099, 6566099, 6566099, 6566099, 7915824, 7915824, 2335602, 2335602, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3722767, 2611164, 2166531]⟩,
⟨67524,129186151383,17489259010,129511539,3006045,95169554,4167044,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 146945235, 152035351, 116769385, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 104036109, 147657552, 175818840],[6566099, 6566099, 6566099, 6566099, 6566099, 6566099, 7915824, 7915824, 2623032, 2538229, 3360688, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3792808, 2611164, 2166531]⟩,
⟨52162,89404797747,17034357007,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69887249, 69887249, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 137027219, 72781631, 72781631, 72781631, 137027219, 68093243, 49476399, 103530719, 103530719, 148462589, 175818840],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5746824, 5746824, 2589088, 2589088, 3431433, 5516315, 5516315, 5516315, 2840928, 5516315, 5516315, 5516315, 2840928, 5909422, 8204899, 3813437, 3813437, 2597752, 2166531]⟩,
⟨53724,90389497212,17610196946,0,0,0,0,[105164952, 105164952, 105164952, 105164952, 105164952, 105164952, 75404985, 75404985, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 51451435, 104170395, 104170395, 148700868, 176458516],[3753540, 3753540, 3753540, 3753540, 3753540, 3753540, 5314105, 5314105, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7883331, 3788136, 3788136, 2593782, 2158801]⟩,
⟨51492,89384577058,17034359978,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68972866, 68972866, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 137027219, 72781631, 72781631, 72781631, 137027219, 68093243, 49149102, 103530719, 103530719, 148423102, 175818840],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5829545, 5829545, 2589088, 2589088, 3431433, 5516315, 5516315, 5516315, 2840928, 5516315, 5516315, 5516315, 2840928, 5909422, 8261585, 3813437, 3813437, 2598410, 2166531]⟩,
⟨54930,87371332844,18303404506,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73989200, 73989200, 157497755, 157497755, 120964737, 76941465, 76941465, 76941465, 142326174, 76941465, 76941465, 76941465, 142326174, 71985113, 50944664, 104940441, 104940441, 148639729, 176490781],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5420144, 5420144, 2447223, 2447223, 3243170, 5207773, 5207773, 5207773, 2724511, 5207773, 5207773, 5207773, 2724511, 5579750, 7963215, 3761350, 3761350, 2594801, 2158411]⟩,
⟨51440,90543335734,17034352628,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67303221, 67303221, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 135640196, 72781631, 72781631, 72781631, 135640196, 68093243, 48551465, 103530719, 103530719, 148351000, 175818840],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5981162, 5981162, 2589088, 2589088, 3431433, 5516315, 5516315, 5516315, 2871400, 5516315, 5516315, 5516315, 2871400, 5909422, 8365092, 3813437, 3813437, 2599611, 2166531]⟩,
⟨59598,87220570343,23149498035,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75889405, 75889405, 190014463, 190014463, 144226380, 78841870, 78841870, 78841870, 144226380, 78841870, 78841870, 78841870, 144226380, 78841870, 51624829, 105776070, 110323762, 148721787, 176546920],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5280581, 5280581, 1995000, 1995000, 2682764, 5076257, 5076257, 5076257, 2682764, 5076257, 5076257, 5076257, 2682764, 5076257, 7855999, 3732282, 3574089, 2593434, 2157733]⟩,
⟨49350,87458143393,17610213058,0,0,0,0,[106946805, 106946805, 106946805, 106946805, 106946805, 106946805, 108685524, 108685524, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 92909184, 104170395, 104170395, 153702555, 176458516],[3691558, 3691558, 3691558, 3691558, 3691558, 3691558, 3631076, 3631076, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4277377, 3788136, 3788136, 2510452, 2158801]⟩,
⟨29424,124546289149,46832307008,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 131703436, 136631635, 156388619, 181792063],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3405396, 2957890, 2849619, 2465702, 2094354]⟩,
⟨50208,87458143393,17610205734,0,0,0,0,[106946805, 106946805, 106946805, 106946805, 106946805, 106946805, 108685524, 108685524, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82369334, 104170395, 104170395, 152430971, 176458516],[3691558, 3691558, 3691558, 3691558, 3691558, 3691558, 3631076, 3631076, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4851210, 3788136, 3788136, 2531638, 2158801]⟩,
⟨47855,110121354919,30115738909,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 143243533, 143243533, 202924353, 202924353, 181838619, 115661246, 115661246, 115661246, 202924353, 115661246, 115661246, 115661246, 211580507, 108210675, 75733771, 115612363, 118062144, 151630421, 178536816],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2704357, 2704357, 1839006, 1839006, 2093792, 3391728, 3391728, 3391728, 1839006, 3391728, 3391728, 3391728, 1767691, 3647594, 5291351, 3393098, 3324476, 2544975, 2133689]⟩,
⟨66114,95102943765,27686460337,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88137000, 88137000, 170456466, 170456466, 156473974, 85537061, 85537061, 85537061, 156473974, 85537061, 85537061, 85537061, 156473974, 85537061, 56008771, 107564690, 115363701, 149250690, 176908760],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4518517, 4518517, 2231326, 2231326, 2464280, 4662726, 4662726, 4662726, 2464280, 4662726, 4662726, 4662726, 2464280, 4662726, 7224733, 3670065, 3400063, 2584622, 2153361]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 108707438407713737 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 108707438407713737 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 108707438407713737 ≤ 111126068937981246 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43232149035,0,221477884],
![0,0,0,0],
![1451306575395,112425684190,7709559327,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774401158],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380493,0,221182377],
![0,0,0,0],
![0,339248852594,65151623834,1844862802],
![4228028193261,0,0,0],
![39377743682600,0,0,0],
![0,1071131603143,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,108328718522,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053918085,132168634401,16823242524,402136946]
    | 3 => ![414342916038,122075257507,19107126259,437540839]
    | 4 => ![414342916038,132168634401,16823242524,437540839]
    | 5 => ![1066035406800,96852948535,16823466176,568778589]
    | 7 => ![1159061000360,96861310114,16829096889,519178754]
    | 9 => ![1046604164656,95298258579,17796694083,579173247]
    | 10 => ![1158657773978,96854108237,16823242524,519426353]
    | 12 => ![1003826273535,95298258579,17362629207,605105194]
    | 13 => ![1180055725625,97238129194,21040211901,509640590]
    | 15 => ![1977911036315,96852948535,16823466176,519416449]
    | 16 => ![3790849789636,129091971470,44300409416,332468804]
    | 17 => ![1977911036315,96852948535,16823466176,519416449]
    | 18 => ![3004199694213,128697717398,37061880388,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819431012,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164584035, 164584035, 126407285, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75223921, 63805705, 99609600, 99609600, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2329163, 2329163, 3090717, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326635, 6319644, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,122054646900,19102943743,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179906010, 179906010, 138175194, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102146238, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2117144, 2117144, 2815707, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3979267, 3871989, 2833689, 2312176]⟩,
⟨67524,132146384184,16819431012,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164584035, 164584035, 126407285, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75223921, 62949534, 99609600, 99609600, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2329163, 2329163, 3090717, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326635, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,96836435147,16819711106,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 99609848, 99609848, 138473479, 165603908],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5562158, 3979257, 3979257, 2809154, 2312172]⟩,
⟨53724,96844795367,16825336725,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164623311, 164623311, 126437451, 80422460, 80422460, 80422460, 151412750, 80422460, 80422460, 80422460, 151412750, 75241872, 74500551, 99616102, 99616102, 138750305, 165610162],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2328509, 2328509, 3089872, 4967052, 4967052, 4967052, 2548601, 4967052, 4967052, 4967052, 2548601, 5325393, 5379420, 3978992, 3978992, 2803072, 2312067]⟩,
⟨51492,95281997740,17792783889,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171114665, 170456466, 131423079, 83593646, 83593646, 83593646, 157383194, 83593646, 83593646, 83593646, 157383194, 78208779, 71726722, 99609600, 99609600, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2223373, 2231326, 2964049, 4778362, 4778362, 4778362, 2449132, 4778362, 4778362, 4778362, 2449132, 5120069, 5600328, 3979267, 3979267, 2810424, 2300106]⟩,
⟨54930,96837594660,16819486026,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164584035, 164584035, 126407285, 80403273, 80403273, 80403273, 151376626, 80403273, 80403273, 80403273, 151376626, 75223921, 74490605, 99609600, 99609600, 138749105, 165603660],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2329163, 2329163, 3090717, 4968200, 4968200, 4968200, 2549203, 4968200, 4968200, 4968200, 2549203, 5326635, 5380212, 3979267, 3979267, 2803099, 2312176]⟩,
⟨51440,95281997740,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168202638, 168202638, 129186522, 82171049, 82171049, 82171049, 154704847, 82171049, 82171049, 82171049, 154704847, 76877822, 70671579, 99609600, 99609600, 138288357, 166202740],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2268876, 2268876, 3013186, 4863008, 4863008, 4863008, 2493754, 4863008, 4863008, 4863008, 2493754, 5212178, 5684360, 3979267, 3979267, 2813221, 2302195]⟩,
⟨59598,97221553235,21035731801,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192874572, 192874572, 148135585, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154258, 75018400, 104022041, 104022041, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 1960440, 1960440, 2603200, 4337399, 4337399, 4337399, 2259136, 4337399, 4337399, 4337399, 2259136, 4517645, 5340858, 3793297, 3793297, 2801700, 2295580]⟩,
⟨49350,96836435147,16819723039,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 99609848, 99609848, 141187041, 165603908],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4186985, 3979257, 3979257, 2749538, 2312172]⟩,
⟨29424,129070221038,44292288623,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 233134657, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 130127627, 130127627, 146581988, 171914978],[1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1590114, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2231326, 1839006, 2414262, 2788459, 2992510, 2992510, 2631012, 2213702]⟩,
⟨50208,96836435147,16819715716,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 99609848, 99609848, 141187041, 165603908],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4186985, 3979257, 3979257, 2749538, 2312172]⟩,
⟨47855,128676031010,37054851858,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478382, 189478382, 250671240, 202924353, 202924353, 146733035, 146733035, 146733035, 202924353, 146733035, 146733035, 146733035, 250671240, 137280907, 120012170, 122088020, 122088020, 144241073, 170313477],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2001478, 2001478, 1445636, 1839006, 1839006, 2627694, 2627694, 2627694, 1839006, 2627694, 2627694, 2627694, 1445636, 2835354, 3269853, 3211705, 3211705, 2682442, 2233708]⟩,
⟨75098,108310340960,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 112390814, 115603332, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3607217, 3607217, 1839006, 1839006, 1996217, 3827347, 3827347, 3827347, 1996217, 3827347, 3827347, 3827347, 1996217, 3827347, 4729895, 3502186, 3393350, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 116061648030153021 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 116061648030153021 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 116061648030153021 ≤ 118580856604335884 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111396957248,0,0,477238333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![502023821442,58293149760,0,932961899],
![0,0,0,0],
![1524345539819,108839470466,6597270170,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923264,0,221182376],
![0,0,0,0],
![0,289968374753,61969310250,1975338317],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1143117063319,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102330423,96400817347,27438756789,453014303]
  | some i => match i.val with
    | 1 => ![449053918085,129378238255,17454641037,402136946]
    | 3 => ![414342916526,119492133127,19691624211,437540859]
    | 4 => ![414342916526,126849806303,18026763084,437540859]
    | 5 => ![763266067198,87488351803,17454641037,620826079]
    | 7 => ![833490135562,86683114562,18426477781,565644491]
    | 9 => ![749996704535,87488351803,17454641037,632692844]
    | 10 => ![822792573627,86413381485,18526924872,574050239]
    | 12 => ![725767272399,88564388768,17454641037,655441390]
    | 13 => ![850368108176,87235338469,23154321512,554735747]
    | 15 => ![1475376208521,85972636973,17784761619,592773195]
    | 16 => ![3453683030183,124567304843,43828635620,274012940]
    | 17 => ![1812892917307,85972636973,17784761619,592773195]
    | 18 => ![1851800071793,110140026717,29088567134,332468804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129356441321,17450726958,140361184,2767682,103142248,3829866,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161357879, 161357879, 123929454, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73749383, 63805705, 95541006, 95541011, 132401847, 160586905],[5746710, 5746710, 5746710, 5746710, 5746710, 5746710, 6852295, 6852295, 2382912, 2382912, 3160124, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5439243, 6319644, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,119471942134,19687346747,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176365211, 170456466, 135455703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98025558, 132298554, 160586905],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2159929, 2231326, 2875454, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 4151335, 4046259, 2944815, 2395757]⟩,
⟨67524,126828420099,18022756067,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 165196096, 165196096, 126877362, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75503660, 62949534, 95541006, 96176449, 132298554, 160586905],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2318966, 2318966, 3077549, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5307276, 6407580, 4151335, 4124461, 2944815, 2395757]⟩,
⟨52162,87473359639,17450783437,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68808279, 95541006, 95541011, 133005385, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720398, 5720398, 2382912, 2382912, 3160124, 5077271, 5077271, 5077271, 2598639, 5077271, 5077271, 5077271, 2598639, 5439243, 5844491, 4151335, 4151335, 2929286, 2395757]⟩,
⟨53724,86668253204,18422458132,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 74116251, 74116251, 167877677, 167877677, 128936927, 82012290, 82012290, 82012290, 154405949, 82012290, 82012290, 82012290, 154405949, 76729290, 70540403, 96620395, 96620399, 133214357, 161213438],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 5410026, 5410026, 2274290, 2274290, 3019858, 4872455, 4872455, 4872455, 2498734, 4872455, 4872455, 4872455, 2498734, 5222457, 5694807, 4105686, 4105686, 2924695, 2385318]⟩,
⟨51492,87473359639,17450786407,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68480982, 95541006, 95541011, 132965898, 160586905],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5783251, 5783251, 2382912, 2382912, 3160124, 5077271, 5077271, 5077271, 2598639, 5077271, 5077271, 5077271, 2598639, 5439243, 5874212, 4151335, 4151335, 2930154, 2395757]⟩,
⟨54930,86398563943,18522891621,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 168551550, 168551550, 129454489, 82341494, 82341494, 82341494, 155025747, 82341494, 82341494, 82341494, 155025747, 77037287, 70276544, 96399547, 96731963, 133182524, 161191659],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5457306, 5457306, 2263063, 2263063, 3007299, 4852867, 4852867, 4852867, 2488408, 4852867, 4852867, 4852867, 2488408, 5201142, 5715821, 4115026, 4100967, 2925395, 2385681]⟩,
⟨51440,88549221807,17450779058,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 67883344, 95541006, 95541011, 132893796, 160586905],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5905356, 5905356, 2382912, 2382912, 3160124, 5077271, 5077271, 5077271, 2598639, 5077271, 5077271, 5077271, 2598639, 5439243, 5928482, 4151335, 4151335, 2931738, 2395757]⟩,
⟨59598,87220387406,23149497988,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199595537, 199595537, 153297551, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 96906993, 101871467, 133264583, 161247799],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5338469, 5338469, 1879229, 1879229, 2517200, 4590239, 4590239, 4590239, 2411388, 4590239, 4590239, 4590239, 2411388, 4590239, 5661652, 4093565, 3883609, 2923592, 2384746]⟩,
⟨49350,85957891028,17780862325,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 86372969, 95907661, 95907665, 135124484, 160953560],[3944865, 3944865, 3944865, 3944865, 3944865, 3944865, 3594443, 3594443, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4612989, 4135829, 4135828, 2882730, 2389648]⟩,
⟨29424,124546289418,43820591464,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 165264885, 165264885, 165264885, 202924353, 165264885, 165264885, 165264885, 202924353, 154618988, 135169271, 124833774, 124833779, 141011534, 166547754],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2317820, 2317820, 2317820, 1839006, 2317820, 2317820, 2317820, 1839006, 2495184, 2881746, 3134793, 3134793, 2753394, 2296447]⟩,
⟨50208,85957891028,17780855001,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 95907661, 95907665, 136128867, 160953560],[3944865, 3944865, 3944865, 3944865, 3944865, 3944865, 3594443, 3594443, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4186985, 4135829, 4135828, 2860664, 2389648]⟩,
⟨47855,110121354919,29082833821,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 130628824, 130628824, 202924353, 202924353, 183874262, 116956038, 116956038, 116956038, 202924353, 116956038, 116956038, 116956038, 202924353, 109422060, 95657722, 108462443, 108462447, 136244647, 163286563],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2981499, 2981499, 1839006, 1839006, 2069194, 3355459, 3355459, 3355459, 1839006, 3355459, 3355459, 3355459, 1839006, 3605455, 4146399, 3638836, 3638836, 2858121, 2350779]⟩,
⟨66114,96384377405,27433184754,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 104348709, 106630055, 133793485, 161609639],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4699648, 4699648, 1839006, 1839006, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 5318557, 3781934, 3702576, 2911972, 2378718]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 105245712739028394 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 105245712739028394 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 105245712739028394 ≤ 107664343269295903 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111396957248,0,0,477238333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![502023821442,57463902626,0,930136344],
![0,0,0,0],
![1524345539819,109471251500,6402502528,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923264,0,221182376],
![0,0,0,0],
![0,337494345017,66000451783,1804922626],
![4228028193261,0,0,0],
![39377743682600,0,0,0],
![0,1069130689516,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102330423,100408335816,26646669777,453014303]
  | some i => match i.val with
    | 1 => ![449053918085,130143541662,17281471299,402136946]
    | 3 => ![414342916526,120200589483,19531317843,437540859]
    | 4 => ![414342916526,129175603060,17500492472,437540859]
    | 5 => ![763266067198,89393665769,17281471299,651169660]
    | 7 => ![822603342292,86411740629,18485721537,574199352]
    | 9 => ![749996704535,89278411089,17302500480,650207457]
    | 10 => ![822792573627,86413425915,18526924786,574050793]
    | 12 => ![725767272399,89393665769,17281471299,655441390]
    | 13 => ![850368108176,87235371521,23154321509,554735543]
    | 15 => ![1812892917307,86170092997,17979529187,595598433]
    | 16 => ![3525360231104,124567304574,44682956364,274012940]
    | 17 => ![1812892917307,86170092997,17979529187,595598433]
    | 18 => ![1808823871989,120513345243,28887880073,290438536]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130121620409,17277585350,140361184,2767682,103142248,3829866,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 143559294, 77621338, 77621338, 77621338, 143559294, 72621191, 63805705, 99609600, 99609600, 137460021, 165603660],[5746710, 5746710, 5746710, 5746710, 5746710, 5746710, 6852295, 6852295, 2424036, 2424036, 3213229, 5160723, 5160723, 5160723, 2697420, 5160723, 5160723, 5160723, 2697420, 5529093, 6319644, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,120180283405,19527066420,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 173983113, 173983113, 133626154, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102108434, 137356728, 165603660],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2188712, 2188712, 2915648, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3979267, 3873587, 2833689, 2312176]⟩,
⟨67524,129153839043,17496570944,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160358839, 160358839, 123162150, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 73292766, 62949534, 99609600, 99852860, 137356728, 165603660],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2399556, 2399556, 3181618, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5475608, 6407580, 3979267, 3968979, 2833689, 2312176]⟩,
⟨52162,89378364098,17277641829,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 146139034, 77621338, 77621338, 77621338, 146139034, 72621191, 68808279, 99609600, 99609600, 138063559, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720398, 5720398, 2424036, 2424036, 3213229, 5160723, 5160723, 5160723, 2640744, 5160723, 5160723, 5160723, 2640744, 5529093, 5844491, 3979267, 3979267, 2818160, 2312176]⟩,
⟨53724,86396923355,18481692264,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 166968484, 146945235, 128238629, 81568127, 81568127, 81568127, 153569716, 81568127, 81568127, 81568127, 153569716, 76313739, 70271873, 100947123, 100947123, 138240135, 166208029],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5458143, 5458143, 2289437, 2623032, 3039418, 4898883, 4898883, 4898883, 2512666, 4898883, 4898883, 4898883, 2512666, 5251215, 5716193, 3922701, 3922701, 2814280, 2302107]⟩,
⟨51492,89263128140,17298670564,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 159030565, 159030565, 122141980, 77690259, 77690259, 77690259, 146268792, 77690259, 77690259, 77321941, 146268792, 72685672, 68480982, 99632956, 99632956, 138024072, 165627016],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5783251, 5783251, 2421686, 2421686, 3210194, 5155953, 5155953, 5155953, 2637893, 5155953, 5155953, 5181443, 2637893, 5523957, 5874212, 3978280, 3978280, 2819027, 2311787]⟩,
⟨54930,86398608367,18522891535,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 167244906, 167244906, 128450932, 81703166, 81703166, 81703166, 153823956, 81703166, 81703166, 81703166, 153823956, 76440079, 70276544, 100951032, 100951032, 138240698, 166208414],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5457306, 5457306, 2284832, 2284832, 3033471, 4890848, 4890848, 4890848, 2508430, 4890848, 4890848, 4890848, 2508430, 5242471, 5715821, 3922536, 3922536, 2814268, 2302100]⟩,
⟨51440,89378364098,17277637450,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 146139034, 77621338, 77621338, 77621338, 146139034, 72621191, 67883344, 99609600, 99609600, 137951970, 165603660],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5905356, 5905356, 2424036, 2424036, 3213229, 5160723, 5160723, 5160723, 2640744, 5160723, 5160723, 5160723, 2640744, 5529093, 5928482, 3979267, 3979267, 2820611, 2312176]⟩,
⟨59598,87220420453,23149497985,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 198288892, 198288892, 152293994, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 102863510, 102863510, 138322757, 166264554],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5338469, 5338469, 1895017, 1895017, 2533920, 4590239, 4590239, 4590239, 2411388, 4590239, 4590239, 4590239, 2411388, 4590239, 5661652, 3841654, 3841654, 2812465, 2301165]⟩,
⟨49350,86155314976,17975598254,0,0,0,0,[101399615, 101399615, 101399615, 101399615, 101399615, 101399615, 110940436, 110940436, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 100384911, 100384911, 141187041, 166378971],[3903565, 3903565, 3903565, 3903565, 3903565, 3903565, 3552638, 3552638, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4186985, 3946478, 3946478, 2749538, 2299259]⟩,
⟨29424,124546289149,44674773428,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 167426494, 167426494, 167426494, 202924353, 167426494, 167426494, 167426494, 202924353, 156641352, 136937240, 130043569, 130043569, 146283005, 171710433],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1445636, 2231326, 2281807, 2281807, 2281807, 1839006, 2281807, 2281807, 2281807, 1839006, 2461491, 2842905, 2994357, 2994357, 2637581, 2216174]⟩,
⟨50208,86155314976,17975590930,0,0,0,0,[101399615, 101399615, 101399615, 101399615, 101399615, 101399615, 110940436, 110940436, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 100384911, 100384911, 141187041, 166378971],[3903565, 3903565, 3903565, 3903565, 3903565, 3903565, 3552638, 3552638, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4186985, 3946478, 3946478, 2749538, 2299259]⟩,
⟨47855,120492988360,28882179361,0,0,0,0,[193801122, 193801122, 193801122, 193801122, 193801122, 193801122, 128243799, 128243799, 236753825, 236753825, 181836649, 115659982, 115659982, 115659982, 202924353, 115659982, 115659982, 115659982, 202924353, 108209493, 94597685, 112500474, 112500474, 141174932, 168215825],[1949245, 1949245, 1949245, 1949245, 1949245, 1949245, 3039274, 3039274, 1560297, 1560297, 2093816, 3391764, 3391764, 3391764, 1839006, 3391764, 3391764, 3391764, 1839006, 3647635, 4192057, 3498372, 3498372, 2749804, 2268656]⟩,
⟨66114,100391244876,26641226412,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 106989999, 110011232, 138851659, 166626394],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4699648, 4699648, 1839006, 1839006, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 4317490, 4317490, 2247057, 4317490, 5318557, 3690055, 3584961, 2800845, 2295137]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 107189567692773614 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 107189567692773614 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 107189567692773614 ≤ 109608198223041123 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80

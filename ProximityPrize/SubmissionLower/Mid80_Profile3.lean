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
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = (444658135702744084067 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_25_0_0_0

section Prof_p_31_25_25_0_0
def p_31_25_25_0_0 : Profile := ⟨HS136, ML282, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = (61667970472818990331 / 60715281375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ML225.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_25_25_0_0

section Prof_p_31_25_8_0_0
def p_31_25_8_0_0 : Profile := ⟨HS137, ML283, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = (185998799458099597493 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_25_8_0_0

section Prof_p_31_27_24_0_0
def p_31_27_24_0_0 : Profile := ⟨HS138, ML284, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = (2597734705454857321 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_27_24_0_0

section Prof_p_31_27_3_0_0
def p_31_27_3_0_0 : Profile := ⟨HS139, ML287, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = (282187331938061879027 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ML289.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_27_3_0_0

section Prof_p_31_27_9_0_0
def p_31_27_9_0_0 : Profile := ⟨HS140, ML290, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = (7749518392841119463 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_27_9_0_0

section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS141, ML293, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = (18472491477742929497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0

section Prof_p_31_31_11_0_0
def p_31_31_11_0_0 : Profile := ⟨HS142, ML296, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = (116395450639404663437 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_11_0_0

section Prof_p_31_31_15_0_0
def p_31_31_15_0_0 : Profile := ⟨HS143, ML299, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = (114964264915573570109 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_15_0_0

section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS144, ML302, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = (18472491477742929497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0

section Prof_p_31_31_17_0_0
def p_31_31_17_0_0 : Profile := ⟨HS145, ML305, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = (18370166273178706997 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_17_0_0

section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile := ⟨HS146, ML306, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = (275876766907076073731 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ML308.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_23_0_0

section Prof_p_31_31_27_0_0
def p_31_31_27_0_0 : Profile := ⟨HS147, ML309, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = (38797578485673326479 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_27_0_0

section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS148, ML312, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = (38556858564500250043 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS149, ML315, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (38320516577729628703 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_31_31_7_0_0
def p_31_31_7_0_0 : Profile := ⟨HS150, ML316, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ML317.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = (275876766907076073731 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ML318.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_31_7_0_0

section Prof_p_31_3_0_0_0
def p_31_3_0_0_0 : Profile := ⟨HS151, ML319, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = (11813537238142492141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_3_0_0_0

section Prof_p_31_3_1_0_0
def p_31_3_1_0_0 : Profile := ⟨HS152, ML322, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = (11750193063888449641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_3_1_0_0

section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS153, ML323, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = (178962625049951887351 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0

section Prof_p_31_8_0_0_0
def p_31_8_0_0_0 : Profile := ⟨HS154, ML326, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = (448036977661862221817 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_8_0_0_0

section Prof_p_31_8_8_0_0
def p_31_8_8_0_0 : Profile := ⟨HS155, ML329, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = (187673781935812592243 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0

section Prof_p_31_9_1_0_0
def p_31_9_1_0_0 : Profile := ⟨HS156, ML330, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = (442345586079592655567 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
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
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = (186225706810476247493 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_9_8_0_0

section Prof_p_31_9_9_0_0
def p_31_9_9_0_0 : Profile := ⟨HS158, ML332, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = (185234614114839920993 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_31_9_9_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS159, ML333, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML334.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = (7521630525897369906841 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML335.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_9_0_0_0_0
def p_9_0_0_0_0 : Profile := ⟨HS160, ML336, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = (46000540499192768269 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ML338.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_9_0_0_0_0

section Prof_p_9_1_1_0_0
def p_9_1_1_0_0 : Profile := ⟨HS161, ML339, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = (45470495181164292019 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ML338.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_9_1_1_0_0

section Prof_p_9_8_8_0_0
def p_9_8_8_0_0 : Profile := ⟨HS162, ML340, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = (1103647218660181961 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ML342.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_9_8_8_0_0

section Prof_p_9_9_0_0_0
def p_9_9_0_0_0 : Profile := ⟨HS163, ML343, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ML344.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = (2824208860591227528947 / 2493624963375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_9_9_0_0_0

section Prof_p_9_9_8_0_0
def p_9_9_8_0_0 : Profile := ⟨HS164, ML346, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = (1095802132427266211 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ML342.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_9_9_8_0_0

section Prof_pk1_10_10_0_0
def pk1_10_10_0_0 : Profile := ⟨HS165, ML347, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ML348.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = (58597685632135698491 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_10_10_0_0

section Prof_pk1_10_10_2_0
def pk1_10_10_2_0 : Profile := ⟨HS166, ML350, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = (881446421657524222889 / 912147701535 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_10_10_2_0

section Prof_pk1_10_10_8_0
def pk1_10_10_8_0 : Profile := ⟨HS167, ML353, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ML354.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = (22695171182835083 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_10_10_8_0

section Prof_pk1_10_2_0_0
def pk1_10_2_0_0 : Profile := ⟨HS168, ML356, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = (12343689836077201891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_10_2_0_0

section Prof_pk1_14_10_0_0
def pk1_14_10_0_0 : Profile := ⟨HS169, ML357, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = (57793670352841632491 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_14_10_0_0

section Prof_pk1_14_10_10_0
def pk1_14_10_10_0 : Profile := ⟨HS170, ML358, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = (121036596935507736053 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_14_10_10_0

section Prof_pk1_14_14_0_0
def pk1_14_14_0_0 : Profile := ⟨HS171, ML359, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ML360.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = (57242371798528188491 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_14_14_0_0

section Prof_pk1_14_14_10_0
def pk1_14_14_10_0 : Profile := ⟨HS172, ML362, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ML363.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = (119763254788916341397 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ML364.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_14_14_10_0

section Prof_pk1_14_14_12_0
def pk1_14_14_12_0 : Profile := ⟨HS173, ML365, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ML366.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = (7901723360946158963 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ML367.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_14_14_12_0

section Prof_pk1_14_14_8_0
def pk1_14_14_8_0 : Profile := ⟨HS174, ML368, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ML369.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = (7990243012345904963 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_14_14_8_0

section Prof_pk1_14_2_2_0
def pk1_14_2_2_0 : Profile := ⟨HS175, ML371, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = (183279386431281299821 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_14_2_2_0

section Prof_pk1_18_18_0_0
def pk1_18_18_0_0 : Profile := ⟨HS176, ML372, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = (325989234723156052381 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_18_18_0_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS177, ML373, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (4921943160320373803239 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_18_18_2_0
def pk1_18_18_2_0 : Profile := ⟨HS178, ML374, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ML375.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = (4921943160320373803239 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12231082516,0,228564036],
![0,0,0,0],
![445757230131,85707779558,3823003868,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1026313329],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677825],
![0,0,0,0],
![204768357123,388379591897,60501904730,1933068957],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069386490193,68115575776,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526168823,105042132848,17713404108,491921327]
  | some i => match i.val with
    | 1 => ![448961411439,132971423501,16631964079,402054256]
    | 3 => ![414257558138,122818471932,18929328195,437450639]
    | 4 => ![414257558138,132971423501,16631964079,437450639]
    | 5 => ![1379896525519,104746751545,17488178104,524585427]
    | 7 => ![1510636588171,105741497675,18246188647,477003111]
    | 9 => ![1353830316686,104946777597,20651633232,535532923]
    | 10 => ![1509435478983,105722456682,18231680863,477409363]
    | 12 => ![1289366760072,105563363090,20342252676,562606809]
    | 13 => ![1519722013252,105885553567,19203984783,473930438]
    | 15 => ![1955690164022,104746751545,17488178104,498227972]
    | 16 => ![2573566243746,134971159151,38058665309,273956488]
    | 17 => ![1644438584982,104746751545,17488178104,498227972]
    | 18 => ![1612537152195,105652081741,18178072059,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132949167605,16628199442,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 89934709, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 3509078, 3509078, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6428482, 10403645, 4697407, 4426769, 2830838, 2311701]⟩,
⟨67524,122797855813,18925192516,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92486845, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4297835, 2833107, 2311701]⟩,
⟨67524,132949167605,16628199442,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 89934709, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4426769, 2833107, 2311701]⟩,
⟨52162,104729054142,17484331648,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 90885875, 90885875, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 3106225, 5747876, 5747876, 5747876, 3106225, 6158834, 8096603, 4378716, 4378716, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 148086823, 148086823, 113736775, 72344022, 72344022, 72344022, 134841962, 72344022, 72344022, 72344022, 134841962, 67683824, 53317536, 91727947, 91727947, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2603478, 2603478, 3454657, 5550026, 5550026, 5550026, 2888344, 5550026, 5550026, 5550026, 2888344, 5945379, 7598104, 4336175, 4336175, 2793417, 2291110]⟩,
⟨51492,104929047888,20647278825,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 124034295, 80229210, 80229210, 80229210, 124034295, 80229210, 80229210, 80229210, 124034295, 75061070, 49449007, 91044509, 94400149, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2646486, 2646486, 3156539, 4979223, 4979223, 4979223, 3156539, 4979223, 4979223, 4979223, 3156539, 5336809, 8207957, 4370702, 4201175, 2803669, 2296429]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 147989475, 147989475, 113662008, 72296465, 72296465, 72296465, 134759176, 72296465, 72296465, 72296465, 134759176, 67639331, 53287903, 91711830, 91711830, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2605099, 2605099, 3457257, 5553813, 5553813, 5553813, 2890162, 5553813, 5553813, 5553813, 2890162, 5949418, 7602335, 4336989, 4336989, 2793496, 2291151]⟩,
⟨51440,105545533798,20337940888,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 78897140, 78897140, 78897140, 119591226, 78897140, 78897140, 78897140, 119591226, 74112233, 47858641, 90097255, 94056459, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2761247, 2761247, 3280970, 5071390, 5071390, 5071390, 3280970, 5071390, 5071390, 5071390, 3280970, 5409235, 8483708, 4418557, 4218538, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821177,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 154513750, 154513750, 118672920, 75483734, 75483734, 75483734, 135468169, 75483734, 75483734, 75483734, 135468169, 70621285, 53541682, 92791960, 92791960, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2496425, 2496425, 3306688, 5307565, 5307565, 5307565, 2874589, 5307565, 5307565, 5307565, 2874589, 5687197, 7566102, 4282421, 4282421, 2792823, 2290802]⟩,
⟨49350,104729054142,17484343579,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 64297355, 90885875, 90885875, 140488309, 166554826],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3729546, 3729546, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 6267860, 4378716, 4378716, 2764321, 2295857]⟩,
⟨29424,134948580283,38051594295,0,0,0,0,[208582312, 208582312, 208582312, 208582312, 208582312, 202924353, 177379802, 177379802, 202924353, 202924353, 170456466, 137290473, 137290473, 137290473, 202924353, 137290473, 137290473, 137290473, 202924353, 128446608, 79540835, 108967810, 113737577, 142327365, 169004244],[1792024, 1792024, 1792024, 1792024, 1792024, 1838628, 2147228, 2147228, 1838628, 1838628, 2230868, 2834562, 2834562, 2834562, 1838628, 2834562, 2834562, 2834562, 1838628, 3032970, 5026852, 3620513, 3454629, 2723926, 2255058]⟩,
⟨50208,104729054142,17484336257,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 56618538, 90885875, 90885875, 139561895, 166554826],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3729546, 3729546, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 7144785, 4378716, 4378716, 2784670, 2295857]⟩,
⟨47855,105634238121,18174128330,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 147629753, 147629753, 113385727, 72120732, 72120732, 72120732, 135782908, 72120732, 72120732, 72120732, 135782908, 67474918, 55831499, 91652276, 91652276, 139466943, 167047331],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3544896, 3544896, 2611091, 2611091, 3466866, 5567806, 5567806, 5567806, 2867676, 5567806, 5567806, 5567806, 2867676, 5964345, 7246061, 4339998, 4339998, 2786755, 2287654]⟩,
⟨54277,105024387739,17709486387,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 144511775, 144511775, 110990991, 70597523, 70597523, 70597523, 131801717, 70597523, 70597523, 70597523, 131801717, 66049830, 52229301, 91136078, 91136078, 139032354, 166750013],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 3916342, 3916342, 2675945, 2675945, 3550150, 5689089, 5689089, 5689089, 2955124, 5689089, 5689089, 5689089, 2955124, 6093728, 7759120, 4366076, 4366076, 2796301, 2292606]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 102185230479037366 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 102185230479037366 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 102185230479037366 ≤ 104510274923504411 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12231082516,0,228564036],
![0,0,0,0],
![61465391241,59853959846,1966464013,125015955],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1076302941],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11337388903,0,289247663],
![0,0,0,0],
![496008995722,360893989719,52922937172,2253065879],
![2828931200479,0,0,0],
![40158989879505,0,0,0],
![0,1143525523464,73035135405,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426800859,108113149202,16873854204,561298893]
  | some i => match i.val with
    | 1 => ![448961411439,132971423501,16631963794,402054099]
    | 3 => ![414257559585,122818471934,18929327873,437451256]
    | 4 => ![414257559585,132971423501,16631963794,437451256]
    | 5 => ![1379896529750,104746840455,17488178220,524585427]
    | 7 => ![1510636588171,105741497675,18246188763,477003111]
    | 9 => ![1353830289897,104946777597,20651633448,535532923]
    | 10 => ![1509435478983,105722456682,18231681062,477409363]
    | 12 => ![1289366741649,105563452000,20342252963,562606809]
    | 13 => ![1519722013252,105885553567,19203985007,473930438]
    | 15 => ![1680564476488,104746840455,17488178220,498228366]
    | 16 => ![2274184890820,125189467474,35722630181,332400310]
    | 17 => ![1447879270048,104746840455,17488178220,498228366]
    | 18 => ![1413691547008,104701652748,18115665856,510391938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132949167605,16628199157,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75838149, 79452844, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 5283043, 5032941, 2941942, 2395265]⟩,
⟨67524,122797855815,18925192194,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 54858333, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 75229576, 82004980, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7378119, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5325150, 4871889, 2944211, 2395265]⟩,
⟨67524,132949167605,16628199157,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 75229576, 79452844, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5325150, 5032941, 2944211, 2395265]⟩,
⟨52162,104729143038,17484331764,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 99344049, 63773390, 63773390, 63773390, 99344049, 63773390, 63773390, 63773390, 99344049, 59665286, 47796436, 80404006, 80404010, 133716334, 161538071],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 3989678, 6321664, 6321664, 6321664, 3989678, 6321664, 6321664, 6321664, 3989678, 6769965, 8495493, 4967129, 4967129, 2913069, 2379421]⟩,
⟨53724,105723639613,18242215705,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 104168822, 66258193, 66258193, 66258193, 108355132, 66258193, 66258193, 66258193, 108355132, 61990025, 51021891, 81246078, 81246082, 134105471, 161823079],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 3787413, 6074811, 6074811, 6074811, 3641821, 6074811, 6074811, 6074811, 3641821, 6504793, 7949408, 4917035, 4917035, 2904521, 2374674]⟩,
⟨51492,104929047888,20647279041,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 74143381, 74143381, 74143381, 97547466, 74143381, 74143381, 74143381, 97547466, 69367271, 47153362, 83125625, 83918285, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5406755, 5406755, 5406755, 4065643, 5406755, 5406755, 5406755, 4065643, 5792540, 8617323, 4805223, 4758068, 2914773, 2379992]⟩,
⟨54930,105704601696,18227713061,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 104094055, 66210636, 66210636, 66210636, 108272346, 66210636, 66210636, 66210636, 108272346, 61945532, 50992258, 81229961, 81229966, 134101896, 161820633],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 3790013, 6079129, 6079129, 6079129, 3644700, 6079129, 6079129, 6079129, 3644700, 6509362, 7954079, 4917994, 4917994, 2904600, 2374715]⟩,
⟨51440,105545622694,20337941175,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 73129213, 73129213, 73129213, 93104397, 73129213, 73129213, 73129213, 93104397, 68418433, 45562996, 81995181, 83574595, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5487507, 5487507, 5487507, 4266637, 5487507, 5487507, 5487507, 4266637, 5878684, 8923020, 4872472, 4778514, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821401,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 108981339, 69397905, 69397905, 69397905, 108981339, 69397905, 69397905, 69397905, 108981339, 64927486, 51246037, 82310091, 82310096, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3620042, 5789758, 5789758, 5789758, 3620042, 5789758, 5789758, 5789758, 3620042, 6203153, 7914083, 4853738, 4853738, 2903927, 2374366]⟩,
⟨49350,104729143038,17484343695,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 130542878, 130542878, 100262302, 63773390, 63773390, 63773390, 120067201, 63773390, 63773390, 63773390, 120067201, 59665286, 55214144, 80404006, 80404010, 134611247, 161538071],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3729546, 3729546, 2982774, 2982774, 3950852, 6321664, 6321664, 6321664, 3267640, 6321664, 6321664, 6321664, 3267640, 6769965, 7327318, 4967129, 4967129, 2893412, 2379421]⟩,
⟨29424,125168468421,35715936454,0,0,0,0,[184318056, 184318056, 170456466, 184318056, 170456466, 170456466, 156745315, 146945235, 189299701, 189299701, 160981740, 123546985, 123546985, 123546985, 160981740, 123546985, 123546985, 123546985, 160981740, 115588434, 69859219, 99265127, 100660617, 136378108, 163377868],[2063408, 2063408, 2230868, 2063408, 2230868, 2230868, 2459254, 2622493, 2003225, 2003225, 2388688, 3170187, 3170187, 3170187, 2388688, 3170187, 3170187, 3170187, 2388688, 3393071, 5747876, 3993016, 3934010, 2854602, 2348776]⟩,
⟨50208,104729143038,17484336373,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 122329315, 122329315, 100262302, 63773390, 63773390, 63773390, 104029672, 63773390, 63773390, 63773390, 104029672, 59665286, 49473623, 80404006, 80404010, 133918679, 161538071],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3970685, 3970685, 3204288, 3204288, 3950852, 6321664, 6321664, 6321664, 3792253, 6321664, 6321664, 6321664, 3792253, 6769965, 8203695, 4967129, 4967129, 2908624, 2379421]⟩,
⟨47855,104683962629,18111732205,0,0,0,0,[114576823, 114576823, 114576823, 114576823, 114576823, 114576823, 97436901, 97436901, 119558468, 119558468, 101673325, 65830331, 65830331, 65830331, 101673325, 65830331, 65830331, 65830331, 101673325, 61589725, 48630185, 81101080, 81101085, 133816922, 161625673],[3425441, 3425441, 3425441, 3425441, 3425441, 3425441, 4070318, 4070318, 3281888, 3281888, 3891190, 6113657, 6113657, 6113657, 3891190, 6113657, 6113657, 6113657, 3891190, 6548044, 8349743, 4925661, 4925661, 2910859, 2377962]⟩,
⟨47901,108094908101,16870105551,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 115403567, 115403567, 97096292, 61759600, 61759600, 61759600, 98139970, 61759600, 61759600, 61759600, 98139970, 57781219, 47365444, 79721555, 79721559, 133664337, 160855620],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4226264, 4226264, 3398248, 3398248, 4084720, 6528455, 6528455, 6528455, 4040591, 6528455, 6528455, 6528455, 4040591, 6995172, 8577144, 5014348, 5014348, 2914211, 2390789]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 97927364412604858 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 97927364412604858 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 97927364412604858 ≤ 100206386119338616 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12231082516,0,228564036],
![0,0,0,0],
![61465391241,60748314033,1545917216,125015955],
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
![496008995722,409634411759,59251863197,1863508975],
![4058106892393,0,0,0],
![40629232164245,0,0,0],
![0,1068874195501,71642703962,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526168823,105042132848,17713404037,491921327]
  | some i => match i.val with
    | 1 => ![448961411439,132971423501,16631963901,402054864]
    | 3 => ![414257563487,122818471932,18929328017,442599318]
    | 4 => ![414257563487,132971423501,16631963901,437450642]
    | 5 => ![1379896529750,104746751545,17488177926,524585427]
    | 7 => ![1510636588171,105741497675,18246188495,477003111]
    | 9 => ![1353830289897,104946777597,20651633203,535532923]
    | 10 => ![1509435478983,105722456682,18231681280,477409363]
    | 12 => ![1289366741649,105563363090,20342252538,562606809]
    | 13 => ![1519722013252,105885553567,19203985226,473930438]
    | 15 => ![1955690164022,104746751545,17488177926,498227894]
    | 16 => ![2503756333686,132484521144,38942767115,273956488]
    | 17 => ![1514403372411,104746751545,17488177926,498227894]
    | 18 => ![1571521046185,105652081741,18178072373,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132949167605,16628199264,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81610458, 86016431, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7256600, 11065507, 4895359, 4633251, 2830838, 2311701]⟩,
⟨67524,122797855813,18925192338,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 53748584, 56909178, 66513043, 54424538, 36044806, 81100506, 88568567, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7536562, 7107386, 6051674, 7440053, 11332644, 4925695, 4495786, 2833107, 2311701]⟩,
⟨67524,132949167605,16628199264,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81100506, 86016431, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4925695, 4633251, 2833107, 2311701]⟩,
⟨52162,104729054142,17484331470,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4576667, 4576667, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215437,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 87809669, 87809669, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 3877315, 6208069, 6208069, 6208069, 3641821, 6208069, 6208069, 6208069, 3641821, 6650616, 7949408, 4534126, 4534126, 2793417, 2291110]⟩,
⟨51492,104929047888,20647278796,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 87716986, 90481871, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5516522, 5516522, 5516522, 4065643, 5516522, 5516522, 5516522, 4065643, 5909638, 8617323, 4538808, 4399126, 2803669, 2296429]⟩,
⟨54930,105704601696,18227713279,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 87793553, 87793553, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 3880476, 6212952, 6212952, 6212952, 3644700, 6212952, 6212952, 6212952, 3644700, 6655747, 7954079, 4534940, 4534940, 2793496, 2291151]⟩,
⟨51440,105545533798,20337940750,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 86769732, 90138181, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5597274, 5597274, 5597274, 4266637, 5597274, 5597274, 5597274, 4266637, 5995782, 8923020, 4588438, 4416490, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821619,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 88873683, 88873683, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3691119, 5914919, 5914919, 5914919, 3620042, 5914919, 5914919, 5914919, 3620042, 6335597, 7914083, 4480372, 4480372, 2792823, 2290802]⟩,
⟨49350,104729054142,17484343401,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 86967597, 86967597, 140488309, 166554826],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 6503593, 4576667, 4576667, 2764321, 2295857]⟩,
⟨29424,132462343887,38935553312,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 172568235, 170456466, 202924353, 170456466, 176804659, 132724203, 132724203, 132724203, 170456466, 132724203, 132724203, 132724203, 176804659, 124174482, 75522923, 104614471, 110801446, 142119582, 168862092],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2205356, 2230868, 1838628, 2230868, 2154176, 2934861, 2934861, 2934861, 2230868, 2934861, 2934861, 2934861, 2154176, 3152613, 5304853, 3771914, 3556742, 2728490, 2257425]⟩,
⟨50208,104729054142,17484336079,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 104378338, 104378338, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 108614762, 62394813, 62394813, 62394813, 108614762, 58375513, 51114824, 86967597, 86967597, 139174856, 166554826],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3780127, 3780127, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3632791, 6463227, 6463227, 6463227, 3632791, 6918699, 7934762, 4576667, 4576667, 2793171, 2295857]⟩,
⟨47855,105634238121,18174128643,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 87733999, 87733999, 139344862, 166963811],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3643213, 3643213, 2943075, 2943075, 3892158, 6230998, 6230998, 6230998, 3495878, 6230998, 6230998, 6230998, 3495878, 6674706, 7712682, 4537949, 4537949, 2789437, 2289045]⟩,
⟨54277,105024387739,17709486316,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 87217800, 87217800, 139032354, 166750013],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 3916342, 3916342, 3161963, 3161963, 3993415, 6387412, 6387412, 6387412, 3747555, 6387412, 6387412, 6387412, 3747555, 6839044, 8124036, 4564027, 4564027, 2796301, 2292606]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 101016725692076092 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 101016725692076092 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 101016725692076092 ≤ 103341770136543137 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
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
![496008995722,361537142103,53690144835,2194306468],
![2802245993543,0,0,0],
![40185675086441,0,0,0],
![0,1144694655985,72145440471,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636632113,530235103]
  | some i => match i.val with
    | 1 => ![448961414032,133525470175,16506596629,402054099]
    | 3 => ![414257560475,123331363792,18813273035,437451355]
    | 4 => ![414257560475,133525470175,16506596629,437451355]
    | 5 => ![1065815782767,96834254922,16819776744,566135063]
    | 7 => ![1158822202278,96841355076,16825630181,519071218]
    | 9 => ![1046388546821,94976721720,17793027688,578059888]
    | 10 => ![1158419075559,96834254922,16819776744,519275582]
    | 12 => ![1003619624609,96183991249,17359052431,604312031]
    | 13 => ![1179812614908,97218071984,21035877181,508473790]
    | 15 => ![1660853924722,96834254922,16819776744,519275582]
    | 16 => ![2061242198600,127794671505,35575210494,277738985]
    | 17 => ![1380412521870,96834254922,16819776744,519275582]
    | 18 => ![1346472169594,97734509088,17442994983,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124797,16502852239,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75370193, 80441204, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 5315421, 4964916, 2941942, 2395265]⟩,
⟨67524,123310664837,18809156100,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 83003685, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5357528, 4812477, 2944211, 2395265]⟩,
⟨67524,133503124797,16502852239,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 80441204, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5357528, 4964916, 2944211, 2395265]⟩,
⟨52162,96817835446,16816038240,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 80789110, 80789115, 133415305, 160934816],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3053291, 3053291, 4303575, 6463227, 6463227, 6463227, 4303575, 6463227, 6463227, 6463227, 4303575, 6918699, 8977057, 4944220, 4944220, 2919681, 2389470]⟩,
⟨53724,96824934454,16821886554,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 80795613, 80795617, 133692131, 160941318],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 3052192, 3052192, 4041219, 6461256, 6461256, 6461256, 4013377, 6461256, 6461256, 6461256, 4013377, 6916629, 8533499, 4943833, 4943833, 2913600, 2389361]⟩,
⟨51492,94960602249,17789134967,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 81000514, 81870297, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 6135913, 6135913, 6135913, 4371221, 6135913, 6135913, 6135913, 4371221, 6574493, 9076017, 4931644, 4879901, 2920951, 2383198]⟩,
⟨54930,96817835446,16816036776,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 80789110, 80789115, 133690931, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 4014551, 6463227, 6463227, 6463227, 4014551, 6918699, 8535383, 4944220, 4944220, 2913627, 2389470]⟩,
⟨51440,96167676796,17355222452,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 80250510, 81388195, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6281698, 6281698, 6281698, 4520144, 6281698, 6281698, 6281698, 4520144, 6727975, 9296809, 4977750, 4908581, 2923747, 2384648]⟩,
⟨59598,97201590519,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 83340265, 85472770, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2738100, 2738100, 3952204, 5256938, 5256938, 5256938, 3952204, 5256938, 5256938, 5256938, 3952204, 5632690, 8439182, 4792454, 4665593, 2912228, 2378672]⟩,
⟨49350,96817835446,16816050171,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 80789110, 80789115, 135186386, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 6733520, 4944220, 4944220, 2880779, 2389470]⟩,
⟨29424,127773251692,35568540575,0,0,0,0,[200823016, 200823016, 200823016, 200823016, 200823016, 200823016, 149767404, 149767404, 202924353, 202924353, 160981740, 123876216, 123876216, 123876216, 160981740, 123876216, 123876216, 123876216, 160981740, 115896457, 69859219, 98797171, 101624479, 136378108, 163377868],[1864014, 1864014, 1864014, 1864014, 1864014, 1864014, 2575485, 2575485, 1838628, 1838628, 2388688, 3160966, 3160966, 3160966, 2388688, 3160966, 3160966, 3160966, 2388688, 3384444, 5747876, 4012802, 3893255, 2854602, 2348776]⟩,
⟨50208,96817835446,16816042848,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 80789110, 80789115, 134351676, 160934816],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3841772, 3841772, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3443540, 6463227, 6463227, 6463227, 3443540, 6918699, 7634499, 4944220, 4944220, 2899113, 2389470]⟩,
⟨47855,97717944214,17439169974,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 81481442, 81481446, 134250655, 161627147],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3940683, 3940683, 2952902, 2952902, 3906688, 6253442, 6253442, 6253442, 3524897, 6253442, 6253442, 6253442, 3524897, 6698288, 7759752, 4903034, 4903033, 2901332, 2377937]⟩,
⟨54277,104836934225,17632726791,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 81696553, 81696557, 133626316, 161495273],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2924362, 2924362, 4077818, 6188261, 6188261, 6188261, 4077818, 6188261, 6188261, 6188261, 4077818, 6629805, 8636849, 4890237, 4890237, 2915046, 2380134]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 96109025984114122 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 96109025984114122 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 96109025984114122 ≤ 98434070428581167 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248347208646,32674921493,0,309360663],
![0,0,0,0],
![605808227429,81799717216,4943611342,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,908745765],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,258863319],
![0,0,0,0],
![204768357123,388485852159,59770307135,1965836664],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070101086472,68697381870,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![785985829032,92081926796,15661148036,603340067]
  | some i => match i.val with
    | 1 => ![448961411439,137261839484,15661148036,402054099]
    | 3 => ![414257554518,126790194064,18030624507,437450629]
    | 4 => ![414257554518,136957753486,15729955465,437450629]
    | 5 => ![763108730003,95772519446,15661148036,623942618]
    | 7 => ![831524549010,97692384946,16015716309,566937753]
    | 9 => ![749842123723,93674916607,15661148036,637391366]
    | 10 => ![822623187003,89989206430,17712152315,573931944]
    | 12 => ![725617605748,95109533961,16080428116,661948322]
    | 13 => ![850192953801,115416212348,17189656323,554621258]
    | 15 => ![1086092786942,89612809399,17164130115,507300935]
    | 16 => ![1458958739786,115232744950,27118875021,332400310]
    | 17 => ![880552935127,88210859438,16367570560,534998721]
    | 18 => ![860047254495,90283529930,16367570560,548252071]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137238890654,15657540192,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 138260331, 138260331, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 84937980, 89288382, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 7552461, 7552461, 2813259, 2813259, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4697407, 4459421, 2830838, 2311701]⟩,
⟨67524,126768936482,18026633975,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 154159801, 154159801, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 91920627, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2502321, 2502321, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4326441, 2833107, 2311701]⟩,
⟨67524,136934853768,15726336509,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 138722035, 138722035, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 89364820, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2803117, 2803117, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4455560, 2833107, 2311701]⟩,
⟨52162,95756271449,15657596659,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 111467888, 67543525, 67543525, 67543525, 111467888, 63192562, 44950949, 88365374, 89288382, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5761122, 5761122, 2813259, 2813259, 3717134, 5958117, 5958117, 5958117, 3533565, 5958117, 5958117, 5958117, 3533565, 6381308, 9049392, 4506052, 4459421, 2815589, 2311701]⟩,
⟨53724,97675826876,16012103488,0,0,0,0,[103713156, 103713156, 103713156, 103713156, 103713156, 103713156, 74428796, 74428796, 140639526, 140639526, 108016921, 68705820, 68705820, 68705820, 116183363, 68705820, 68705820, 68705820, 116183363, 64279985, 46638820, 89370704, 89682271, 138357888, 165997549],[3804939, 3804939, 3804939, 3804939, 3804939, 3804939, 5384029, 5384029, 2760999, 2760999, 3653583, 5852593, 5852593, 5852593, 3376409, 5852593, 5852593, 5852593, 3376409, 6269643, 8714803, 4455263, 4439522, 2811116, 2305140]⟩,
⟨51492,93659007387,15657599629,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 110553505, 67543525, 67543525, 67543525, 110553505, 63192562, 44623651, 88170429, 89288382, 138114767, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5844138, 5844138, 2813259, 2813259, 3717134, 5958117, 5958117, 5958117, 3565365, 5958117, 5958117, 5958117, 3565365, 6381308, 9116970, 4515900, 4459421, 2816456, 2311701]⟩,
⟨54930,89973892480,17708268222,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 152022814, 152022814, 115569839, 74266837, 74266837, 74266837, 115569839, 74266837, 74266837, 74266837, 115569839, 69482777, 46419213, 89239902, 91566837, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5432880, 5432880, 2537916, 2537916, 3393592, 5396925, 5396925, 5396925, 3393592, 5396925, 5396925, 5396925, 3393592, 5782053, 8756407, 4461871, 4344314, 2811698, 2300594]⟩,
⟨51440,95093393040,16076804644,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 141073751, 141073751, 108350425, 68917950, 68917950, 68917950, 108883860, 68917950, 68917950, 68917950, 108883860, 64478450, 44026014, 87814464, 89754159, 138042665, 166069437],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5995725, 5995725, 2751462, 2751462, 3641984, 5833333, 5833333, 5833333, 3623433, 5833333, 5833333, 5833333, 3623433, 6249264, 9240365, 4533884, 4435890, 2818040, 2303942]⟩,
⟨59598,115396791749,17185818046,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 148516802, 148516802, 114066995, 72554063, 72554063, 72554063, 117470044, 72554063, 72554063, 72554063, 117470044, 67880335, 47099379, 89645022, 90986398, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5291530, 5291530, 2596316, 2596316, 3443172, 5533302, 5533302, 5533302, 3340375, 5533302, 5533302, 5533302, 3340375, 5927538, 8627550, 4441404, 4373638, 2809896, 2299659]⟩,
⟨49350,89597556240,17160347926,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 91974580, 91974580, 148345519, 148345519, 113935442, 72470387, 72470387, 72470387, 133729147, 72470387, 72470387, 72470387, 133729147, 67802050, 52919211, 90958041, 90958041, 139115589, 166806957],[3404697, 3404697, 3404697, 3404697, 3404697, 3404697, 4323715, 4323715, 2599169, 2599169, 3447747, 5539965, 5539965, 5539965, 2912787, 5539965, 5539965, 5539965, 2912787, 5934645, 7654974, 4375070, 4375070, 2794473, 2291658]⟩,
⟨29424,115213353982,27113570864,0,0,0,0,[181970822, 181970822, 181970822, 170456466, 170456466, 181970822, 117673898, 117673898, 202924353, 202924353, 159428465, 105102620, 105102620, 105102620, 159428465, 105102620, 105102620, 105102620, 159428465, 98332206, 62118104, 98590479, 102016742, 140225393, 167566212],[2091765, 2091765, 2091765, 2230868, 2230868, 2091765, 3334666, 3334666, 1838628, 1838628, 2414561, 3754937, 3754937, 3754937, 2414561, 3754937, 3754937, 3754937, 2414561, 4032462, 6491641, 4021542, 3876669, 2770096, 2279011]⟩,
⟨50208,88195832704,16363909699,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 119562579, 69859219, 69859219, 69859219, 119562579, 65359085, 47848387, 90073145, 90073145, 138503817, 166388423],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5146747, 5146747, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3281772, 5747876, 5747876, 5747876, 3281772, 6158834, 8485651, 4419775, 4419775, 2807911, 2298629]⟩,
⟨47855,90268168444,16363919240,0,0,0,0,[107270669, 107270669, 107270669, 107270669, 107270669, 107270669, 76394674, 76394674, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 118149240, 69859219, 69859219, 69859219, 118149240, 65359085, 47342492, 89789826, 90073145, 138442783, 166346668],[3679536, 3679536, 3679536, 3679536, 3679536, 3679536, 5244536, 5244536, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3321354, 5747876, 5747876, 5747876, 3321354, 6158834, 8581492, 4434088, 4419775, 2809251, 2299325]⟩,
⟨47901,92066274856,15657595244,0,0,0,0,[98033267, 98033267, 98033267, 98033267, 98033267, 98033267, 71290095, 71290095, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 113044662, 67543525, 67543525, 67543525, 113044662, 63192562, 45515344, 88701539, 89288382, 138222346, 165603660],[4045102, 4045102, 4045102, 4045102, 4045102, 4045102, 5633944, 5633944, 2813259, 2813259, 3717134, 5958117, 5958117, 5958117, 3478727, 5958117, 5958117, 5958117, 3478727, 6381308, 8932859, 4489069, 4459421, 2814093, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 95367703397834765 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 95367703397834765 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 95367703397834765 ≤ 97646725104568523 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![162706431695,56678448083,2919494933,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1133673393],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573315,0,288631696],
![0,0,0,0],
![496008995722,411440454993,59251863197,1859089222],
![4026276983889,0,0,0],
![40661062072749,0,0,0],
![0,1069172329848,71258729539,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112357674,98550378795,15642360541,600131301]
  | some i => match i.val with
    | 1 => ![448961421808,137344868009,15642360500,402054099]
    | 3 => ![414257559585,126867055194,18013232717,437450760]
    | 4 => ![414257559585,137344868009,15642360500,437450760]
    | 5 => ![1065815782767,95962864741,16114600298,587776426]
    | 7 => ![1158822202278,96841355076,16825629819,519071218]
    | 9 => ![1046388546821,94977104764,17793027822,603061365]
    | 10 => ![1158419075559,96834123262,16819776894,519275055]
    | 12 => ![1003619624609,96183991249,17359052235,636708934]
    | 13 => ![1179812621996,115696569472,17130401750,508473790]
    | 15 => ![1379186266339,95962864741,16114600298,543795083]
    | 16 => ![1857589610031,119518185567,29526474220,313454745]
    | 17 => ![1128724207187,95962864741,16114600298,543795083]
    | 18 => ![1095620271640,95707059728,16607358716,564328717]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137321905769,15638755691,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 81142737, 86442987, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4923183, 4607876, 2830838, 2311701]⟩,
⟨67524,126845785199,18009244994,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80632784, 89076783, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4953520, 4470111, 2833107, 2311701]⟩,
⟨67524,137321905769,15638755691,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80632784, 86442987, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4953520, 4607876, 2833107, 2311701]⟩,
⟨52162,95946586001,16110975686,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 86146128, 86967597, 138473479, 166128270],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3053291, 3053291, 4303575, 6463227, 6463227, 6463227, 4303575, 6463227, 6463227, 6463227, 4303575, 6918699, 8977057, 4625536, 4576667, 2808577, 2302962]⟩,
⟨53724,96824934454,16821886192,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 132492066, 132492066, 98783586, 64725610, 64725610, 64725610, 98783586, 64725610, 64725610, 64725610, 98783586, 60556166, 47595822, 87512803, 87757478, 138750305, 166557054],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2939960, 2939960, 4013377, 6223883, 6223883, 6223883, 4013377, 6223883, 6223883, 6223883, 4013377, 6667232, 8533499, 4549124, 4536763, 2802497, 2295820]⟩,
⟨51492,94960985231,17789135101,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 67896796, 67896796, 67896796, 91034230, 67896796, 67896796, 67896796, 91034230, 63523074, 44821994, 85860655, 88832158, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 5926043, 5926043, 5926043, 4371221, 5926043, 5926043, 5926043, 4371221, 6347369, 9076017, 4642518, 4482470, 2809847, 2299634]⟩,
⟨54930,96817703807,16816036926,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 132452790, 132452790, 98755801, 64706423, 64706423, 64706423, 98755801, 64706423, 64706423, 64706423, 98755801, 60538215, 47585877, 87506879, 87750976, 138749105, 166556233],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2940823, 2940823, 4014551, 6225854, 6225854, 6225854, 4014551, 6225854, 6225854, 6225854, 4014551, 6669302, 8535383, 4549423, 4537091, 2802523, 2295834]⟩,
⟨51440,96167676796,17355222256,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 66474199, 66474199, 66474199, 88086434, 66474199, 66474199, 66474199, 88086434, 62192117, 43766851, 85232190, 88350055, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6055200, 6055200, 6055200, 4520144, 6055200, 6055200, 6055200, 4520144, 6484041, 9296809, 4679905, 4506826, 2812643, 2301084]⟩,
⟨59598,115677103592,17126573043,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 134537122, 134537122, 100230323, 65724670, 65724670, 65724670, 100230323, 65724670, 65724670, 65724670, 100230323, 61490870, 48113672, 87821245, 88096048, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2895040, 2895040, 3952204, 6123250, 6123250, 6123250, 3952204, 6123250, 6123250, 6123250, 3952204, 6559444, 8439182, 4533541, 4519658, 2801124, 2295108]⟩,
⟨49350,95946586001,16110987616,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 113971901, 62394813, 62394813, 62394813, 113971901, 58375513, 53032374, 86967597, 86967597, 139406200, 166128270],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3446479, 6463227, 6463227, 6463227, 3446479, 6918699, 7638818, 4576667, 4576667, 2788090, 2302962]⟩,
⟨29424,119498102468,29520781217,0,0,0,0,[180981510, 180981510, 180981510, 180981510, 180981510, 180981510, 135730900, 135730900, 202924353, 202924353, 146945235, 106359715, 106359715, 106359715, 146945235, 106359715, 106359715, 106359715, 146945235, 99508320, 64834950, 97780776, 101866814, 140830127, 167979932],[2103716, 2103716, 2103716, 2103716, 2103716, 2103716, 2868818, 2868818, 1838628, 1838628, 2622493, 3711218, 3711218, 3711218, 2622493, 3711218, 3711218, 3711218, 2622493, 3982733, 6212656, 4055778, 3883008, 2756813, 2272119]⟩,
⟨50208,95946586001,16110980294,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 127720972, 127720972, 96709117, 62394813, 62394813, 62394813, 96709117, 62394813, 62394813, 62394813, 96709117, 58375513, 46853281, 86967597, 86967597, 138660721, 166128270],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 3053291, 3053291, 4101091, 6463227, 6463227, 6463227, 4101091, 6463227, 6463227, 6463227, 4101091, 6918699, 8674173, 4576667, 4576667, 2804464, 2302962]⟩,
⟨47855,95690822302,16603668669,0,0,0,0,[106744247, 106744247, 106744247, 106744247, 106744247, 106744247, 83213128, 83213128, 131027441, 131027441, 94427463, 64010104, 64010104, 64010104, 94427463, 64010104, 64010104, 64010104, 94427463, 59886752, 46036578, 86584086, 87515001, 138562189, 166428358],[3697844, 3697844, 3697844, 3697844, 3697844, 3697844, 4800017, 4800017, 2972131, 2972131, 4199795, 6297357, 6297357, 6297357, 4199795, 6297357, 6297357, 6297357, 4199795, 6744427, 8828898, 4599482, 4549013, 2806629, 2297964]⟩,
⟨47901,98533682152,15638810784,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 124552189, 124552189, 91290897, 60846784, 60846784, 60723501, 91290897, 60846784, 60846784, 60846784, 91290897, 56927204, 44913866, 85915376, 86442987, 138426739, 165603660],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4989785, 4989785, 3142035, 3142035, 4358254, 6633718, 6633718, 6647935, 4358254, 6633718, 6633718, 6633718, 4358254, 7105066, 9057048, 4639263, 4607876, 2809604, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 96643431858929526 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 96643431858929526 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 96643431858929526 ≤ 98922453565663284 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10087869066,0,257100261],
![0,0,0,0],
![571905965303,99241598481,3317747362,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083265387],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224057,0,268639112],
![0,0,0,0],
![291562314172,384325548533,61980091190,1797190463],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070344060354,67643279430,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636631845,530235246]
  | some i => match i.val with
    | 1 => ![448961411439,135183919475,16131330634,402054099]
    | 3 => ![414257556758,124866622801,18465881800,437450702]
    | 4 => ![414257556758,135183919475,16131330634,437713178]
    | 5 => ![1065815776994,96996241066,16790270829,577601453]
    | 7 => ![1158822197734,96841355076,16825630079,519071218]
    | 9 => ![1046388546821,97033562572,17793027677,590581949]
    | 10 => ![1158419071356,96834488576,16819776702,519274830]
    | 12 => ![1003619624609,97477721186,17359052389,619156143]
    | 13 => ![1179812627805,97218071984,21035877240,508473790]
    | 15 => ![1660853924722,96834488576,16819776702,519274830]
    | 16 => ![2150481083545,128671203531,34445054836,273956488]
    | 17 => ![1380412521870,96834488576,16819776702,519274830]
    | 18 => ![1346472285136,97734509797,17442994706,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135161306244,16127646853,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100233638, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90459382, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 3090670, 3090670, 3952064, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4697407, 4400263, 2830838, 2311701]⟩,
⟨67524,124845675890,18461820971,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 93052829, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4269242, 2833107, 2311701]⟩,
⟨67524,135161306244,16127646853,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100233638, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 55281999, 104303329, 57407626, 38340451, 84428028, 90459382, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3952064, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7317630, 3782735, 7043246, 10642971, 4727744, 4400263, 2833107, 2311701]⟩,
⟨52162,96979795428,16786537090,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 134927122, 134927122, 103629584, 65915178, 65915178, 65915178, 124099626, 65915178, 65915178, 65915178, 124099626, 61669108, 47596927, 89941372, 91191397, 138473479, 166335675],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 2886473, 2886473, 3808473, 6105953, 6105953, 6105953, 3154710, 6105953, 6105953, 6105953, 3154710, 6538890, 8533290, 4426432, 4363281, 2808577, 2299508]⟩,
⟨53724,96824934454,16821886452,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94785847, 94785847, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 91230677, 91230677, 138750305, 166374956],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4182413, 4182413, 2881262, 2881262, 3800768, 6095430, 6095430, 6095430, 3148598, 6095430, 6095430, 6095430, 3148598, 6526611, 8131341, 4361297, 4361297, 2802497, 2298853]⟩,
⟨51492,97017110907,17789134956,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 89655899, 92305357, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 2738678, 2738678, 3626438, 5807520, 5807520, 5807520, 2988366, 5807520, 5807520, 5807520, 2988366, 6221948, 8624091, 4440854, 4307004, 2809847, 2299634]⟩,
⟨54930,96818069062,16816036734,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 91224175, 91224175, 138749105, 166368453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4186125, 4186125, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8133063, 4361625, 4361625, 2802523, 2298962]⟩,
⟨51440,97461197785,17355222410,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 89027434, 91823255, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 2802641, 2802641, 3704221, 5936677, 5936677, 5936677, 3056401, 5936677, 5936677, 5936677, 3056401, 6358620, 8823987, 4472604, 4331360, 2812643, 2301084]⟩,
⟨59598,97201590519,21031417769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 91616489, 95907830, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2348146, 2348146, 3115213, 5019181, 5019181, 5019181, 2671407, 5019181, 5019181, 5019181, 2671407, 5363236, 8045950, 4341806, 4134972, 2801124, 2295108]⟩,
⟨49350,96818069062,16816050129,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 62276978, 91224175, 91224175, 140244560, 166368453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4186125, 4186125, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 6475327, 4361625, 4361625, 2769675, 2298962]⟩,
⟨29424,128649642152,34438567446,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177662160, 177662160, 202924353, 170456466, 194616130, 123788587, 123788587, 123788587, 202924353, 123788587, 123788587, 123788587, 202924353, 115814476, 74356455, 105879888, 110804052, 141701894, 168576337],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2143817, 2143817, 1838628, 2230868, 1938998, 3163420, 3163420, 3163420, 1838628, 3163420, 3163420, 3163420, 1838628, 3386740, 5389789, 3727905, 3556652, 2737664, 2262185]⟩,
⟨50208,96818069062,16816042806,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55358268, 91224175, 91224175, 139409850, 166368453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4186125, 4186125, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 7306956, 4361625, 4361625, 2788009, 2298962]⟩,
⟨47855,97717944923,17439169697,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 104739666, 104739666, 139306979, 139306979, 106993495, 68054846, 68054846, 68054846, 128128013, 68054846, 68054846, 68054846, 128128013, 63670945, 54520937, 91916506, 91916506, 139308829, 166939160],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3767560, 3767560, 2790269, 2790269, 3689176, 5911694, 5911694, 5911694, 3041892, 5911694, 5911694, 5911694, 3041892, 6332184, 7426290, 4326649, 4326649, 2790228, 2289456]⟩,
⟨54277,104836934225,17632726523,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 93909383, 93909383, 140606307, 140606307, 107991432, 68689600, 68689600, 68689600, 129323073, 68689600, 68689600, 68689600, 129323073, 64264809, 49345941, 90983120, 92131617, 138684490, 166512028],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4225969, 4225969, 2761729, 2761729, 3654470, 5854065, 5854065, 5854065, 3009568, 5854065, 5854065, 5854065, 3009568, 6271202, 8225804, 4373803, 4315781, 2803942, 2296570]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 98624711862995548 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 98624711862995548 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 98624711862995548 ≤ 100949756307462593 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84382371878,19837518891,0,403872105],
![0,0,0,0],
![325881937026,70089749772,2472747508,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052311077],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11871385716,0,293218853],
![0,0,0,0],
![562932078667,408957503877,59445640378,1834607421],
![4073107059215,0,0,0],
![40614231997423,0,0,0],
![0,1069621486020,71506336932,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![759441935536,92155492817,15647723647,623639560]
  | some i => match i.val with
    | 1 => ![448961411439,137321167478,15647723647,402054099]
    | 3 => ![414257555260,126845115149,18018197211,437450751]
    | 4 => ![414257555260,137033760471,15712756650,437450751]
    | 5 => ![763108762300,95834787970,15647723647,623639365]
    | 7 => ![828555270106,97442240231,16070317099,569270707]
    | 9 => ![749842148127,93737221044,15647723647,632562499]
    | 10 => ![822623084690,89374769054,17850810332,573932003]
    | 12 => ![725617692875,94659682120,16174369531,655306358]
    | 13 => ![850192850270,115416212348,17189656215,554621258]
    | 15 => ![1086092632708,89612809399,17164130007,507300935]
    | 16 => ![1368408997560,110215256465,27768803951,332400310]
    | 17 => ![880552896737,88211036034,16367570452,534998655]
    | 18 => ![861413921773,88595284672,16332488907,547368778]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137298209066,15644117971,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 81830877, 86167921, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 8088244, 8088244, 3371870, 3371870, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 4882246, 4624239, 2830838, 2311701]⟩,
⟨67524,126823848697,18014208687,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81320924, 88801274, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4912583, 4484030, 2833107, 2311701]⟩,
⟨67524,137010848477,15709140472,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81320924, 86240166, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4912583, 4619942, 2833107, 2311701]⟩,
⟨52162,95818529915,15644174438,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121590461, 121590461, 93386467, 59239383, 59399900, 59399900, 96938308, 59399900, 59399900, 59399900, 96938308, 55573524, 42835987, 85365889, 86167921, 138176053, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5735429, 5735429, 3224980, 3224980, 4252386, 6819079, 6800569, 6800569, 4091400, 6800569, 6800569, 6800569, 4091400, 7279257, 9505535, 4671951, 4624239, 2815110, 2311701]⟩,
⟨53724,97425722561,16066695460,0,0,0,0,[103342793, 103342793, 103342793, 103342793, 103342793, 103342793, 75422407, 75422407, 124426113, 124426113, 95564364, 60785186, 60785186, 60785186, 102345170, 60785186, 60785186, 60785186, 102345170, 56869573, 44450601, 86327586, 86637379, 138370849, 166073118],[3820600, 3820600, 3820600, 3820600, 3820600, 3820600, 5311808, 5311808, 3145566, 3145566, 4149495, 6640822, 6640822, 6640822, 3862782, 6640822, 6640822, 6640822, 3862782, 7112482, 9152700, 4614741, 4596312, 2810831, 2303881]⟩,
⟨51492,93721301762,15644177408,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 95842287, 59399900, 59399900, 59399900, 95842287, 55573524, 42508690, 85170945, 86167921, 138136566, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5833190, 5833190, 3224980, 3224980, 4252386, 6800569, 6800569, 6800569, 4137743, 6800569, 6800569, 6800569, 4137743, 7279257, 9578924, 4683549, 4624239, 2815977, 2311701]⟩,
⟨54930,89359554341,17846903844,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 86240418, 88615324, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5345717, 5345717, 2854705, 2854705, 3883504, 6041804, 6041804, 6041804, 3883504, 6041804, 6041804, 6041804, 3883504, 6469866, 9182917, 4619927, 4493424, 2811219, 2300346]⟩,
⟨51440,94643613854,16170730887,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 84814980, 86752970, 138064464, 166087846],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6014888, 6014888, 3126012, 3126012, 4229425, 6601488, 6601488, 6601488, 4229425, 6601488, 6601488, 6601488, 4229425, 7071418, 9718129, 4704725, 4589435, 2817561, 2303636]⟩,
⟨59598,115396791749,17185817938,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 86645538, 87880850, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5188124, 5188124, 2952152, 2952152, 3905578, 6251729, 6251729, 6251729, 3788667, 6251729, 6251729, 6251729, 3788667, 6696487, 9042481, 4595826, 4530530, 2809417, 2299410]⟩,
⟨49350,89597556240,17160347818,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 96698888, 96698888, 131765728, 131765728, 101201492, 64370769, 64370769, 64370769, 121191910, 64370769, 64370769, 64370769, 121191910, 60224183, 50804250, 87852493, 87852493, 139137387, 166821870],[3404697, 3404697, 3404697, 3404697, 3404697, 3404697, 4101524, 4101524, 2955914, 2955914, 3911140, 6260321, 6260321, 6260321, 3236142, 6260321, 6260321, 6260321, 3236142, 6705515, 7983709, 4531962, 4531962, 2793994, 2291409]⟩,
⟨29424,110196675858,27763394826,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170456466, 170456466, 120022472, 120022472, 202924353, 202924353, 146945235, 99133507, 99133507, 99133507, 146945235, 99133507, 99133507, 99133507, 146945235, 92747603, 57769211, 94260419, 99633198, 139977678, 167396742],[2228205, 2228205, 2228205, 2228205, 2230868, 2230868, 3268893, 3268893, 1838628, 1838628, 2622493, 3998581, 3998581, 3998581, 2622493, 3998581, 3998581, 3998581, 2622493, 4284662, 6996717, 4208234, 3977452, 2775537, 2281834]⟩,
⟨50208,88196009271,16363909591,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 86967597, 86967597, 138525615, 166403336],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5014580, 5014580, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3701436, 6528455, 6528455, 6528455, 3701436, 6995172, 8887831, 4576667, 4576667, 2807432, 2298381]⟩,
⟨47855,88580195851,16328843253,0,0,0,0,[107441143, 107441143, 107441143, 107441143, 107441143, 107441143, 78137031, 78137031, 126185317, 126185317, 96915506, 61644600, 61644600, 61644600, 105059794, 61644600, 61644600, 61644600, 105059794, 57673627, 45261251, 86810425, 86928625, 138468650, 166364364],[3673608, 3673608, 3673608, 3673608, 3673608, 3673608, 5123982, 5123982, 3096298, 3096298, 4092365, 6541716, 6541716, 6541716, 3756427, 6541716, 6541716, 6541716, 3756427, 7009017, 8985323, 4586017, 4578986, 2808683, 2299030]⟩,
⟨47901,92139828996,15644173023,0,0,0,0,[94713082, 94713082, 94713082, 94713082, 94713082, 94722542, 69712613, 69712613, 121590461, 121590461, 93386467, 59239383, 59399900, 59399900, 96635376, 59399900, 59399900, 59399900, 96635376, 55573524, 42745525, 85312008, 86167921, 138165139, 165603660],[4185490, 4185490, 4185490, 4185490, 4185490, 4185090, 5761186, 5761186, 3224980, 3224980, 4252386, 6819079, 6800569, 6800569, 4104209, 6800569, 6800569, 6800569, 4104209, 7279257, 9525819, 4675157, 4624239, 2815350, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 93778376011944846 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 93778376011944846 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 93778376011944846 ≤ 96057397718678604 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6249518823,0,277268923],
![0,0,0,0],
![334851522675,85488849668,1832460103,8678263],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1278354687],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12296955802,0,307988293],
![0,0,0,0],
![638344864895,406629683022,60713498325,1680020524],
![4113398247610,0,0,0],
![40573940809028,0,0,0],
![0,1070103251824,70807486231,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![813746247287,91764877954,15719003529,580916518]
  | some i => match i.val with
    | 1 => ![448961411439,137006152535,15719003510,402054099]
    | 3 => ![414257570141,126553499642,18084182928,437450886]
    | 4 => ![414257570141,136630184777,15804076031,437450886]
    | 5 => ![763108762300,95504159641,15719003529,620754577]
    | 7 => ![841015950859,98398182301,15861656948,560552802]
    | 9 => ![749842133345,93406402027,15719003529,632562499]
    | 10 => ![822623065307,88402073561,18070333266,573932075]
    | 12 => ![725617692875,93947478222,16323097114,655306358]
    | 13 => ![850192850270,115416212348,17189655998,554621258]
    | 15 => ![1071493462357,90648459262,17651606948,493651549]
    | 16 => ![1366641987316,110117336043,28288011456,332400310]
    | 17 => ![880552896737,88211169975,16367570435,534998689]
    | 18 => ![849686056478,88846102647,16633513507,554948823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136983245000,15715386322,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 90454017, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 82422932, 86944272, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3691055, 3691055, 4400534, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4847025, 4578055, 2830838, 2311701]⟩,
⟨67524,126532280288,18080183747,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46319889, 36044806, 81912980, 89571744, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8775224, 11332644, 4877362, 4445106, 2833107, 2311701]⟩,
⟨67524,136607337964,15800445103,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81912980, 87038779, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4877362, 4573071, 2833107, 2311701]⟩,
⟨52162,95487954985,15715442808,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 42835987, 85957945, 86944272, 138176053, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3331909, 3331909, 4400534, 7026899, 7026899, 7026899, 3642991, 7026899, 7026899, 7026899, 3642991, 7525161, 9505535, 4636731, 4578055, 2815110, 2311701]⟩,
⟨53724,98381510239,15858069009,0,0,0,0,[104896984, 104896984, 104896984, 104896984, 104896984, 104896984, 89452577, 89452577, 118729576, 118729576, 91189203, 58002287, 58002287, 58002287, 109201885, 58002287, 58002287, 58002287, 109201885, 54265941, 44758019, 87102745, 87102745, 138407937, 165762133],[3762089, 3762089, 3762089, 3762089, 3762089, 3762089, 4451126, 4451126, 3305101, 3305101, 4363392, 6966725, 6966725, 6966725, 3612372, 6966725, 6966725, 6966725, 3612372, 7462697, 9089226, 4569840, 4569840, 2810017, 2309061]⟩,
⟨51492,93390536175,15715445778,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 42508690, 85763000, 86944272, 138136566, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3331909, 3331909, 4400534, 7026899, 7026899, 7026899, 3642991, 7026899, 7026899, 7026899, 3642991, 7525161, 9578924, 4648328, 4578055, 2815977, 2311701]⟩,
⟨54930,88387015944,18066391324,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 85882181, 85882181, 133550056, 133550056, 102571943, 65242457, 65242457, 65242457, 122833068, 65242457, 65242457, 65242457, 122833068, 61039719, 44304252, 86832473, 89556358, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4641238, 4641238, 2916721, 2916721, 3853193, 6170810, 6170810, 6170810, 3190180, 6170810, 6170810, 6170810, 3190180, 6611470, 9182917, 4584706, 4445883, 2811219, 2300346]⟩,
⟨51440,93931524981,16319434449,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121825893, 121825893, 93567303, 59514915, 59514915, 59514915, 112049733, 59514915, 59514915, 59514915, 112049733, 55681130, 41911053, 85407035, 87615358, 138064464, 166087846],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3218387, 3218387, 4243251, 6787306, 6787306, 6787306, 3513329, 6787306, 6787306, 6787306, 3513329, 7265410, 9718129, 4669504, 4543943, 2817561, 2303636]⟩,
⟨59598,115396791749,17185817721,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 127640607, 127640607, 98033242, 62355545, 62355545, 62355545, 117397833, 62355545, 62355545, 62355545, 117397833, 58338775, 44984417, 87237593, 88578016, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 3055542, 3055542, 4045103, 6467259, 6467259, 6467259, 3342397, 6467259, 6467259, 6467259, 3342397, 6923426, 9042481, 4563027, 4495309, 2809417, 2299410]⟩,
⟨49350,90633038838,17647746027,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 130740352, 130740352, 100413975, 63869847, 63869847, 63869847, 120248834, 63869847, 63869847, 63869847, 120248834, 59755530, 50444074, 89091196, 89091196, 139093934, 166792142],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 3909425, 3909425, 2978437, 2978437, 3944439, 6311759, 6311759, 6311759, 3262553, 6311759, 6311759, 6311759, 3262553, 6759559, 8040473, 4469383, 4469383, 2794949, 2291904]⟩,
⟨29424,110098771251,28282518474,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 202111893, 202111893, 155230261, 98736600, 98736600, 98736600, 170456466, 98736600, 98736600, 98736600, 180975124, 92376264, 57725615, 94826508, 100907151, 139972418, 167393144],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2657325, 2657325, 1848443, 1848443, 2484490, 4015363, 4015363, 4015363, 2230868, 4015363, 4015363, 4015363, 2103793, 4303422, 7002327, 4180694, 3923586, 2775653, 2281894]⟩,
⟨50208,88196143191,16363909574,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 122124315, 122124315, 93796502, 59660701, 59660701, 59660701, 112324207, 59660701, 59660701, 59660701, 112324207, 55817525, 45733426, 87664763, 87664763, 138525615, 166324151],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 4967129, 4967129, 3210029, 3210029, 4231671, 6770494, 6770494, 6770494, 3503783, 6770494, 6770494, 6770494, 3503783, 7247859, 8887831, 4541447, 4541447, 2807432, 2299700]⟩,
⟨47855,88830973317,16629819236,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 123908823, 123908823, 95167079, 60532477, 60532477, 60532477, 113965514, 60532477, 60532477, 60532477, 113965514, 56633143, 44971914, 87230146, 87960199, 138433743, 166340483],[3724481, 3724481, 3724481, 3724481, 3724481, 3724481, 4404539, 4404539, 3160053, 3160053, 4166293, 6669963, 6669963, 6669963, 3446702, 6669963, 6669963, 6669963, 3446702, 7142906, 9045063, 4563403, 4526521, 2809450, 2299428]⟩,
⟨47901,91749277220,15715441393,0,0,0,0,[101495731, 101495731, 101495731, 101495731, 101495731, 101495731, 86552104, 86552104, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 44085254, 86702033, 86944272, 138326771, 165603660],[3898699, 3898699, 3898699, 3898699, 3898699, 3898699, 4601385, 4601385, 3331909, 3331909, 4400534, 7026899, 7026899, 7026899, 3642991, 7026899, 7026899, 7026899, 3642991, 7525161, 9228134, 4592466, 4578055, 2811800, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 93343219767083697 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 93343219767083697 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 93343219767083697 ≤ 95622241473817455 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10399496829,0,257100261],
![0,0,0,0],
![571905965303,98929970718,3317747362,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083265387],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224057,0,268639112],
![0,0,0,0],
![291562314172,334557701287,58452557310,1975366644],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145170902689,66597999086,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636632160,530235103]
  | some i => match i.val with
    | 1 => ![448961411439,134932604401,16188196969,402054383]
    | 3 => ![414257556758,124633975513,18518523913,437450702]
    | 4 => ![414257556758,134932604401,16188196969,438359497]
    | 5 => ![1065815776994,96834548495,16819776961,566135063]
    | 7 => ![1158822203161,96841355076,16825630228,519071218]
    | 9 => ![1046388546821,96721553756,17793027677,578059888]
    | 10 => ![1158419071356,96834548495,16819776961,519275216]
    | 12 => ![1003619624609,97166093423,17359052168,604312031]
    | 13 => ![1179812604876,97218107827,21035877436,508473790]
    | 15 => ![1660853924722,96834548495,16819776961,519275216]
    | 16 => ![2150481083545,128671203531,34445054836,273956488]
    | 17 => ![1380412521870,96834548495,16819776961,519275216]
    | 18 => ![1346472285136,97734513353,17442995030,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134910031760,16184504003,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100526708, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86603843, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 3090670, 3090670, 3939672, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4933577, 4598307, 2941942, 2395265]⟩,
⟨67524,124613066177,18514454582,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 89192597, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4464260, 2944211, 2395265]⟩,
⟨67524,134910031760,16184504003,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100526708, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 52798021, 38340451, 80359434, 86603843, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3939672, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7672277, 10642971, 4970213, 4598307, 2944211, 2395265]⟩,
⟨52162,96818128971,16816038457,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86939010, 87305463, 133415305, 161288526],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8533290, 4578368, 4559598, 2919681, 2383578]⟩,
⟨53724,96824934454,16821886601,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94698049, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 87311961, 87311966, 133692131, 161295028],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4186125, 4142230, 2881262, 2881262, 3800768, 6095430, 6095430, 6095430, 3148598, 6095430, 6095430, 6095430, 3148598, 6526611, 8131341, 4559270, 4559270, 2913600, 2383470]⟩,
⟨51492,96705152482,17789134956,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 86598328, 88386645, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 2738678, 2738678, 3626438, 5807520, 5807520, 5807520, 2988366, 5807520, 5807520, 5807520, 2988366, 6221948, 8624091, 4598635, 4504977, 2920951, 2383198]⟩,
⟨54930,96818128971,16816036993,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 87305459, 87305463, 133690931, 161288526],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8133063, 4559599, 4559598, 2913627, 2383578]⟩,
⟨51440,97149620353,17355222189,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 85848324, 87904543, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 2802641, 2802641, 3704221, 5936677, 5936677, 5936677, 3056401, 5936677, 5936677, 5936677, 3056401, 6358620, 8823987, 4643252, 4529333, 2923747, 2384648]⟩,
⟨59598,97201626356,21031417965,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 88206148, 91989119, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2348146, 2348146, 3115213, 5019181, 5019181, 5019181, 2671407, 5019181, 5019181, 5019181, 2671407, 5363236, 8045950, 4514096, 4322980, 2912228, 2378672]⟩,
⟨49350,96818128971,16816050388,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 62276978, 87305459, 87305463, 135186386, 161288526],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4026225, 4026225, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 6475327, 4559599, 4559598, 2880779, 2383578]⟩,
⟨29424,128649642152,34438567446,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177662160, 177662160, 202924353, 202924353, 194616130, 123788587, 123788587, 123788587, 202924353, 123788587, 123788587, 123788587, 170456466, 115814476, 74356455, 105959893, 106885340, 136643720, 163559582],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2143817, 2143817, 1838628, 1838628, 1938998, 3163420, 3163420, 3163420, 1838628, 3163420, 3163420, 3163420, 2230868, 3386740, 5389789, 3725123, 3692938, 2848768, 2345749]⟩,
⟨50208,96818128971,16816043065,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55358268, 87305459, 87305463, 134351676, 161288526],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4026225, 4026225, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 7306956, 4559599, 4559598, 2899113, 2383578]⟩,
⟨47855,97717948479,17439170021,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 106538615, 106538615, 139306979, 139306979, 106993495, 68054846, 68054846, 68054846, 128128013, 68054846, 68054846, 68054846, 128128013, 63670945, 54520937, 87997790, 87997795, 134250655, 161922405],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3704996, 3704996, 2790269, 2790269, 3689176, 5911694, 5911694, 5911694, 3041892, 5911694, 5911694, 5911694, 3041892, 6332184, 7426290, 4524622, 4524622, 2901332, 2373019]⟩,
⟨54277,104836934225,17632726838,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 93909383, 93909383, 140606307, 140606307, 107991432, 68689600, 68689600, 68689600, 129323073, 68689600, 68689600, 68689600, 129323073, 64264809, 49345941, 88182223, 88212906, 133626316, 161495273],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4225969, 4225969, 2761729, 2761729, 3654470, 5854065, 5854065, 5854065, 3009568, 5854065, 5854065, 5854065, 3009568, 6271202, 8225804, 4515305, 4513754, 2915046, 2380134]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 96785024728458651 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 96785024728458651 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 96785024728458651 ≤ 99110069172925696 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11141668831,0,257100261],
![0,0,0,0],
![571905965303,99059444636,4022923829,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1058745291],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224057,0,278551959],
![0,0,0,0],
![291562314172,334428227369,57994446212,1989973892],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145170902689,67079736836,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112349213,99553125748,15459393687,609424329]
  | some i => match i.val with
    | 1 => ![448961411439,138153470805,15459393507,402054383]
    | 3 => ![414257556758,127615594645,17843856587,437450702]
    | 4 => ![414257556758,138153470805,15459393507,437450702]
    | 5 => ![1065815776994,95962952878,16114600352,566135063]
    | 7 => ![1158822203161,96841355076,16825629962,519071218]
    | 9 => ![1046388546821,95979381754,17793027965,578059888]
    | 10 => ![1158419071356,96834123262,16819776649,519274791]
    | 12 => ![1003619624609,96423921421,17359052128,604312031]
    | 13 => ![1179812604876,115696569472,17130402073,508473790]
    | 15 => ![1379186266339,95962952878,16114600352,543795030]
    | 16 => ![1851912272101,119287466413,29598371696,314450405]
    | 17 => ![1128724207187,95962952878,16114600352,543795030]
    | 18 => ![1093524771737,95947923524,16661146737,552037995]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138130377970,15455818249,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100404944, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86068681, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 3090670, 3090670, 3944821, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4933577, 4630143, 2941942, 2395265]⟩,
⟨67524,127594203755,17839896219,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 55906759, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 88717575, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3782735, 7043246, 7043246, 7236376, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4488259, 2944211, 2395265]⟩,
⟨67524,138130377970,15455818249,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100404944, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 86068681, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3944821, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4630143, 2944211, 2395265]⟩,
⟨52162,95946674124,16110975740,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86796544, 86796549, 133415305, 161314772],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8533290, 4586843, 4586843, 2919681, 2383141]⟩,
⟨53724,96824934454,16821886335,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 139896206, 139896206, 107446045, 68342698, 68342698, 68342698, 128669955, 68342698, 68342698, 68342698, 128669955, 63940254, 49891467, 87586425, 87586430, 133692131, 161540299],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 2777327, 2777327, 3673437, 5885560, 5885560, 5885560, 3026715, 5885560, 5885560, 5885560, 3026715, 6304529, 8131341, 4545404, 4545404, 2913600, 2379384]⟩,
⟨51492,95963100346,17789135244,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 146387560, 146387560, 112431673, 71513884, 71513884, 71513884, 133695523, 71513884, 71513884, 71513884, 133695523, 66907161, 47117639, 86598328, 88661110, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 2634743, 2634743, 3500046, 5616125, 5616125, 5616125, 2913526, 5616125, 5616125, 5616125, 2913526, 6015892, 8624091, 4598635, 4491111, 2920951, 2383198]⟩,
⟨54930,96817703807,16816036681,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 139856930, 139856930, 107415879, 68323510, 68323510, 68323510, 128633831, 68323510, 68323510, 68323510, 128633831, 63922302, 49881522, 87579923, 87579927, 133690931, 161539478],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 2778189, 2778189, 3674486, 5887302, 5887302, 5887302, 3027726, 5887302, 5887302, 5887302, 3027726, 6306373, 8133063, 4545733, 4545732, 2913627, 2379398]⟩,
⟨51440,96407568217,17355222149,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 143475533, 143475533, 110195116, 70091287, 70091287, 70091287, 130162162, 70091287, 70091287, 70091287, 130162162, 65576204, 46062496, 85848324, 88179007, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 2698706, 2698706, 3577829, 5729398, 5729398, 5729398, 2991137, 5729398, 5729398, 5729398, 2991137, 6136729, 8823987, 4643252, 4515467, 2923747, 2384648]⟩,
⟨59598,115677103592,17126573366,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 141941262, 141941262, 109016732, 69341758, 69341758, 69341758, 130550902, 69341758, 69341758, 69341758, 130550902, 64874957, 50409317, 87924996, 87925000, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2732407, 2732407, 3618811, 5794856, 5794856, 5794856, 2982598, 5794856, 5794856, 5794856, 2982598, 6208547, 8045950, 4528300, 4528299, 2912228, 2378672]⟩,
⟨49350,95946674124,16110987670,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 96908524, 96908524, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55328019, 86796544, 86796549, 134348026, 161314772],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4092660, 4092660, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 7311060, 4586843, 4586843, 2899193, 2383141]⟩,
⟨29424,119267420577,29592667081,0,0,0,0,[180428395, 180428395, 180428395, 180428395, 180428395, 180428395, 152995884, 152995884, 202924353, 202924353, 173272262, 110212488, 110212488, 110212488, 200243942, 110212488, 110212488, 110212488, 200243942, 103112910, 66990535, 100724139, 101775636, 135755055, 162951616],[2110398, 2110398, 2110398, 2110398, 2110398, 2110398, 2521708, 2521708, 1838628, 1838628, 2196851, 3577225, 3577225, 3577225, 1871010, 3577225, 3577225, 3577225, 1871010, 3830320, 6008322, 3931324, 3886864, 2868288, 2355876]⟩,
⟨50208,95946674124,16110980348,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 93249639, 93249639, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49148926, 86796544, 86796549, 133602547, 161314772],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4259299, 4259299, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8259919, 4586843, 4586843, 2915568, 2383141]⟩,
⟨47855,95931647197,16657448003,0,0,0,0,[106540079, 106540079, 106540079, 106540079, 106540079, 106540079, 90341620, 90341620, 138792503, 138792503, 106598356, 67803511, 67803511, 67803511, 127654821, 67803511, 67803511, 67803511, 127654821, 63435801, 48280524, 86967597, 87403706, 133497778, 161407336],[3704945, 3704945, 3704945, 3704945, 3704945, 3704945, 4406212, 4406212, 2801570, 2801570, 3702918, 5934513, 5934513, 5934513, 3055144, 5934513, 5934513, 5934513, 3055144, 6356330, 8410290, 4576667, 4554635, 2917869, 2381599]⟩,
⟨47901,99536267155,15455873480,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 86755117, 86755117, 130728598, 130728598, 100404944, 63864096, 63864096, 63864096, 120238020, 63864096, 63864096, 63864096, 120238020, 59750151, 47209511, 86068677, 86068681, 133368565, 160586905],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4589308, 4589308, 2978695, 2978695, 3944821, 6312350, 6312350, 6312350, 3262856, 6312350, 6312350, 6312350, 3262856, 6760179, 8606686, 4630143, 4630143, 2920708, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 95524639903321229 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 95524639903321229 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 95524639903321229 ≤ 97803661610054987 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6249518823,0,277268923],
![0,0,0,0],
![676880841485,116542017831,2472752543,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1203647420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7803889461,193776408,270237038],
![0,0,0,0],
![389366746376,329699218767,59242752287,1833397061],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145350393591,66904600281,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![811102397660,91635554857,15742618982,584749401]
  | some i => match i.val with
    | 1 => ![448961411439,136901787030,15742618944,402054099]
    | 3 => ![414257554518,126456886452,18106043905,437450729]
    | 4 => ![414257554518,136496478803,15834330250,437450729]
    | 5 => ![763108762300,95394621373,15742618982,629809364]
    | 7 => ![839776485708,98110447098,15924462841,561353902]
    | 9 => ![749842134886,93296800583,15742618982,642265959]
    | 10 => ![822623053001,88272750464,18099537039,573932021]
    | 12 => ![725617692875,93852731731,16342882965,665009732]
    | 13 => ![850192850270,115416212348,17189655981,554621258]
    | 15 => ![1071493462357,90648459262,17651606911,493651549]
    | 16 => ![1458958632191,115232744950,27118874909,311673852]
    | 17 => ![880552896737,88210818346,16367570724,534998655]
    | 18 => ![849686056478,88846102647,16633513311,554948823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136878896351,15738997942,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 122227255, 122227255, 93875565, 54538404, 54538404, 54538404, 112418886, 54538404, 54538404, 54538404, 113614807, 54538404, 39196622, 80968007, 86263240, 132401847, 160586905],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3207146, 3207146, 4227677, 7423796, 7423796, 7423796, 3500491, 7423796, 7423796, 7423796, 3458899, 7423796, 10403645, 4933577, 4618569, 2941942, 2395265]⟩,
⟨67524,126435682701,18102041192,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 138086118, 138086118, 106055825, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 88888763, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 2817086, 2817086, 3721787, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4970213, 4479610, 2944211, 2395265]⟩,
⟨67524,136473653585,15830694436,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 122842649, 122842649, 94348212, 52960399, 52960399, 52960399, 112984897, 52960399, 52960399, 52960399, 114180817, 52960399, 38340451, 80359434, 86365122, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3189912, 3189912, 4203799, 7649094, 7649094, 7649094, 3480806, 7649094, 7649094, 7649094, 3439214, 7649094, 10642971, 4970213, 4612508, 2944211, 2395265]⟩,
⟨52162,95378434408,15739054447,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 122227255, 122227255, 93875565, 59710973, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 45131632, 85186659, 86263240, 133117879, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3207146, 3207146, 4227677, 6764697, 6764697, 6764697, 3500491, 6764697, 6764697, 6764697, 3458899, 7165333, 9012085, 4682614, 4618569, 2926214, 2395265]⟩,
⟨53724,98093821507,15920864759,0,0,0,0,[104742375, 104742375, 104742375, 104742375, 104742375, 104742375, 89320731, 89320731, 123447449, 123447449, 94812724, 60307068, 60307068, 60307068, 113541164, 60307068, 60307068, 60307068, 114737084, 57016549, 47023082, 86465245, 86465250, 133346074, 160788915],[3767466, 3767466, 3767466, 3767466, 3767466, 3767466, 4457787, 4457787, 3172974, 3172974, 4181276, 6695957, 6695957, 6695957, 3461460, 6695957, 6695957, 6695957, 3419868, 7093569, 8642005, 4606552, 4606552, 2921202, 2391900]⟩,
⟨51492,93280952432,15739057417,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 122227255, 122227255, 93875565, 59710973, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 44804335, 84954014, 86263240, 133078392, 160586905],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3207146, 3207146, 4227677, 6764697, 6764697, 6764697, 3500491, 6764697, 6764697, 6764697, 3458899, 7165333, 9079663, 4696454, 4618569, 2927081, 2395265]⟩,
⟨54930,88257713734,18095590381,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 82175847, 80404006, 138042455, 138042455, 106022291, 67437088, 67437088, 67437088, 126964966, 67437088, 67437088, 67437088, 128160886, 63687272, 46599897, 86230313, 88881534, 133295018, 161268620],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4861724, 4967129, 2818045, 2818045, 3722953, 5967780, 5967780, 5967780, 3074464, 5967780, 5967780, 5967780, 3040971, 6330507, 8722177, 4620528, 4479975, 2922323, 2383909]⟩,
⟨51440,93836793793,16339217105,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126255096, 126255096, 96969113, 61678673, 61678673, 61678673, 116123506, 61678673, 61678673, 61678673, 117319426, 58299798, 44206698, 84529208, 86930072, 133006290, 161071091],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3094344, 3094344, 4090098, 6537787, 6537787, 6537787, 3378086, 6537787, 6537787, 6537787, 3344593, 6928442, 9203059, 4721725, 4578900, 2928665, 2387200]⟩,
⟨59598,115396791749,17185817704,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 86713780, 87870750, 133377077, 161324760],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 2952151, 2952151, 3905576, 6251729, 6251729, 6251729, 3231729, 6251729, 6251729, 6251729, 3198236, 6627955, 8593320, 4591767, 4531040, 2920521, 2382974]⟩,
⟨49350,90633038838,17647745990,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 88383925, 88383930, 134035760, 161775387],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 3909425, 3909425, 2884065, 2884065, 3804912, 6101090, 6101090, 6101090, 3151885, 6101090, 6101090, 6101090, 3118392, 6471575, 7680601, 4505115, 4505114, 2906052, 2375468]⟩,
⟨29424,115213353982,27113570752,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 155178522, 155178522, 198563286, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 97389208, 98901094, 135189017, 162564370],[2091765, 2091765, 2091765, 2091765, 2091765, 2091765, 2485352, 2485352, 1891313, 1891313, 2529888, 4088665, 4088665, 4088665, 2083811, 4088665, 4088665, 4088665, 2069363, 4355338, 6473087, 4072335, 4008408, 2880721, 2362326]⟩,
⟨50208,88195791619,16363909863,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 86957493, 86957497, 133467441, 161281162],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 4967129, 4967129, 3089705, 3089705, 4084718, 6528455, 6528455, 6528455, 3373819, 6528455, 6528455, 6528455, 3340326, 6918699, 8453832, 4577268, 4577268, 2918536, 2383700]⟩,
⟨47855,88830973317,16629819039,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 86704892, 87252932, 133375569, 161323728],[3724481, 3724481, 3724481, 3724481, 3724481, 3724481, 4404539, 4404539, 3039729, 3039729, 4026766, 6438934, 6438934, 6438934, 3327853, 6438934, 6438934, 6438934, 3294360, 6824644, 8595688, 4592295, 4562252, 2920554, 2382991]⟩,
⟨47901,91619975010,15739053032,0,0,0,0,[101165955, 101165955, 101165955, 101165955, 101165955, 101165955, 86270883, 86270883, 122227255, 122227255, 93875565, 59641902, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 46315670, 86028282, 86263240, 133260728, 160586905],[3912643, 3912643, 3912643, 3912643, 3912643, 3912643, 4618114, 4618114, 3207146, 3207146, 4227677, 6772662, 6764697, 6764697, 3500491, 6764697, 6764697, 6764697, 3458899, 7165333, 8776024, 4632546, 4618569, 2923076, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 92572896549719238 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 92572896549719238 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 92572896549719238 ≤ 94851918256452996 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84382371878,19837518891,0,403872105],
![0,0,0,0],
![325881937026,70089749772,2472747508,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052311077],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11871385716,0,298864531],
![0,0,0,0],
![562932078667,359053543240,53537261149,2180377822],
![2753562988734,0,0,0],
![40234358091251,0,0,0],
![0,1144272813983,72898768377,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![782273761298,92155581727,15647723430,617993687]
  | some i => match i.val with
    | 1 => ![448961411439,137321167478,15647723430,402054099]
    | 3 => ![414257555260,126845115149,18018197211,437450751]
    | 4 => ![414257555260,137033760471,15712756510,437450751]
    | 5 => ![763108762300,95834787970,15647723430,638922486]
    | 7 => ![828555270106,97442240231,16070316882,569270707]
    | 9 => ![749842136899,93737221044,15647723430,653408986]
    | 10 => ![822623053001,89374769054,17850810619,573932690]
    | 12 => ![725617692875,94659682120,16174369688,679862357]
    | 13 => ![850192850270,115416212348,17189655998,554621258]
    | 15 => ![1071493462357,90648457788,17651606911,493651549]
    | 16 => ![1368408997560,110215256465,28265632184,332003596]
    | 17 => ![880552896737,88211124944,16367570747,534999304]
    | 18 => ![852497556397,88774457588,16561347793,553131568]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137298209066,15644117754,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 74516479, 79604334, 132401847, 160586905],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 8088244, 8088244, 3371870, 3371870, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 5377047, 5022459, 2941942, 2395265]⟩,
⟨67524,126823848697,18014208687,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 73907906, 82237687, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 5425504, 4858045, 2944211, 2395265]⟩,
⟨67524,137010848477,15709140332,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 73907906, 79676579, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 5425504, 5017460, 2944211, 2395265]⟩,
⟨52162,95818529915,15644174221,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 96938308, 59399900, 59399900, 59399900, 96938308, 55573524, 42835987, 78735131, 79604334, 133117879, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5735429, 5735429, 3224980, 3224980, 4252386, 6800569, 6800569, 6800569, 4091400, 6800569, 6800569, 6800569, 4091400, 7279257, 9505535, 5082599, 5022459, 2926214, 2395265]⟩,
⟨53724,97425722561,16066695243,0,0,0,0,[103342793, 103342793, 103342793, 103342793, 103342793, 103342793, 75422407, 75422407, 124426113, 124426113, 95564364, 60785186, 60785186, 60785186, 102345170, 60785186, 60785186, 60785186, 102345170, 56869573, 44450601, 79882811, 80073792, 133312675, 161056363],[3820600, 3820600, 3820600, 3820600, 3820600, 3820600, 5311808, 5311808, 3145566, 3145566, 4149495, 6640822, 6640822, 6640822, 3862782, 6640822, 6640822, 6640822, 3862782, 7112482, 9152700, 5003191, 4989977, 2921935, 2387445]⟩,
⟨51492,93721301762,15644177191,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 95842287, 59399900, 59399900, 59399900, 95842287, 54789873, 42508690, 78502486, 79604334, 133078392, 160586905],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5833190, 5833190, 3224980, 3224980, 4252386, 6800569, 6800569, 6800569, 4137743, 6800569, 6800569, 6800569, 4137743, 7387893, 9578924, 5098696, 5022459, 2927081, 2395265]⟩,
⟨54930,89359554341,17846904131,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 79778785, 82051738, 133295018, 161268620],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5345717, 5345717, 2854705, 2854705, 3883504, 6041804, 6041804, 6041804, 3883504, 6041804, 6041804, 6041804, 3883504, 6469866, 9182917, 5010389, 4869107, 2922323, 2383909]⟩,
⟨51440,94643613854,16170731044,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 78077680, 80189384, 133006290, 161071091],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6014888, 6014888, 3126012, 3126012, 4229425, 6601488, 6601488, 6601488, 4229425, 6601488, 6601488, 6601488, 4229425, 7071418, 9718129, 5128089, 4981979, 2928665, 2387200]⟩,
⟨59598,115396791749,17185817721,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 80262252, 81317263, 133377077, 161324760],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5188124, 5188124, 2952152, 2952152, 3905578, 6251729, 6251729, 6251729, 3788667, 6251729, 6251729, 6251729, 3788667, 6696487, 9042481, 4976937, 4912800, 2920521, 2382974]⟩,
⟨49350,90633037365,17647745990,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 95492765, 95492765, 135036757, 135036757, 103713777, 65968747, 65968747, 65968747, 122415528, 65968747, 65968747, 65968747, 122415528, 61719224, 50444074, 81830438, 81830443, 134035760, 161775387],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4152522, 4152522, 2884065, 2884065, 3804913, 6101090, 6101090, 6101090, 3201874, 6101090, 6101090, 6101090, 3201874, 6533111, 8040473, 4882272, 4882272, 2906052, 2375468]⟩,
⟨29424,110196675858,28260142817,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170676873, 170676873, 120022472, 120022472, 206258129, 202924353, 146945235, 100762138, 100762138, 100762138, 146945235, 100762138, 100762138, 100762138, 146945235, 94271323, 57769211, 89349784, 93621537, 134919504, 162379987],[2228205, 2228205, 2228205, 2228205, 2228205, 2228205, 3268893, 3268893, 1811168, 1838628, 2622493, 3929717, 3929717, 3929717, 2622493, 3929717, 3929717, 3929717, 2622493, 4207683, 6996717, 4456319, 4240511, 2886641, 2365397]⟩,
⟨50208,88196098167,16363909886,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 80404006, 80404010, 133467441, 161386581],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5014580, 5014580, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3701436, 6528455, 6528455, 6528455, 3701436, 6995172, 8887831, 4967129, 4967129, 2918536, 2381945]⟩,
⟨47855,88759339829,16557665176,0,0,0,0,[106329039, 106329039, 106329039, 106329039, 106329039, 106329039, 77400406, 77400406, 127720987, 127720987, 98094964, 62394813, 62394813, 62394813, 104323169, 62394813, 62394813, 62394813, 104323169, 58375513, 45041278, 80302669, 80619277, 133383937, 161329453],[3712285, 3712285, 3712285, 3712285, 3712285, 3712285, 5174949, 5174949, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3782045, 6463227, 6463227, 6463227, 3782045, 6918699, 9030741, 4974141, 4954323, 2920370, 2382896]⟩,
⟨47901,92139917892,15644172806,0,0,0,0,[95609197, 97570272, 97570272, 97570272, 97570272, 97570272, 71598863, 71598863, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 98521626, 59399900, 59399900, 59399900, 98521626, 55573524, 43308803, 79071212, 79604334, 133174922, 160586905],[4147599, 4064679, 4064679, 4064679, 4064679, 4064679, 5609359, 5609359, 3224980, 3224980, 4252386, 6800569, 6800569, 6800569, 4024453, 6800569, 6800569, 6800569, 4024453, 7279257, 9399517, 5059346, 5022459, 2924961, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 91982289803611686 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 91982289803611686 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 91982289803611686 ≤ 94261311510345444 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277268923],
![0,0,0,0],
![334851522675,87222444410,1611844583,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1287032949],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13189444005,0,304941279],
![0,0,0,0],
![638344864895,354190790381,54745314578,2028818924],
![2789216154913,0,0,0],
![40198704925072,0,0,0],
![0,1144854707277,72958587032,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817496274676,94688814557,19629743798,577960941]
  | some i => match i.val with
    | 1 => ![448961411439,139119723573,15240754624,402054099]
    | 3 => ![414257557146,128510073762,17641457887,437450886]
    | 4 => ![414257557146,139119723573,15240754624,437450886]
    | 5 => ![763108762300,97543917887,15291735026,680160995]
    | 7 => ![824681482991,97667169661,16021219994,572315056]
    | 9 => ![749842133345,96170782628,15542341877,651839046]
    | 10 => ![822623080704,94460402862,16703201010,573931944]
    | 12 => ![725617692875,98382901423,15396859939,678292432]
    | 13 => ![850192850270,94460224694,21618756327,554621258]
    | 15 => ![1508499653771,94460228668,16021219994,572315056]
    | 16 => ![1704321527123,127440127165,35072600007,332400310]
    | 17 => ![1247689292776,94460228668,16021219994,572315056]
    | 18 => ![1124809943275,94767925253,18897654639,458761855]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139096474680,15237214677,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 86852314, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 79537882, 132401847, 160586905],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3691055, 3691055, 4583525, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 5331230, 5027057, 2941942, 2395265]⟩,
⟨67524,128488538406,17637530209,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46369225, 36044806, 74533126, 82204817, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8765878, 11332644, 5375722, 4860001, 2944211, 2395265]⟩,
⟨67524,139096474680,15237214677,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 86852314, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 79537882, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4583525, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5375722, 5027057, 2944211, 2395265]⟩,
⟨52162,97527383795,15288243313,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 113424973, 113424973, 87115049, 55410859, 55410859, 55410859, 104322960, 55410859, 55410859, 55410859, 104322960, 51841445, 42835987, 79360351, 79594516, 133117879, 160643539],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3465501, 3465501, 4569218, 7300189, 7300189, 7300189, 3782053, 7300189, 7300189, 7300189, 3782053, 7820247, 9505535, 5039340, 5023138, 2926214, 2394321]⟩,
⟨53724,97650615663,16017606285,0,0,0,0,[102859637, 102859637, 102859637, 102859637, 102859637, 102859637, 87715197, 87715197, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 44355033, 80404894, 80404899, 133301145, 161272812],[3841029, 3841029, 3841029, 3841029, 3841029, 3841029, 4538899, 4538899, 3316574, 3316574, 4379288, 6992478, 6992478, 6992478, 3625476, 6992478, 6992478, 6992478, 3625476, 7489430, 9172432, 4967076, 4967076, 2922188, 2383840]⟩,
⟨51492,96154470308,15538812658,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 115106577, 115106577, 88406590, 56232363, 56232363, 56232363, 105869620, 56232363, 56232363, 56232363, 105869620, 52610031, 42508690, 79127706, 79872914, 133078392, 160921938],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3407017, 3407017, 4503969, 7194478, 7194478, 7194478, 3728262, 7194478, 7194478, 7194478, 3728262, 7699117, 9578924, 5055437, 5003876, 2927081, 2389684]⟩,
⟨54930,94444366781,16699479870,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 122896079, 122896079, 94389249, 60037727, 60037727, 60037727, 113034040, 60037727, 60037727, 60037727, 113034040, 56170264, 44304252, 80404006, 81162510, 133295018, 161268620],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 3188416, 3188416, 4201726, 6727017, 6727017, 6727017, 3479097, 6727017, 6727017, 6727017, 3479097, 7202469, 9182917, 4967129, 4922007, 2922323, 2383909]⟩,
⟨51440,98366231829,15393346868,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114130375, 114130375, 87656827, 55755465, 55755465, 55755465, 104971756, 55755465, 55755465, 55755465, 104971756, 52163853, 41911053, 78702900, 79711299, 133006290, 160760322],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3440968, 3440968, 4541847, 7255845, 7255845, 7255845, 3759489, 7255845, 7255845, 7255845, 3759489, 7769435, 9718129, 5084829, 5015058, 2928665, 2392376]⟩,
⟨59598,94444188641,21614202717,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 119722292, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 80887472, 86623188, 133377077, 161324760],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4967129, 4967129, 2608148, 2608148, 3277300, 5745889, 5745889, 5745889, 3100248, 5745889, 5745889, 5745889, 3100248, 6022620, 9042481, 4938368, 4597156, 2920521, 2382974]⟩,
⟨49350,94444192615,16017622393,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 61225357, 80404894, 80404899, 135336472, 161453922],[3671413, 3671413, 3671413, 3671413, 3671413, 3671413, 4967129, 4967129, 3316574, 3316574, 4379288, 6992478, 6992478, 6992478, 3625476, 6992478, 6992478, 6992478, 3625476, 7489430, 6590062, 4967076, 4967076, 2877482, 2380823]⟩,
⟨29424,127418764614,35066011264,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 181275939, 181275939, 202924353, 202924353, 189058666, 120253684, 120253684, 120253684, 202924353, 120253684, 120253684, 120253684, 170456466, 112507279, 66056434, 95865628, 101569029, 135919319, 163063995],[2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 2100159, 2100159, 1838628, 1838628, 2006137, 3262418, 3262418, 3262418, 1838628, 3262418, 3262418, 3262418, 2230868, 3497416, 6093129, 4136757, 3895600, 2864680, 2354004]⟩,
⟨50208,94444192615,16017615071,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 54790963, 80404894, 80404899, 134560192, 161453922],[3671413, 3671413, 3671413, 3671413, 3671413, 3671413, 4967129, 4967129, 3316574, 3316574, 4379288, 6992478, 6992478, 6992478, 3625476, 6992478, 6992478, 6992478, 3625476, 7489430, 7387737, 4967076, 4967076, 2894533, 2380823]⟩,
⟨47855,94751839505,18893594692,0,0,0,0,[126805456, 126805456, 126805456, 126805456, 126805456, 126805456, 87626273, 87626273, 137621125, 137621125, 105698692, 67231274, 67231274, 67231274, 126577446, 67231274, 67231274, 67231274, 126577446, 62900422, 51759435, 83600318, 83600323, 134194452, 161883954],[3078931, 3078931, 3078931, 3078931, 3078931, 3078931, 4543391, 4543391, 2827299, 2827299, 3734207, 5986466, 5986466, 5986466, 3085317, 5986466, 5986466, 5986466, 3085317, 6411307, 7833171, 4776984, 4776983, 2902567, 2373660]⟩,
⟨54277,94672741585,19625516574,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 86950954, 86950954, 142533530, 142533530, 109471621, 67956004, 67956004, 67956004, 122566607, 67956004, 67956004, 67956004, 122566607, 64989062, 44177767, 80314099, 84413599, 133279758, 161258181],[3878923, 3878923, 3878923, 3878923, 3878923, 3878923, 4577657, 4577657, 2719397, 2719397, 3602991, 5920668, 5920668, 5920668, 3197643, 5920668, 5920668, 5920668, 3197643, 6196830, 9209033, 4973350, 4728602, 2922658, 2384083]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 92862672108071696 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 92862672108071696 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 92862672108071696 ≤ 95187716552538741 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5098588823,0,277268923],
![0,0,0,0],
![334851522675,85979990828,1902295448,8982780],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1278050170],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12426859909,0,312077950],
![0,0,0,0],
![638344864895,356147414197,54863434537,2020112379],
![2789216154913,0,0,0],
![40198704925072,0,0,0],
![0,1144854707277,72289167681,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![800683153425,92773032296,15501602910,597890745]
  | some i => match i.val with
    | 1 => ![448961411439,137966931774,15501602910,402054099]
    | 3 => ![414257557146,127442911809,17882930669,437450886]
    | 4 => ![414257557146,137861069708,15525556708,437450886]
    | 5 => ![763108762300,96512558892,15501602910,638922435]
    | 7 => ![833318381983,98895287247,15753150875,565527835]
    | 9 => ![749842133345,94415382867,15501602910,653408920]
    | 10 => ![822623080704,89410227902,17842848186,573932639]
    | 12 => ![725617692875,94685513775,16168975183,679862306]
    | 13 => ![850192850270,117527148064,16743504653,554621258]
    | 15 => ![1056953424273,90512481687,17342333570,502311306]
    | 16 => ![1366641987316,110117336043,27609766155,332400310]
    | 17 => ![867454482448,89362035311,16124099598,543464526]
    | 18 => ![835712603366,89819831799,16420327956,563980108]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137943869067,15498020834,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 89693517, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 80281538, 132401847, 160586905],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3691055, 3691055, 4438954, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 5331230, 4975603, 2941942, 2395265]⟩,
⟨67524,127421548808,17878963992,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 82926949, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5375722, 4817042, 2944211, 2395265]⟩,
⟨67524,137838024098,15521970764,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 80308148, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5375722, 4973762, 2944211, 2395265]⟩,
⟨52162,96496191373,15498077301,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 42835987, 79360351, 80281538, 133117879, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3359639, 3359639, 4438954, 7089145, 7089145, 7089145, 3674665, 7089145, 7089145, 7089145, 3674665, 7589775, 9505535, 5039340, 4975603, 2926214, 2395265]⟩,
⟨53724,98878534899,15749580461,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 118470088, 118470088, 90989906, 57875521, 57875521, 57875521, 108963221, 57875521, 57875521, 57875521, 108963221, 54071183, 44568111, 80560977, 80560982, 133326852, 160866349],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 4492489, 4492489, 3312368, 3312368, 4373460, 6983037, 6983037, 6983037, 3620672, 6983037, 6983037, 6983037, 3620672, 7490503, 9128437, 4957791, 4957791, 2921624, 2390610]⟩,
⟨51492,94399354057,15498080271,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 42508690, 79127706, 80281538, 133078392, 160586905],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3359639, 3359639, 4438954, 7089145, 7089145, 7089145, 3674665, 7089145, 7089145, 7089145, 3674665, 7589775, 9578924, 5055437, 4975603, 2927081, 2395265]⟩,
⟨54930,89395007461,17838942984,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 81790569, 81790569, 132492208, 132492208, 101759472, 64725672, 64725672, 64725672, 121860109, 64725672, 64725672, 64725672, 121860109, 60556224, 44304252, 80404006, 82882421, 133295018, 161268620],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4884644, 4884644, 2939957, 2939957, 3887547, 6223877, 6223877, 6223877, 3217429, 6223877, 6223877, 6223877, 3217429, 6667225, 9182917, 4967129, 4819691, 2922323, 2383909]⟩,
⟨51440,94669441337,16165337410,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121260320, 121260320, 93132919, 59238619, 59238619, 59238619, 111529545, 59238619, 59238619, 59238619, 111529545, 55422631, 41911053, 78702900, 81022920, 133006290, 161071091],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3234226, 3234226, 4265196, 6819168, 6819168, 6819168, 3531420, 6819168, 6819168, 6819168, 3531420, 7298674, 9718129, 5084829, 4930311, 2928665, 2387200]⟩,
⟨59598,117507386532,16739738433,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 125115482, 125115482, 96093842, 61121960, 61121960, 61121960, 115075342, 61121960, 61121960, 61121960, 115075342, 57184653, 44984417, 80887472, 81661163, 133377077, 161324760],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 3126260, 3126260, 4127107, 6601986, 6601986, 6601986, 3408104, 6601986, 6601986, 6601986, 3408104, 7071938, 9042481, 4938368, 4892342, 2920521, 2382974]⟩,
⟨49350,90497083224,17338522600,0,0,0,0,[116369066, 116369066, 116369066, 116369066, 116369066, 116369066, 94698049, 94698049, 129133695, 129133695, 99179996, 63084956, 63084956, 63084956, 118771106, 63084956, 63084956, 63084956, 118771106, 59021198, 50085360, 82326396, 82326401, 133992482, 161745780],[3371209, 3371209, 3371209, 3371209, 3371209, 3371209, 4186125, 4186125, 3013727, 3013727, 3996615, 6392358, 6392358, 6392358, 3303938, 6392358, 6392358, 6392358, 3303938, 6844240, 8097767, 4852768, 4852768, 2907003, 2375961]⟩,
⟨29424,110098771251,27604382715,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 198029387, 198029387, 152094728, 96742196, 96742196, 96742196, 170456466, 96742196, 96742196, 96742196, 180975124, 90510334, 57725615, 89944016, 93732466, 134914244, 162376389],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2657325, 2657325, 1897763, 1897763, 2536718, 4099693, 4099693, 4099693, 2230868, 4099693, 4099693, 4099693, 2103793, 4397688, 7002327, 4426299, 4234906, 2886756, 2365457]⟩,
⟨50208,89346822654,16120478059,0,0,0,0,[108194570, 108194570, 108194570, 108194570, 108194570, 108194570, 80404006, 80404006, 120959199, 120959199, 92901645, 59091513, 59091513, 59091513, 111252588, 59091513, 59091513, 59091513, 111252588, 55285002, 45410278, 80973063, 80973068, 133428455, 161278435],[3647405, 3647405, 3647405, 3647405, 3647405, 3647405, 4967129, 4967129, 3242659, 3242659, 4276880, 6836131, 6836131, 6836131, 3541052, 6836131, 6836131, 6836131, 3541052, 7317201, 8954553, 4933277, 4933276, 2919392, 2383746]⟩,
⟨47855,89804545204,16416668115,0,0,0,0,[104235518, 104235518, 104235518, 104235518, 104235518, 104235518, 88888501, 88888501, 122946928, 122946928, 94428303, 60062568, 60062568, 60062568, 113080808, 60062568, 60062568, 60062568, 113080808, 56193504, 44627181, 80633546, 81302147, 133333978, 161295274],[3785094, 3785094, 3785094, 3785094, 3785094, 3785094, 4479623, 4479623, 3186992, 3186992, 4199753, 6724152, 6724152, 6724152, 3477470, 6724152, 6724152, 6724152, 3477470, 7199478, 9116241, 4953474, 4913700, 2921467, 2383465]⟩,
⟨47901,92757268737,15498075886,0,0,0,0,[99866403, 99866403, 99866403, 99866403, 99866403, 99866403, 85162668, 85162668, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 43762975, 80019262, 80281538, 133229716, 160586905],[3967592, 3967592, 3967592, 3967592, 3967592, 3967592, 4684041, 4684041, 3359639, 3359639, 4438954, 7089145, 7089145, 7089145, 3674665, 7089145, 7089145, 7089145, 3674665, 7589775, 9297679, 4993750, 4975603, 2923757, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 91546765994010711 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 91546765994010711 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 91546765994010711 ≤ 93825787700744469 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6249518823,0,277268923],
![0,0,0,0],
![676880841485,116542017831,2472752543,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1211232961],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7803889461,193776408,270981889],
![0,0,0,0],
![389366746376,379740717019,62143646028,1678460694],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070514542180,68528228390,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![818055137681,91682451779,15734044858,577521504]
  | some i => match i.val with
    | 1 => ![448961411439,136939679186,15734044858,402054099]
    | 3 => ![414257554518,126491963962,18098106705,437450729]
    | 4 => ![414257554518,136545023653,15823345724,437450729]
    | 5 => ![763108762300,95434391613,15734044858,620698400]
    | 7 => ![841567053341,98365875147,15868708950,560196489]
    | 9 => ![749842133345,93336593760,15734044858,632562499]
    | 10 => ![822623053001,88319647385,18088933856,573931944]
    | 12 => ![725617692875,93887131497,16335699088,655306358]
    | 13 => ![850192850270,115416212348,17189656229,554621258]
    | 15 => ![1071493462357,90648459262,17651607049,493651549]
    | 16 => ![1458958655908,115232744950,27118874927,332400310]
    | 17 => ![880552896737,88211036918,16367570466,534998821]
    | 18 => ![849686056478,88846102647,16633513311,554948823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136916782387,15730425241,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 122169722, 122169722, 93831377, 54538404, 54538404, 54538404, 112365970, 54538404, 54538404, 54538404, 113561891, 54538404, 39196622, 84937980, 89476294, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3208758, 3208758, 4229910, 7423796, 7423796, 7423796, 3502331, 7423796, 7423796, 7423796, 3460739, 7423796, 10403645, 4697407, 4449928, 2830838, 2311701]⟩,
⟨67524,126470754547,18094105275,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 138032858, 138032858, 106014920, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92102524, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 2818255, 2818255, 3723209, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4727744, 4317251, 2833107, 2311701]⟩,
⟨67524,136522190594,15819711684,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 122768941, 122768941, 94291602, 52960399, 52960399, 52960399, 112917104, 52960399, 52960399, 52960399, 114113025, 52960399, 38340451, 84428028, 89575498, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3191976, 3191976, 4206659, 7649094, 7649094, 7649094, 3483163, 7649094, 7649094, 7649094, 3441571, 7649094, 10642971, 4727744, 4444916, 2833107, 2311701]⟩,
⟨52162,95418198226,15730481707,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 122169722, 122169722, 93831377, 59682867, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 55403301, 45131632, 88472993, 89476294, 138176053, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3208758, 3208758, 4229910, 6767938, 6767938, 6767938, 3502331, 6767938, 6767938, 6767938, 3460739, 7301161, 9012085, 4500615, 4449928, 2815110, 2311701]⟩,
⟨53724,98349208303,15865119872,0,0,0,0,[104965722, 104965722, 104965722, 104965722, 104965722, 104965722, 89511194, 89511194, 123073333, 123073333, 94525388, 60124303, 60124303, 60124303, 113197069, 60124303, 60124303, 60124303, 114392990, 56845557, 47067260, 89625892, 89625892, 138409577, 165753258],[3759698, 3759698, 3759698, 3759698, 3759698, 3759698, 4448165, 4448165, 3183452, 3183452, 4194848, 6717033, 6717033, 6717033, 3473427, 6717033, 6717033, 6717033, 3431835, 7115572, 8633635, 4442370, 4442370, 2809981, 2309209]⟩,
⟨51492,93320739183,15730484678,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 122169722, 122169722, 93831377, 59682867, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 56432557, 44804335, 88278048, 89476294, 138136566, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3208758, 3208758, 4229910, 6767938, 6767938, 6767938, 3502331, 6767938, 6767938, 6767938, 3460739, 7168717, 9079663, 4510463, 4449928, 2815977, 2311701]⟩,
⟨54930,88304603082,18084988910,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 83521512, 83521512, 137971307, 137971307, 105967646, 67402330, 67402330, 67402330, 126899527, 67402330, 67402330, 67402330, 128095448, 63654754, 46599897, 89347521, 92092334, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4781672, 4781672, 2819607, 2819607, 3724853, 5970936, 5970936, 5970936, 3076297, 5970936, 5970936, 5970936, 3042804, 6333847, 8722177, 4456434, 4317766, 2811219, 2300346]⟩,
⟨51440,93871188003,16332034388,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126206893, 126206893, 96932091, 61655124, 61655124, 61655124, 116079171, 61655124, 61655124, 61655124, 117275092, 58277767, 44206698, 87922083, 90144670, 138064464, 166087846],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3095694, 3095694, 4091663, 6540503, 6540503, 6540503, 3379327, 6540503, 6540503, 6540503, 3345835, 6931276, 9203059, 4528447, 4416162, 2817561, 2303636]⟩,
⟨59598,115396791749,17185817952,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 89752641, 91093329, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 2952151, 2952151, 3905576, 6251729, 6251729, 6251729, 3231729, 6251729, 6251729, 6251729, 3198236, 6627955, 8593320, 4435967, 4368236, 2809417, 2299410]⟩,
⟨49350,90633038838,17647746128,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 91606509, 91606509, 139093934, 166792142],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 3909425, 3909425, 2884065, 2884065, 3804912, 6101090, 6101090, 6101090, 3151885, 6101090, 6101090, 6101090, 3118392, 6471575, 7680601, 4342310, 4342310, 2794949, 2291904]⟩,
⟨29424,115213353982,27113570770,0,0,0,0,[181970822, 181970822, 170456466, 181970822, 181970822, 181970822, 155178522, 155178522, 170456466, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 98698098, 102123673, 140247191, 167581125],[2091765, 2091765, 2230868, 2091765, 2091765, 2091765, 2485352, 2485352, 2230868, 1891313, 2529888, 4088665, 4088665, 4088665, 2083811, 4088665, 4088665, 4088665, 2069363, 4355338, 6473087, 4016991, 3872148, 2769617, 2278762]⟩,
⟨50208,88196010155,16363909605,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 90180076, 90180076, 138525615, 166307442],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 4967129, 4967129, 3089705, 3089705, 4084718, 6528455, 6528455, 6528455, 3373819, 6528455, 6528455, 6528455, 3340326, 6918699, 8453832, 4414373, 4414373, 2807432, 2299978]⟩,
⟨47855,88830973317,16629819039,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 89745194, 90475511, 138433743, 166340483],[3724481, 3724481, 3724481, 3724481, 3724481, 3724481, 4404539, 4404539, 3039729, 3039729, 4026766, 6438934, 6438934, 6438934, 3327853, 6438934, 6438934, 6438934, 3294360, 6824644, 8595688, 4436343, 4399448, 2809450, 2299428]⟩,
⟨47901,91666864358,15730480292,0,0,0,0,[102033162, 102033162, 102033162, 102033162, 102033162, 102033162, 87010407, 87010407, 122169722, 122169722, 93831377, 59631716, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 56432557, 46487203, 89280398, 89476294, 138339596, 165603660],[3875975, 3875975, 3875975, 3875975, 3875975, 3875975, 4574505, 4574505, 3208758, 3208758, 4229910, 6773837, 6767938, 6767938, 3502331, 6767938, 6767938, 6767938, 3460739, 7168717, 8743527, 4459825, 4449928, 2811518, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 94416621494726785 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 94416621494726785 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 94416621494726785 ≤ 96695643201460543 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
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
![0,422837942718,68423443504,1641867528],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,994679913458,62011904648,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636631793,530235103]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279478,402054099]
    | 3 => ![414257560091,122948097441,18899996798,437450760]
    | 4 => ![414257560091,133111450256,16600279478,437450760]
    | 5 => ![1065815813027,96834485791,16819776781,566135063]
    | 7 => ![1158822202698,96841355076,16825629924,519071969]
    | 9 => ![1046388546821,94976839069,17793027709,578059888]
    | 10 => ![1158419075559,96834485791,16819776781,519275408]
    | 12 => ![1003619624609,96183991249,17359052468,604312031]
    | 13 => ![1179812605040,97218071984,21035877305,509264583]
    | 15 => ![1660853908730,96834485791,16819776781,519275408]
    | 16 => ![2302918943821,128671203531,32514522247,273956488]
    | 17 => ![1380412521870,96834485791,16819776781,519275408]
    | 18 => ![1346472183515,97734509088,17442994781,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596519958,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 151373602, 151373602, 116261147, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101072092, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2548730, 2548730, 3374231, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 3916612, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 166804981, 166804981, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 103626842, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2291691, 2291691, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3808589, 2736602, 2239129]⟩,
⟨67524,133089171744,16596519958,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 151373602, 151373602, 116261147, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101072092, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2548730, 2548730, 3374231, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3916612, 2736602, 2239129]⟩,
⟨52162,96818066277,16816038277,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 101315931, 142866985, 170204344],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 3954359, 3906301, 2712073, 2235068]⟩,
⟨53724,96824934454,16821886297,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 152885732, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69877170, 54354662, 101321279, 101322433, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2523543, 2523543, 3341706, 5363359, 5363359, 5363359, 2761492, 5363359, 5363359, 5363359, 2761492, 5746447, 7450030, 3906075, 3906026, 2705992, 2234959]⟩,
⟨51492,94960719580,17789134988,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 99940837, 102397113, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2415417, 2415417, 3202080, 5143180, 5143180, 5143180, 2684913, 5143180, 5143180, 5143180, 2684913, 5510210, 7861319, 3964444, 3860586, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036813,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 101315931, 101315931, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7451450, 3906301, 3906301, 2706019, 2235068]⟩,
⟨51440,96167676796,17355222489,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 99415727, 101915011, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2463922, 2463922, 3264717, 5241610, 5241610, 5241610, 2749662, 5241610, 5241610, 5241610, 2749662, 5616186, 8027610, 3986648, 3880970, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417834,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 181136993, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 101578995, 105999586, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2101838, 2101838, 2794362, 4765000, 4765000, 4765000, 2516650, 4765000, 4765000, 4765000, 2516650, 4825215, 7376094, 3895178, 3723742, 2704620, 2224825]⟩,
⟨49350,96818066277,16816050208,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66740172, 101315931, 101315931, 144638066, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6031053, 3906301, 3906301, 2673171, 2235068]⟩,
⟨29424,128649642152,32508346653,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166424662, 166424662, 202924353, 202924353, 198277555, 126117487, 126117487, 126117487, 202924353, 126117487, 126117487, 126117487, 202924353, 117993354, 82580408, 115368295, 118751184, 146549118, 173243587],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2298025, 2298025, 1838628, 1838628, 1894765, 3098198, 3098198, 3098198, 1838628, 3098198, 3098198, 3098198, 1838628, 3325720, 4837657, 3399236, 3304496, 2631194, 2197197]⟩,
⟨50208,96818066277,16816042885,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59821462, 101315931, 101315931, 143803356, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3841772, 3841772, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6751956, 3906301, 3906301, 2691505, 2235068]⟩,
⟨47855,97717944214,17439169772,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 157028323, 157028323, 120604206, 76712143, 76712143, 76712143, 144427259, 76712143, 76712143, 76712143, 144427259, 71770564, 58984132, 102008262, 102008262, 143702335, 170896675],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3940683, 3940683, 2454540, 2454540, 3252601, 5222571, 5222571, 5222571, 2677801, 5222571, 5222571, 5222571, 2677801, 5595687, 6848514, 3877028, 3877028, 2693724, 2225550]⟩,
⟨54277,104836934225,17632726471,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158327651, 158327651, 121602143, 77346897, 77346897, 77346897, 145622320, 77346897, 77346897, 77346897, 145622320, 72364428, 53809135, 101049788, 102223373, 143077996, 170868873],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2432897, 2432897, 3224653, 5178652, 5178652, 5178652, 2651551, 5178652, 5178652, 5178652, 2651551, 5548402, 7527917, 3917555, 3867932, 2707438, 2225886]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 101817478568253646 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 101817478568253646 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 101817478568253646 ≤ 104142523012720691 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,24712895372,0,293818893],
![0,0,0,0],
![932676829249,103241833862,6663911881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798679542],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,242501256],
![0,0,0,0],
![0,421594240109,67843428207,1661403671],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,994679913458,62818873219,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112378389,98409467211,15668149464,579336387]
  | some i => match i.val with
    | 1 => ![448961423511,137230896624,15668149464,402054099]
    | 3 => ![414257560091,126761549653,18037106035,437450760]
    | 4 => ![414257560091,137230896624,15668149464,437450760]
    | 5 => ![1065815813027,95962730220,16114600170,566135063]
    | 7 => ![1158822202698,96841355076,16825629931,519071969]
    | 9 => ![1046388546821,95348895758,17793027670,578059888]
    | 10 => ![1158419075559,96834123262,16819776627,519274791]
    | 12 => ![1003619624609,96556047938,17359052263,604312031]
    | 13 => ![1179812605040,115696569472,17130402000,509264583]
    | 15 => ![1379186278609,95962730220,16114600170,543795222]
    | 16 => ![1974968313278,122508905080,28039941997,332400310]
    | 17 => ![1128724207187,95962730220,16114600170,543795222]
    | 18 => ![1091108827161,95626092035,16723152524,553257646]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137207952792,15664540490,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149850719, 149850719, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 100175632, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2574097, 2574097, 3407541, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 3954517, 2734334, 2239129]⟩,
⟨67524,126740296697,18033114456,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165746699, 165746699, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102807300, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2309318, 2309318, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3843242, 2736602, 2239129]⟩,
⟨67524,137207952792,15664540490,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149850719, 149850719, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 100175632, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2574097, 2574097, 3407541, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3954517, 2736602, 2239129]⟩,
⟨52162,95946451502,16110975558,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 100671593, 142866985, 170456466],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 3954359, 3933546, 2712073, 2230868]⟩,
⟨53724,96824934454,16821886304,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 101321279, 101461474, 143143811, 170913899],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2444725, 2444725, 3239927, 5202654, 5202654, 5202654, 2665897, 5202654, 5202654, 5202654, 2665897, 5574244, 7450030, 3906075, 3900147, 2705992, 2225342]⟩,
⟨51492,95332716179,17789134949,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 99940837, 102536154, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2336599, 2336599, 3100301, 5079863, 5079863, 5079863, 2684913, 5079863, 5079863, 5079863, 2684913, 5340565, 7861319, 3964444, 3854707, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036659,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 101316329, 101454972, 143142611, 170913078],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2445379, 2445379, 3240772, 5203982, 5203982, 5203982, 2666691, 5203982, 5203982, 5203982, 2666691, 5575673, 7451450, 3906285, 3900422, 2706019, 2225352]⟩,
⟨51440,96539673395,17355222284,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 99415727, 102054052, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2385104, 2385104, 3162938, 5191358, 5191358, 5191358, 2749662, 5191358, 5191358, 5191358, 2749662, 5443983, 8027610, 3986648, 3875091, 2716139, 2229160]⟩,
⟨59598,115677103592,17126573293,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 101578995, 101800045, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2410661, 2410661, 3195939, 5133529, 5133529, 5133529, 2624582, 5133529, 5133529, 5133529, 2624582, 5499819, 7376094, 3895178, 3885832, 2704620, 2224825]⟩,
⟨49350,95946451502,16110987488,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 100671593, 100671593, 143799706, 170456466],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6755444, 3933546, 3933546, 2691585, 2230868]⟩,
⟨29424,122488338958,28034489081,0,0,0,0,[188151277, 170456466, 188151277, 188151277, 188151277, 188151277, 143821088, 143821088, 202924353, 232866919, 178851374, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 111341777, 113919425, 145573001, 172575791],[2017099, 2230868, 2017099, 2017099, 2017099, 2017099, 2691116, 2691116, 1838628, 1591992, 2129450, 3453809, 3453809, 3453809, 1838628, 3453809, 3453809, 3453809, 1838628, 3708669, 5379186, 3537951, 3448304, 2652635, 2205265]⟩,
⟨50208,95946451502,16110980166,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 100671593, 100671593, 143054227, 170456466],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7556045, 3933546, 3933546, 2707960, 2230868]⟩,
⟨47855,95609867686,16719443775,0,0,0,0,[106304716, 106304716, 106304716, 106304716, 106304716, 106304716, 82902190, 82902190, 156929915, 156929915, 120528624, 76664068, 76664068, 76664068, 144336747, 76664068, 76664068, 76664068, 144336747, 71725585, 52684120, 100489906, 101347632, 142942268, 170776016],[3713131, 3713131, 3713131, 3713131, 3713131, 3713131, 4818515, 4818515, 2456179, 2456179, 3254718, 5225897, 5225897, 5225897, 2679789, 5225897, 5225897, 5225897, 2679789, 5599269, 7688539, 3941228, 3904961, 2710419, 2227008]⟩,
⟨47901,98392793327,15664595541,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 149850719, 149850719, 115091509, 73205707, 73205707, 73205707, 137825635, 73205707, 73205707, 73205707, 137825635, 68490002, 51672706, 99986559, 100175632, 142820245, 169960505],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4989785, 4989785, 2574097, 2574097, 3407541, 5481416, 5481416, 5481416, 2822807, 5481416, 5481416, 5481416, 2822807, 5872187, 7846840, 3962511, 3954517, 2713099, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 100562720296835158 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 100562720296835158 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 100562720296835158 ≤ 102841742003568916 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248347208646,32674921493,0,309360663],
![0,0,0,0],
![991486786094,103031580780,6410941638,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,791934024],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129891,0,241260177],
![0,0,0,0],
![0,420930840883,67512985951,1676614168],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,995017799513,63258402951,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![812759048094,90983207341,15812032342,581683273]
  | some i => match i.val with
    | 1 => ![448961423511,136595022326,15812032342,402054099]
    | 3 => ![414257560091,126172908355,18170301268,437450629]
    | 4 => ![414257560091,136103472758,15923257902,437450629]
    | 5 => ![763108717453,95072652200,15812032342,623942618]
    | 7 => ![839256617404,97616441747,16032292992,561689729]
    | 9 => ![749842123237,92974655128,15812032342,637391366]
    | 10 => ![822623187003,89989206430,17712152376,573931944]
    | 12 => ![725617626526,95109533961,16080428121,661948322]
    | 13 => ![850192953801,115416212348,17189656319,554621258]
    | 15 => ![1071493360389,90648457788,17651607139,493651549]
    | 16 => ![1562871716226,111309682671,25802878994,327569248]
    | 17 => ![880552935127,88210829064,16367570556,534999338]
    | 18 => ![851099050037,89042137861,16597243415,554035426]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136572181192,15808400130,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 149118744, 149118744, 114529311, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 99687360, 141853527, 169960505],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 7552461, 7552461, 2586289, 2586289, 3427094, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 3975162, 2734334, 2239129]⟩,
⟨67524,126151750469,18166288178,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 164943009, 164943009, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102307155, 141750234, 169960505],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2322705, 2322705, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3864389, 2736602, 2239129]⟩,
⟨67524,136080711012,15919607726,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 149865081, 149865081, 115102529, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 99810920, 141750234, 169960505],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2573858, 2573858, 3407158, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3969938, 2736602, 2239129]⟩,
⟨52162,95056517235,15808456597,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 149118744, 149118744, 114529311, 72848112, 72848112, 72848112, 137152385, 72848112, 72848112, 72848112, 137152385, 68155442, 49414143, 98862547, 99687360, 142547760, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5761122, 5761122, 2586289, 2586289, 3427094, 5509889, 5509889, 5509889, 2837595, 5509889, 5509889, 5509889, 2837595, 5902561, 8213994, 4010038, 3975162, 2719085, 2239129]⟩,
⟨53724,97599895942,16028677494,0,0,0,0,[104677539, 104677539, 104677539, 104677539, 104677539, 104677539, 74961713, 74961713, 150596718, 150596718, 115664456, 73570138, 73570138, 73570138, 138511756, 73570138, 73570138, 73570138, 138511756, 68830958, 51292768, 99797476, 99932047, 142774408, 170205192],[3769721, 3769721, 3769721, 3769721, 3769721, 3769721, 5343684, 5343684, 2561671, 2561671, 3390942, 5452398, 5452398, 5452398, 2807736, 5452398, 5452398, 5452398, 2807736, 5841231, 7906718, 3970506, 3964816, 2714106, 2235053]⟩,
⟨51492,92958859006,15808459567,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 149118744, 149118744, 114529311, 72848112, 72848112, 72848112, 137135912, 72848112, 72848112, 72848112, 137135912, 68155442, 49086846, 98699662, 99687360, 142508273, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5844138, 5844138, 2586289, 2586289, 3427094, 5509889, 5509889, 5509889, 2837957, 5509889, 5509889, 5509889, 2837957, 5902561, 8270669, 4016925, 3975162, 2719952, 2239129]⟩,
⟨54930,89973892480,17708268283,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 161868775, 161868775, 124321861, 77708037, 77708037, 77708037, 142152246, 77708037, 77708037, 77708037, 142152246, 73982911, 50882408, 99593254, 101798198, 142724900, 170627307],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5432880, 5432880, 2373913, 2373913, 3148486, 5153664, 5153664, 5153664, 2727772, 5153664, 5153664, 5153664, 2727772, 5419532, 7971391, 3979141, 3885910, 2715194, 2228804]⟩,
⟨51440,95093393040,16076804649,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 150919712, 150919712, 115912529, 73727929, 73727929, 73727929, 135466268, 73727929, 73727929, 73727929, 135466268, 68978584, 48489208, 98402238, 99985520, 142436171, 170258665],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5995725, 5995725, 2556291, 2556291, 3383994, 5439835, 5439835, 5439835, 2874631, 5439835, 5439835, 5439835, 2874631, 5827828, 8374155, 4029501, 3962555, 2721536, 2234163]⟩,
⟨59598,115396791749,17185818042,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 158362763, 158362763, 121629099, 77364043, 77364043, 77364043, 144052452, 77364043, 77364043, 77364043, 144052452, 72380469, 51562573, 99931749, 101217759, 142806958, 170683447],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5291530, 5291530, 2432312, 2432312, 3223898, 5177465, 5177465, 5177465, 2686034, 5177465, 5177465, 5177465, 2686034, 5547124, 7864197, 3964829, 3910452, 2713391, 2228126]⟩,
⟨49350,90633037365,17647746218,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 90968341, 90968341, 161462508, 161462508, 124009831, 78878344, 78878344, 78878344, 148505600, 78878344, 78878344, 78878344, 148505600, 73797224, 57022230, 101730939, 101730939, 143465641, 171134074],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4374550, 4374550, 2380680, 2380680, 3157224, 5072690, 5072690, 5072690, 2596502, 5072690, 5072690, 5072690, 2596502, 5434317, 7092838, 3888754, 3888754, 2698923, 2222682]⟩,
⟨29424,111290925306,25797787379,0,0,0,0,[173140333, 173140333, 173140333, 173140333, 173140333, 173140333, 124835975, 124835975, 202924353, 202924353, 166018619, 105598688, 105598688, 105598688, 193172949, 105598688, 105598688, 105598688, 193172949, 98796319, 69144914, 108681896, 110786166, 144928187, 172134652],[2198445, 2198445, 2198445, 2198445, 2198445, 2198445, 3134088, 3134088, 1838628, 1838628, 2304789, 3737685, 3737685, 3737685, 1956433, 3737685, 3737685, 3737685, 1956433, 4012838, 5812727, 3630456, 3557274, 2666798, 2210594]⟩,
⟨50208,88195802335,16363909695,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52311581, 100304506, 100304506, 142897323, 170577651],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5146747, 5146747, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7746153, 3949067, 3949067, 2711406, 2229404]⟩,
⟨47855,89026976870,16593555002,0,0,0,0,[106154610, 106154610, 106154610, 106154610, 106154610, 106154610, 75777941, 75777941, 154387602, 154387602, 118576011, 75422079, 75422079, 75422079, 141998433, 75422079, 75422079, 75422079, 141998433, 70563601, 51584931, 99942876, 100559649, 142809656, 170685292],[3718351, 3718351, 3718351, 3718351, 3718351, 3718351, 5287208, 5287208, 2498526, 2498526, 3309402, 5311831, 5311831, 5311831, 2731151, 5311831, 5311831, 5311831, 2731151, 5691790, 7860673, 3964358, 3938279, 2713332, 2228104]⟩,
⟨47901,90967732853,15808455182,0,0,0,0,[101372596, 101372596, 101372596, 101372596, 101372596, 101372596, 73135405, 73135405, 149118744, 149118744, 114529311, 72746862, 72848112, 72848112, 137152385, 72848112, 72848112, 72848112, 137152385, 68155442, 50639054, 99472145, 99687360, 142695540, 169960505],[3903905, 3903905, 3903905, 3903905, 3903905, 3903905, 5487014, 5487014, 2586289, 2586289, 3427094, 5517951, 5509889, 5509889, 2837595, 5509889, 5509889, 5509889, 2837595, 5902561, 8009744, 3984262, 3975162, 2715839, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 98095224594029396 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 98095224594029396 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 98095224594029396 ≤ 100374246300763154 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11194512879,0,228564036],
![0,0,0,0],
![445757230131,85768370797,3079500808,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047131615],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677825],
![0,0,0,0],
![204768357123,443653601716,65833329630,1679423365],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,994865912349,66296302092,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617312293,106597373121,21596955195,458746803]
  | some i => match i.val with
    | 1 => ![448961423511,127874687573,17785230207,402054099]
    | 3 => ![414257558138,119736616369,19626677050,437450870]
    | 4 => ![414257558138,127874687573,17785230207,437450639]
    | 5 => ![1379896544291,105939786090,18192048139,537933946]
    | 7 => ![1510636588171,105741497675,18246188722,477003111]
    | 9 => ![1353830289897,105983409545,20651633259,550113288]
    | 10 => ![1509435478983,105722712213,18231680947,477409909]
    | 12 => ![1289366741649,106600132115,20342252586,584616922]
    | 13 => ![1519722013252,105885553567,19203984787,473930438]
    | 15 => ![2544210117420,105722712213,18231680947,477409909]
    | 16 => ![3201432448713,134912337353,47511425770,273956488]
    | 17 => ![2176295169754,105722712213,18231680947,477409909]
    | 18 => ![2116867809042,108253108441,19907170080,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127853254838,17781279309,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 96312565, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 3509078, 3509078, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4433788, 4117859, 2734334, 2239129]⟩,
⟨67524,119716497992,19622428744,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 58775380, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 98358224, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6872587, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4031362, 2736602, 2239129]⟩,
⟨67524,127853254838,17781279309,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 96312565, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4117859, 2736602, 2239129]⟩,
⟨52162,105921896003,18188088003,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 142734540, 142734540, 109626001, 69729300, 69729300, 69729300, 125830878, 69729300, 69729300, 69729300, 125830878, 65237536, 50092081, 95218072, 96764498, 143168014, 170412438],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2714982, 2714982, 3597622, 5759671, 5759671, 5759671, 3106225, 5759671, 5759671, 5759671, 3106225, 6171315, 8096603, 4164137, 4098750, 2705461, 2231601]⟩,
⟨53724,105723639613,18242215664,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 96823273, 96824643, 143557151, 170472582],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2707002, 2707002, 3587918, 5744089, 5744089, 5744089, 2959232, 5744089, 5744089, 5744089, 2959232, 6154265, 7598104, 4096264, 4096206, 2696913, 2230673]⟩,
⟨51492,105965512412,20647278852,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 94898035, 99496845, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2646486, 2646486, 3205058, 5147858, 5147858, 5147858, 3156539, 5147858, 5147858, 5147858, 3156539, 5515247, 8207957, 4177669, 3983218, 2707165, 2225783]⟩,
⟨54930,105704857186,18227712946,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 96808526, 96808526, 143553576, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 7602335, 4096888, 4096888, 2696992, 2230868]⟩,
⟨51440,106582135378,20337940798,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 94106563, 99153155, 142898560, 170278626],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2761247, 2761247, 3280970, 5218028, 5218028, 5218028, 3280970, 5218028, 5218028, 5218028, 3280970, 5590797, 8483708, 4216007, 3997750, 2711379, 2233830]⟩,
⟨59598,105867672239,19199821181,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 149524756, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 96934824, 97888656, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2579526, 2579526, 3416248, 5494093, 5494093, 5494093, 2874589, 5494093, 5494093, 5494093, 2874589, 5885711, 7566102, 4091548, 4051217, 2696319, 2221702]⟩,
⟨49350,105704857186,18227726340,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 78816597, 96808526, 96808526, 146633495, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3753059, 3753059, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 5076963, 4096888, 4096888, 2629341, 2230868]⟩,
⟨29424,134889767985,47502828065,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 200239588, 250671240, 202924353, 250671240, 165839924, 165839924, 165839924, 170456466, 165839924, 165839924, 165839924, 170456466, 155156984, 95030776, 117582566, 129335321, 148589662, 174639593],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1871062, 1445339, 1838628, 1445339, 2307765, 2307765, 2307765, 2230868, 2307765, 2307765, 2307765, 2230868, 2485711, 4172057, 3337224, 3009299, 2595102, 2180332]⟩,
⟨50208,105704857186,18227719018,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 69739851, 96808526, 96808526, 145538427, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3753059, 3753059, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 5758713, 4096888, 4096888, 2653394, 2230868]⟩,
⟨47855,108234844736,19902947089,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 154243210, 154243210, 118465135, 75351569, 75351569, 75351569, 141865655, 75351569, 75351569, 75351569, 141865655, 70497633, 68273732, 98669823, 98669823, 145361547, 172317762],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2500931, 2500931, 3312507, 5316709, 5316709, 5316709, 2734067, 5316709, 5316709, 5316709, 2734067, 5697043, 5891822, 4018187, 4018187, 2657279, 2208382]⟩,
⟨60285,106579376829,21592378708,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 162936768, 162936768, 127173694, 80890784, 80890784, 80890784, 138562523, 80890784, 80890784, 80890784, 138562523, 75680028, 54649285, 97486041, 100547001, 143717820, 170456466],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 2356123, 2356123, 3068618, 4938171, 4938171, 4938171, 2806621, 4938171, 4938171, 4938171, 2806621, 5293983, 7407965, 4068241, 3938814, 2693384, 2230868]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 106374687962505793 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 106374687962505793 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 106374687962505793 ≤ 108766975745567583 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11255104117,0,228564036],
![0,0,0,0],
![61465391241,60748314033,802414156,125015955],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1140297770],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11606573314,0,284211943],
![0,0,0,0],
![496008995722,465849824335,66210621194,1512020809],
![5666115643978,0,0,0],
![40497329825158,0,0,0],
![0,993412214899,68196097180,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955137,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,127874687573,17785230407,402054266]
    | 3 => ![414257575893,119676025130,19640387320,437450642]
    | 4 => ![414257575893,127874687573,17785230407,437450642]
    | 5 => ![1379896529750,105722712213,18231681146,538508927]
    | 7 => ![1510636588171,105741497675,18246188519,477003111]
    | 9 => ![1353830302463,105922755995,20651633532,553060225]
    | 10 => ![1509435478983,105722712213,18231681146,477409679]
    | 12 => ![1289366760107,106539209298,20342252689,589047344]
    | 13 => ![1519722013252,105885553567,19203985091,473930438]
    | 15 => ![2544210117420,105722712213,18231681146,477409679]
    | 16 => ![3459530508933,133532806282,44242770459,332400310]
    | 17 => ![2176295169754,105722712213,18231681146,477409679]
    | 18 => ![2116867809042,108253108441,19907169693,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127853254838,17781279508,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 87931957, 94202088, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4527948, 4211181, 2734334, 2239129]⟩,
⟨67524,119655916539,19636136800,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 96262977, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4549474, 4119955, 2736602, 2239129]⟩,
⟨67524,127853254838,17781279508,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 94202088, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4549474, 4211181, 2736602, 2239129]⟩,
⟨52162,105704857186,18227714609,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93354265, 94698049, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4254013, 4186125, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215461,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 94714165, 94714165, 143557151, 170472582],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 4039333, 6458343, 6458343, 6458343, 3641821, 6458343, 6458343, 6458343, 3641821, 6913568, 7949408, 4185444, 4185444, 2696913, 2230673]⟩,
⟨51492,105904868659,20647279125,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93034229, 97386368, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5710585, 5710585, 5710585, 4065643, 5710585, 5710585, 5710585, 4065643, 6116660, 8617323, 4270181, 4072455, 2707165, 2225783]⟩,
⟨54930,105704857186,18227713145,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 94698049, 94698049, 143553576, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 4042494, 6463227, 6463227, 6463227, 3644700, 6463227, 6463227, 6463227, 3644700, 6918699, 7954079, 4186125, 4186125, 2696992, 2230868]⟩,
⟨51440,106521222400,20337940901,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 92242757, 97042677, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5797432, 5797432, 5797432, 4266637, 5797432, 5797432, 5797432, 4266637, 6211273, 8923020, 4310167, 4086987, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821485,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95071017, 95778179, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3830618, 6136195, 6136195, 6136195, 3620042, 6136195, 6136195, 6136195, 3620042, 6574828, 7914083, 4170355, 4140454, 2696319, 2221702]⟩,
⟨49350,105704857186,18227726539,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 76520952, 94698049, 94698049, 146633495, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 5235799, 4186125, 4186125, 2629341, 2230868]⟩,
⟨29424,133510459718,44234700665,0,0,0,0,[170456466, 170456466, 202924353, 205309544, 202924353, 202924353, 197090776, 129133695, 250671240, 170456466, 202924353, 146945235, 147660677, 147660677, 202924353, 147660677, 147660677, 147660677, 242680181, 138148790, 99102608, 118887642, 123593702, 149357868, 175165150],[2230868, 2230868, 1838628, 1818981, 1838628, 1838628, 1909103, 3013727, 1445339, 2230868, 1838628, 2622493, 2610576, 2610576, 1838628, 2610576, 2610576, 2610576, 1511161, 2815709, 3999887, 3300674, 3168878, 2582306, 2173983]⟩,
⟨50208,105704857186,18227719217,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 67444206, 94698049, 94698049, 145538427, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 5967134, 4186125, 4186125, 2653394, 2230868]⟩,
⟨47855,108234844736,19902946702,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 96559345, 96559345, 145361547, 172317762],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2797810, 2797810, 3698346, 5926918, 5926918, 5926918, 3050735, 5926918, 5926918, 5926918, 3050735, 6348294, 6100242, 4107424, 4107424, 2657279, 2208382]⟩,
⟨60285,106579376829,21592378650,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 95622234, 98436523, 143717820, 171306598],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 2955366, 2955366, 3512426, 5463845, 5463845, 5463845, 3512426, 5463845, 5463845, 5463845, 3512426, 5853443, 7739524, 4147048, 4028051, 2693384, 2220598]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 105141440878285372 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 105141440878285372 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 105141440878285372 ≤ 107533728661347162 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12273697547,0,228564036],
![0,0,0,0],
![445757230131,85665164526,3823003868,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1026313329],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,259988594],
![0,0,0,0],
![204768357123,443756807985,65153001763,1702873397],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,994762706079,66976629959,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426835697,107193470806,17041727294,538753016]
  | some i => match i.val with
    | 1 => ![448961423511,131160518769,17041727294,402054099]
    | 3 => ![414257558138,121142081942,19308653857,437450639]
    | 4 => ![414257558138,131160518769,17041727294,437450733]
    | 5 => ![1379896544291,104860811779,17467378634,529991431]
    | 7 => ![1510636588171,105741497675,18246188576,477003111]
    | 9 => ![1353830289897,104904224877,20651633232,542170773]
    | 10 => ![1509435478983,105722456682,18231680863,477409363]
    | 12 => ![1289366741649,105520549118,20342252676,576674407]
    | 13 => ![1519722013252,105885553567,19203984783,473930438]
    | 15 => ![1740650896201,104746733815,17488178033,498227924]
    | 16 => ![2395918698527,129057782188,34180947064,332400310]
    | 17 => ![1447879277139,104746733815,17488178033,498227924]
    | 18 => ![1398346486052,104829576704,17990075215,521371374]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896476,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 95556791, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 3509078, 3509078, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4433788, 4149815, 2734334, 2239129]⟩,
⟨67524,121121736572,19304456915,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 98075114, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4043333, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896476,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 59367283, 92999873, 61354200, 38340451, 89369676, 95556791, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6804330, 4271917, 6575205, 10642971, 4455314, 4149815, 2736602, 2239129]⟩,
⟨52162,104843095955,17463535538,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 142860913, 142860913, 109723061, 69791037, 69791037, 69791037, 125830878, 69791037, 69791037, 69791037, 125830878, 65295295, 50092081, 95218072, 96029646, 143168014, 170433360],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2712206, 2712206, 3594247, 5754066, 5754066, 5754066, 3106225, 5754066, 5754066, 5754066, 3106225, 6165384, 8096603, 4164137, 4129821, 2705461, 2231253]⟩,
⟨53724,105723639613,18242215518,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 148086823, 148086823, 113736775, 72344022, 72344022, 72344022, 134841962, 72344022, 72344022, 72344022, 134841962, 67683824, 53317536, 96823273, 96894824, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2603478, 2603478, 3454657, 5550026, 5550026, 5550026, 2888344, 5550026, 5550026, 5550026, 2888344, 5945379, 7598104, 4096264, 4093239, 2696913, 2221926]⟩,
⟨51492,104886502041,20647278825,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 124034295, 80229210, 80229210, 80229210, 124034295, 80229210, 80229210, 80229210, 124034295, 75061070, 49449007, 94898035, 99567026, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2646486, 2646486, 3156539, 4979223, 4979223, 4979223, 3156539, 4979223, 4979223, 4979223, 3156539, 5336809, 8207957, 4177669, 3980250, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 147989475, 147989475, 113662008, 72296465, 72296465, 72296465, 134759176, 72296465, 72296465, 72296465, 134759176, 67639331, 53287903, 96808526, 96878707, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2605099, 2605099, 3457257, 5553813, 5553813, 5553813, 2890162, 5553813, 5553813, 5553813, 2890162, 5949418, 7602335, 4096888, 4093921, 2696992, 2221955]⟩,
⟨51440,105502726741,20337940888,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 78897140, 78897140, 78897140, 119591226, 78897140, 78897140, 78897140, 119591226, 74112233, 47858641, 94106563, 99223336, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2761247, 2761247, 3280970, 5071390, 5071390, 5071390, 3280970, 5071390, 5071390, 5071390, 3280970, 5409235, 8483708, 4216007, 3994783, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821177,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 154513750, 154513750, 118672920, 75483734, 75483734, 75483734, 135468169, 75483734, 75483734, 75483734, 135468169, 70621285, 53541682, 96934824, 97958837, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2496425, 2496425, 3306688, 5307565, 5307565, 5307565, 2874589, 5307565, 5307565, 5307565, 2874589, 5687197, 7566102, 4091548, 4048249, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343508,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 106308224, 106308224, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 58992170, 96052752, 96052752, 144241769, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3713009, 3713009, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 6847587, 4128844, 4128844, 2681875, 2230868]⟩,
⟨29424,129036158374,34174502329,0,0,0,0,[170456466, 194184326, 170456466, 194184326, 194184326, 194184326, 165135657, 165135657, 202924353, 202924353, 195858911, 124579086, 124579086, 124579086, 195858911, 124579086, 124579086, 124579086, 170456466, 116554053, 75158129, 107692611, 114596707, 146192118, 172999351],[2230868, 1944215, 2230868, 1944215, 1944215, 1944215, 2319496, 2319496, 1838628, 1838628, 1923985, 3141282, 3141282, 3141282, 1923985, 3141282, 3141282, 3141282, 2230868, 3366028, 5330093, 3664862, 3424750, 2639036, 2200148]⟩,
⟨50208,104729036415,17484336186,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 130516502, 69859219, 69859219, 69859219, 130516502, 65359085, 51769268, 96052752, 96052752, 143370359, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3970685, 3970685, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2983354, 5747876, 5747876, 5747876, 2983354, 6158834, 7831622, 4128844, 4128844, 2701016, 2230868]⟩,
⟨47855,104811865925,17986161849,0,0,0,0,[113333136, 113333136, 113333136, 113333136, 113333136, 113333136, 96379261, 96379261, 146368272, 146368272, 112416857, 71504468, 71504468, 71504468, 127102515, 71504468, 71504468, 71504468, 127102515, 66898352, 50547255, 95444597, 96610308, 143222929, 170968026],[3468695, 3468695, 3468695, 3468695, 3468695, 3468695, 4115039, 4115039, 2635166, 2635166, 3500561, 5616875, 5616875, 5616875, 3070612, 5616875, 5616875, 5616875, 3070612, 6016692, 8024211, 4154559, 4105269, 2704254, 2224688]⟩,
⟨47901,107175378240,17037951528,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 129133695, 140004744, 107529405, 68395728, 68395728, 68395728, 124626799, 68395728, 68395728, 68395728, 124626799, 63989868, 49661089, 95003582, 95556791, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4226264, 4226264, 3013727, 2774943, 3670538, 5880746, 5880746, 5880746, 3139946, 5880746, 5880746, 5880746, 3139946, 6299435, 8171233, 4173206, 4149815, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 102474283113889355 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 102474283113889355 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 102474283113889355 ≤ 104753304820623113 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12231082516,0,228564036],
![0,0,0,0],
![61465391241,60748314033,1545917216,125015955],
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
![496008995722,465480184512,66210621194,1512020809],
![5703407821987,0,0,0],
![40460037647150,0,0,0],
![0,993781854721,68196097180,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526189431,105042132848,17713404090,491921327]
  | some i => match i.val with
    | 1 => ![448961411439,131160518769,17041727347,402054249]
    | 3 => ![414257593625,121142081942,19308653910,437450642]
    | 4 => ![414257593625,131160518769,17041727347,437450642]
    | 5 => ![1379896529750,104746733815,17488178086,538508910]
    | 7 => ![1510636588171,105741497675,18246188629,477003111]
    | 9 => ![1353830320195,104946777597,20651633203,553060208]
    | 10 => ![1509435478983,105722456682,18231680926,477409363]
    | 12 => ![1289366741649,105563226783,20342252538,589047327]
    | 13 => ![1519722013252,105885553567,19203984875,473930438]
    | 15 => ![1955690164022,104746733815,17488178086,498227965]
    | 16 => ![2590244024865,132484521144,37847451420,273956488]
    | 17 => ![1514403372411,104746733815,17488178086,498227965]
    | 18 => ![1571521046185,105652081741,18178072334,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896529,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88389824, 94202088, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4504817, 4211181, 2734334, 2239129]⟩,
⟨67524,121121736572,19304456968,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87963737, 96720411, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4526342, 4100614, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896529,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87963737, 94202088, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4526342, 4211181, 2736602, 2239129]⟩,
⟨52162,104729036415,17484331630,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93812132, 94698049, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4230882, 4186125, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 95417334, 95540121, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 3877315, 6208069, 6208069, 6208069, 3641821, 6208069, 6208069, 6208069, 3641821, 6650616, 7949408, 4155712, 4150520, 2696913, 2221926]⟩,
⟨51492,104929047888,20647278796,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 93492096, 98212323, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5516522, 5516522, 5516522, 4065643, 5516522, 5516522, 5516522, 4065643, 5909638, 8617323, 4247050, 4037531, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712925,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 95402587, 95524004, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 3880476, 6212952, 6212952, 6212952, 3644700, 6212952, 6212952, 6212952, 3644700, 6655747, 7954079, 4156335, 4151201, 2696992, 2221955]⟩,
⟨51440,105545397513,20337940750,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 92700623, 97868633, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5597274, 5597274, 5597274, 4266637, 5597274, 5597274, 5597274, 4266637, 5995782, 8923020, 4287035, 4052063, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821269,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 95528884, 96604134, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3691119, 5914919, 5914919, 5914919, 3620042, 5914919, 5914919, 5914919, 3620042, 6335597, 7914083, 4150995, 4105530, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343561,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 94698049, 94698049, 144881815, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 6503593, 4186125, 4186125, 2667817, 2230868]⟩,
⟨29424,132462343887,37840414518,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 178529297, 178529297, 202924353, 202924353, 182765721, 129133695, 129133695, 129133695, 182765721, 129133695, 129133695, 129133695, 182765721, 120815265, 77656644, 108672565, 117315114, 146770511, 173395049],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2133341, 2133341, 1838628, 1838628, 2082162, 3013727, 3013727, 3013727, 2082162, 3013727, 3013727, 3013727, 2082162, 3246690, 5157220, 3630781, 3344714, 2626331, 2195367]⟩,
⟨50208,104729036415,17484336239,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 104378338, 104378338, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 108614762, 62394813, 62394813, 62394813, 108614762, 58375513, 51114824, 94698049, 94698049, 143568362, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3780127, 3780127, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3632791, 6463227, 6463227, 6463227, 3632791, 6918699, 7934762, 4186125, 4186125, 2696667, 2230868]⟩,
⟨47855,105634238121,18174128604,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 95464450, 95464450, 143738368, 171222868],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3643213, 3643213, 2943075, 2943075, 3892158, 6230998, 6230998, 6230998, 3495878, 6230998, 6230998, 6230998, 3495878, 6674706, 7712682, 4153720, 4153720, 2692933, 2221609]⟩,
⟨54277,105024387739,17709486369,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 94875756, 94948252, 143425860, 170706669],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 3916342, 3916342, 3161963, 3161963, 3993415, 6387412, 6387412, 6387412, 3747555, 6387412, 6387412, 6387412, 3747555, 6839044, 8124036, 4178611, 4175546, 2699797, 2227845]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 102539558140267154 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 102539558140267154 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 102539558140267154 ≤ 104864602584734199 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12176800878,0,228564036],
![0,0,0,0],
![61465391241,60226562615,1816781780,125015955],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1091670462],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11433197798,0,289247663],
![0,0,0,0],
![496008995722,466133947824,65939756630,1534794111],
![5707580910138,0,0,0],
![40455864558998,0,0,0],
![0,993823218344,68214288293,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426800859,107247752444,17023536110,545931737]
  | some i => match i.val with
    | 1 => ![448961428335,131240912421,17023536035,402054099]
    | 3 => ![414257559585,121216503921,19291814372,437450642]
    | 4 => ![414257559585,131240912421,17023536035,437450642]
    | 5 => ![1379896549115,104801015453,17469986774,536179262]
    | 7 => ![1510636588171,105741497675,18246188629,477003111]
    | 9 => ![1353830289897,105001059234,20651633268,550730560]
    | 10 => ![1509435478983,105722456682,18231680879,477409363]
    | 12 => ![1289366741996,105617507596,20342252543,586717679]
    | 13 => ![1519722013252,105885553567,19203984850,473930438]
    | 15 => ![1667161441847,104746775984,17488178086,498227965]
    | 16 => ![2131997680243,120671204462,37523346462,328192486]
    | 17 => ![1447879281963,104746775984,17488178086,498227965]
    | 18 => ![1418917282764,104749005084,17981537745,516836682]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131218936015,17019708156,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88441061, 94181879, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4502228, 4212202, 2734334, 2239129]⟩,
⟨67524,121196146531,19287620149,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88014973, 96701704, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4523754, 4101405, 2736602, 2239129]⟩,
⟨67524,131218936015,17019708156,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88014973, 94181879, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4523754, 4212202, 2736602, 2239129]⟩,
⟨52162,104783309286,17466143257,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 99344049, 63223091, 63223091, 63223091, 99344049, 63223091, 63223091, 63223091, 99344049, 59150436, 47796436, 93863369, 94677840, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 3989678, 6378173, 6378173, 6378173, 3989678, 6378173, 6378173, 6378173, 3989678, 6829337, 8495493, 4228293, 4187146, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 103397413, 65767526, 65767526, 65767526, 108355132, 65767526, 65767526, 65767526, 108355132, 61530965, 51021891, 95468570, 95540121, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 3818290, 6119359, 6119359, 6119359, 3641821, 6119359, 6119359, 6119359, 3641821, 6554820, 7949408, 4153545, 4150520, 2696913, 2221926]⟩,
⟨51492,104983320759,20647278861,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 73652714, 73652714, 73652714, 97547466, 73652714, 73652714, 73652714, 97547466, 68908211, 47153362, 93543332, 98212323, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5445823, 5445823, 5445823, 4065643, 5445823, 5445823, 5445823, 4065643, 5834218, 8617323, 4244462, 4037531, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712878,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 103322645, 65719969, 65719969, 65719969, 108272346, 65719969, 65719969, 65719969, 108272346, 61486472, 50992258, 95453823, 95524004, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 3821451, 6123676, 6123676, 6123676, 3644700, 6123676, 6123676, 6123676, 3644700, 6559951, 7954079, 4154169, 4151201, 2696992, 2221955]⟩,
⟨51440,105599669560,20337940755,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 72638546, 72638546, 72638546, 93104397, 72638546, 72638546, 72638546, 93104397, 67959373, 45562996, 92751860, 97868633, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5526575, 5526575, 5526575, 4266637, 5526575, 5526575, 5526575, 4266637, 5920362, 8923020, 4284447, 4052063, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821244,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 108333558, 68907238, 68907238, 68907238, 108981339, 68907238, 68907238, 68907238, 108981339, 64468426, 51246037, 95580121, 96604134, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3642571, 5834306, 5834306, 5834306, 3620042, 5834306, 5834306, 5834306, 3620042, 6250293, 7914083, 4148829, 4105530, 2696319, 2221702]⟩,
⟨49350,104729078578,17484343561,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105227039, 105227039, 129538492, 129538492, 99490892, 63282723, 63282723, 63282723, 119143414, 63282723, 63282723, 63282723, 119143414, 59206226, 54883481, 94698049, 94698049, 144023034, 170476674],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3750610, 3750610, 3004836, 3004836, 3983469, 6372050, 6372050, 6372050, 3293511, 6372050, 6372050, 6372050, 3293511, 6822903, 7374528, 4186125, 4186125, 2686680, 2230624]⟩,
⟨29424,120650935142,37516361906,0,0,0,0,[172794065, 172794065, 172794065, 172794065, 172794065, 172794065, 146945235, 146945235, 170456466, 170456466, 151181659, 128959169, 128959169, 128959169, 146945235, 128959169, 128959169, 128959169, 146945235, 120651981, 66351349, 103097532, 116955067, 145406579, 172461937],[2202628, 2202628, 2202628, 2202628, 2202628, 2202628, 2622493, 2622493, 2230868, 2230868, 2551927, 3018615, 3018615, 3018615, 2622493, 3018615, 3018615, 3018615, 2622493, 3251263, 6066354, 3830970, 3354797, 2656290, 2206640]⟩,
⟨50208,104729078578,17484336239,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 122329315, 122329315, 99490892, 63282723, 63282723, 63282723, 104029672, 63282723, 63282723, 63282723, 104029672, 59206226, 49473623, 94698049, 94698049, 143370359, 170476674],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3970685, 3970685, 3204288, 3204288, 3983469, 6372050, 6372050, 6372050, 3792253, 6372050, 6372050, 6372050, 3792253, 6822903, 8203695, 4186125, 4186125, 2701016, 2230624]⟩,
⟨47855,104731307317,17977625757,0,0,0,0,[115000349, 113333136, 115000349, 115000349, 115000349, 115000349, 97797070, 97797070, 119981994, 119981994, 102033495, 64899985, 64899985, 64899985, 102033495, 64899985, 64899985, 64899985, 102033495, 60719309, 48759105, 94342457, 95246121, 143284156, 171009914],[3410712, 3468695, 3410712, 3410712, 3410712, 3410712, 4055089, 4055089, 3270026, 3270026, 3875961, 6205977, 6205977, 6205977, 3875961, 6205977, 6205977, 6205977, 3875961, 6648418, 8327420, 4204090, 4162951, 2702910, 2224182]⟩,
⟨47901,107229651111,17019763282,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 115403567, 115403567, 97096292, 61759600, 61759600, 61759600, 98139970, 61759600, 61759600, 61759600, 98139970, 57781219, 47365444, 93648878, 94181879, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4226264, 4226264, 3398248, 3398248, 4084720, 6528455, 6528455, 6528455, 4040591, 6528455, 6528455, 6528455, 4040591, 6995172, 8577144, 4239129, 4212202, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 101242019162021961 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 101242019162021961 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 101242019162021961 ≤ 103521040868755719 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![1383589140503,118221981099,7039793364,0],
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
![0,457618953766,79148031561,1328119892],
![8491626670454,0,0,0],
![38565976895637,0,0,0],
![0,914129759007,54591875476,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713404270,491922038]
  | some i => match i.val with
    | 1 => ![448961405522,129187478584,17488177826,402054122]
    | 3 => ![414257554518,120934229008,19355689934,437450629]
    | 4 => ![414257554518,129187478584,17488177826,437450629]
    | 5 => ![1379896525519,104746588761,17488177929,524585427]
    | 7 => ![1510636588171,105741497675,18246188809,477003469]
    | 9 => ![1353830285048,103710504474,20651633140,535532923]
    | 10 => ![1509435478983,105722456682,18231681134,477409447]
    | 12 => ![1289366743477,104956940629,20342252679,562606809]
    | 13 => ![1519722013252,105885553567,19203984903,473930438]
    | 15 => ![1955690164022,104746588761,17488177929,498227895]
    | 16 => ![2859513452073,144858036750,34437318389,273956488]
    | 17 => ![1644438584982,104746588761,17488177929,498227895]
    | 18 => ![1612537011818,105652081741,18178072226,478910936]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129165833823,17484274904,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 111504922, 115173298, 147760845, 175818840],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2328660, 2328660, 3090050, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325494, 6318346, 3532277, 3404697, 2608908, 2166086]⟩,
⟨67524,120913917208,19351485394,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 177116747, 177116747, 136032936, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 117247913, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2150406, 2150406, 2862184, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3544425, 3346596, 2610628, 2166086]⟩,
⟨67524,129165833823,17484274904,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 111155610, 115173298, 147657552, 175818840],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2328660, 2328660, 3090050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325494, 6406264, 3544425, 3404697, 2610628, 2166086]⟩,
⟨52162,104728891385,17484331473,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 129133695, 75224606, 74701164, 115173298, 115173298, 149075332, 175818840],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 3013727, 5325494, 5362342, 3404697, 3404697, 2587012, 2166086]⟩,
⟨53724,105723639613,18242215751,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 116015371, 116015371, 149464469, 176660912],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2243937, 2243937, 2987781, 4819311, 4819311, 4819311, 2470733, 4819311, 4819311, 4819311, 2470733, 5164644, 5138541, 3381114, 3381114, 2580530, 2155913]⟩,
⟨51492,103692974432,20647278733,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 115173298, 115173298, 148997748, 176735714],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2045352, 2045352, 2715482, 4395825, 4395825, 4395825, 2294662, 4395825, 4395825, 4395825, 2294662, 4698085, 5413546, 3404697, 3404697, 2588305, 2155009]⟩,
⟨54930,105704601696,18227713133,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 115999254, 115999254, 149460894, 176644796],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2245559, 2245559, 2989423, 4822140, 4822140, 4822140, 2472224, 4822140, 4822140, 4822140, 2472224, 5167723, 5140591, 3381566, 3381566, 2580590, 2156108]⟩,
⟨51440,104939209279,20337940891,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 170456466, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 115038970, 117548145, 148805878, 176604449],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2070431, 2230868, 2750504, 4494059, 4494059, 4494059, 2354264, 4494059, 4494059, 4494059, 2354264, 4754530, 5540177, 3409369, 3338188, 2591501, 2156595]⟩,
⟨59598,105867672239,19199821297,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 117079384, 117079384, 149491511, 177073514],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2162704, 2162704, 2879357, 4632532, 4632532, 4632532, 2372270, 4632532, 4632532, 4632532, 2372270, 4962204, 5123032, 3351316, 3351316, 2580080, 2150928]⟩,
⟨49350,104728891385,17484343404,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 115173298, 115173298, 150789133, 175818840],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4478717, 3404697, 3404697, 2558466, 2166086]⟩,
⟨29424,144833861078,34430832249,0,0,0,0,[202924353, 202924353, 231078418, 202924353, 202924353, 231078418, 173403768, 173403768, 250671240, 202924353, 202924353, 135964272, 135964272, 135964272, 202924353, 135964272, 135964272, 135964272, 146945235, 127205838, 111204456, 130843307, 134002056, 153479287, 179801689],[1838628, 1838628, 1606724, 1838628, 1838628, 1606724, 2195262, 2195262, 1445339, 1838628, 1838628, 2863692, 2863692, 2863692, 1838628, 2863692, 2863692, 2863692, 2622493, 3067718, 3542726, 2976175, 2906793, 2513656, 2117970]⟩,
⟨50208,104728891385,17484336082,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 115173298, 115173298, 149862719, 175818840],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3725204, 3725204, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4918133, 3404697, 3404697, 2573897, 2166086]⟩,
⟨47855,105634238121,18174128497,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 115939700, 115939700, 149767767, 176585242],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2251550, 2251550, 2995491, 4832594, 4832594, 4832594, 2477735, 4832594, 4832594, 4832594, 2477735, 5179099, 4964953, 3383233, 3383233, 2575478, 2156827]⟩,
⟨54277,105024387739,17709486549,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 115423502, 115423502, 149333178, 176069043],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2303486, 2303486, 3057543, 4923208, 4923208, 4923208, 2525503, 4923208, 4923208, 4923208, 2525503, 5277701, 5213836, 3397690, 3397690, 2582717, 2163063]⟩]  -- adjusted tangent
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 109707150122950378 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 109707150122950378 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 109707150122950378 ≤ 112032194567417423 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![640967267873,91231327299,4681854815,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,904873712],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8356829692,0,225367353],
![0,0,0,0],
![0,490485136936,74835783878,1454685894],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,909055655362,61733641983,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799601004,116998564357,20483552215,421838665]
  | some i => match i.val with
    | 1 => ![448961394786,131271576504,17016597565,402054219]
    | 3 => ![414257559751,131271585389,17016597565,437450629]
    | 4 => ![414257559751,131271585389,17016597565,437450629]
    | 5 => ![1842096426852,117896297173,18230113569,532402686]
    | 7 => ![2031974057786,116470077459,20109216447,430059383]
    | 9 => ![1844736406172,117483766950,24194682234,488794547]
    | 10 => ![2029361336120,116433581030,20083358697,430628064]
    | 12 => ![1706374003294,117964216747,24483091505,532386329]
    | 13 => ![2017217062132,116264150074,19963174599,434453799]
    | 15 => ![2904008206151,115313030092,19289591234,448059915]
    | 16 => ![4000796055287,139702693673,47317392089,273956488]
    | 17 => ![2496511339579,115313030092,19289591234,448059915]
    | 18 => ![2477720722501,116386786779,20050223022,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770806,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 102526396, 107239528, 147760845, 175818840],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 3855119, 3680619, 2608908, 2166086]⟩,
⟨67524,131249604030,17012770806,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107239528, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 3869889, 3680619, 2610628, 2166086]⟩,
⟨67524,131249604030,17012770806,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107239528, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 3869889, 3680619, 2610628, 2166086]⟩,
⟨52162,117876476021,18226147285,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153741931, 153741931, 118080127, 75106676, 75106676, 75106676, 139308715, 75106676, 75106676, 75106676, 139308715, 70268515, 61916512, 108436597, 108587620, 149508516, 177085148],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2509281, 2509281, 3323289, 5333654, 5333654, 5333654, 2790231, 5333654, 5333654, 5333654, 2790231, 5715286, 6512342, 3638988, 3633735, 2579797, 2150788]⟩,
⟨53724,116450486652,20104942496,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166350935, 166350935, 127764362, 81266484, 81266484, 81266484, 149848420, 81266484, 81266484, 81266484, 149848420, 76031527, 66600940, 110347813, 110675110, 150073671, 177471790],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2299254, 2299254, 3052076, 4915821, 4915821, 4915821, 2574135, 4915821, 4915821, 4915821, 2574135, 5269663, 6043693, 3572519, 3561136, 2570383, 2146117]⟩,
⟨51492,117464012425,24189755599,0,0,0,0,[122501437, 122501437, 122501437, 122501437, 122501437, 122501437, 103876526, 103876526, 166835017, 166835017, 139455253, 94658879, 94658879, 94658879, 139455253, 94658879, 94658879, 94658879, 139455253, 88561221, 61981641, 108463169, 115213644, 149516374, 177090524],[3199468, 3199468, 3199468, 3199468, 3199468, 3199468, 3798032, 3798032, 2291190, 2291190, 2787012, 4188104, 4188104, 4188104, 2787012, 4188104, 4188104, 4188104, 2787012, 4496158, 6505654, 3638063, 3403567, 2579666, 2150723]⟩,
⟨54930,116413996117,20079091637,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 166177427, 166177427, 127631101, 81181721, 81181721, 81181721, 149703387, 81181721, 81181721, 81181721, 149703387, 75952224, 66536480, 110321514, 110646385, 150065894, 177466470],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2302144, 2302144, 3055808, 4920864, 4920864, 4920864, 2576551, 4920864, 4920864, 4920864, 2576551, 5275150, 6049546, 3573433, 3562135, 2570513, 2146181]⟩,
⟨51440,117944384626,24478110941,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 107070480, 115534037, 149104550, 176808781],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2444236, 2444236, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 6896486, 3686499, 3394594, 2586526, 2154127]⟩,
⟨59598,116244592526,19958888378,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165370977, 165370977, 127011714, 80787751, 80787751, 80787751, 149029285, 80787751, 80787751, 80787751, 146945235, 75583632, 66236872, 110199276, 110512873, 150029748, 177441741],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2315577, 2315577, 3073155, 4944301, 4944301, 4944301, 2587779, 4944301, 4944301, 4944301, 2622493, 5300653, 6076747, 3577685, 3566778, 2571115, 2146480]⟩,
⟨49350,115293626158,19285465767,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 88114693, 109764591, 109764591, 152669207, 178343903],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2390863, 2390863, 3170374, 5093353, 5093353, 5093353, 2605868, 5093353, 5093353, 5093353, 2605868, 5456564, 4518716, 3592802, 3592802, 2527149, 2135581]⟩,
⟨29424,139679350626,47308825722,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 208239999, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 130165022, 140900604, 155933703, 181480840],[1838628, 1838628, 1838628, 1838628, 1794843, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 3404697, 2991074, 2755265, 2472773, 2097684]⟩,
⟨50208,115293626158,19285458445,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 146945235, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 78061434, 109764591, 109764591, 151456327, 178343903],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2390863, 2622493, 3170374, 5093353, 5093353, 5093353, 2605868, 5093353, 5093353, 5093353, 2605868, 5456564, 5129213, 3592802, 3592802, 2547352, 2135581]⟩,
⟨47855,116367209425,20045976927,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 165955082, 165955082, 127460331, 81073100, 81073100, 81073100, 152637681, 81073100, 81073100, 81073100, 152637681, 75850600, 77597854, 110609575, 110609575, 151400398, 178379450],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2305847, 2305847, 3060591, 4927326, 4927326, 4927326, 2527674, 4927326, 4927326, 4927326, 2527674, 5282181, 5161288, 3563415, 3563415, 2548284, 2135151]⟩,
⟨60285,116978888196,20479155551,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 168862773, 168862773, 129693558, 82493579, 82493579, 82493579, 151948033, 82493579, 82493579, 82493579, 151948033, 77179575, 67534125, 110728547, 111090959, 150186255, 177548813],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2257414, 2257414, 3001430, 4842823, 4842823, 4842823, 2539162, 4842823, 4842823, 4842823, 2539162, 5190229, 5958970, 3559278, 3546674, 2568508, 2145186]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 115053054565091736 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 115053054565091736 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 115053054565091736 ≤ 117445342348153526 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14616342265,0,200542547],
![0,0,0,0],
![640967267873,93149427351,4641636400,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907655906],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8378493970,0,238059729],
![0,0,0,0],
![0,488404664581,74650589770,1447049272],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,910341853618,61918836092,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1823027519361,116364892211,18088286440,531963192]
  | some i => match i.val with
    | 1 => ![448961394786,131093835578,17056815980,402054219]
    | 3 => ![414257559751,131093844464,17056815980,437450629]
    | 4 => ![414257559751,131093844464,17056815980,437450629]
    | 5 => ![1842096396658,115898695787,18230113752,521350925]
    | 7 => ![2031974057786,116470172115,20109216355,430059383]
    | 9 => ![1843195962640,117561971476,24217195743,481441793]
    | 10 => ![2029361336120,116433581030,20083358719,430627332]
    | 12 => ![1706776164888,116790989140,24528249770,524421456]
    | 13 => ![2017217062132,116263900715,19963174668,433266629]
    | 15 => ![2331499763612,115457322369,18411069602,508832843]
    | 16 => ![3274899636282,137485593424,40672938149,273956488]
    | 17 => ![1949153429498,115313180474,19289591358,448059774]
    | 18 => ![1884316233792,115667969320,19885794428,468486502]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131071882926,17052982726,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 102526396, 107033796, 147760845, 175818840],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 3855119, 3687774, 2608908, 2166086]⟩,
⟨67524,131071891811,17052982726,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 115173298, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107033796, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3404697, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 3869889, 3687774, 2610628, 2166086]⟩,
⟨67524,131071891811,17052982726,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107033796, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 3869889, 3687774, 2610628, 2166086]⟩,
⟨52162,115879197263,18226147468,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153472061, 153472061, 117872856, 74974837, 74974837, 74974837, 139308715, 74974837, 74974837, 74974837, 139308715, 70145170, 61916512, 108337210, 108337210, 149508516, 177085148],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2513776, 2513776, 3329094, 5342775, 5342775, 5342775, 2790231, 5342775, 5342775, 5342775, 2790231, 5725108, 6512342, 3642444, 3642444, 2579797, 2150788]⟩,
⟨53724,116450581293,20104942404,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166081065, 166081065, 127557091, 81134646, 81134646, 81134646, 149848420, 81134646, 81134646, 81134646, 149848420, 75908181, 66600940, 110347813, 110424700, 150073671, 176872358],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2303749, 2303749, 3057881, 4923664, 4923664, 4923664, 2574135, 4923664, 4923664, 4923664, 2574135, 5278197, 6043693, 3572519, 3569845, 2570383, 2153358]⟩,
⟨51492,117542204320,24212265471,0,0,0,0,[122399145, 122399145, 122399145, 122399145, 122399145, 122399145, 103791022, 103791022, 166732726, 166732726, 139369749, 94600841, 94600841, 94600841, 139369749, 94600841, 94600841, 94600841, 139369749, 88506922, 61943639, 108447664, 114988244, 149511789, 177087387],[3202333, 3202333, 3202333, 3202333, 3202333, 3202333, 3801647, 3801647, 2292894, 2292894, 2788890, 4191036, 4191036, 4191036, 2788890, 4191036, 4191036, 4191036, 2788890, 4498901, 6509556, 3638603, 3411133, 2579742, 2150761]⟩,
⟨54930,116413996117,20079091659,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165907557, 165907557, 127423830, 81049883, 81049883, 81049883, 149703387, 81049883, 81049883, 81049883, 149703387, 75828878, 66536480, 110321514, 110395975, 150065894, 177466470],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2306639, 2306639, 3061613, 4928707, 4928707, 4928707, 2576551, 4928707, 4928707, 4928707, 2576551, 5283684, 6049546, 3573433, 3570844, 2570513, 2146181]⟩,
⟨51440,116771346503,24523261912,0,0,0,0,[113340054, 113340054, 113340054, 113340054, 113340054, 113340054, 96218644, 96218644, 157673635, 157673635, 131797371, 89460892, 89460892, 89460892, 131797371, 89460892, 89460892, 89460892, 131797371, 89460892, 58578054, 107074527, 115333793, 149105747, 176809600],[3468454, 3468454, 3468454, 3468454, 3468454, 3468454, 4121830, 4121830, 2443791, 2443791, 2955219, 4450706, 4450706, 4450706, 2955219, 4450706, 4450706, 4450706, 2955219, 4450706, 6895342, 3686358, 3400202, 2586506, 2154117]⟩,
⟨59598,116244343207,19958888447,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165101107, 165101107, 126804443, 80655912, 80655912, 80655912, 149029285, 80655912, 80655912, 80655912, 149029285, 75460286, 66236872, 110199276, 110262463, 150029748, 177441741],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2320072, 2320072, 3078959, 4952144, 4952144, 4952144, 2587779, 4952144, 4952144, 4952144, 2587779, 5309187, 6076747, 3577685, 3575487, 2571115, 2146480]⟩,
⟨49350,115437895129,18407086023,0,0,0,0,[123540363, 123540363, 123540363, 123540363, 123540363, 123540363, 113626612, 113626612, 154686295, 154686295, 118805438, 75568021, 75568021, 75568021, 142273179, 75568021, 75568021, 75568021, 142273179, 70700142, 73990470, 108538233, 108538233, 150965184, 177323277],[3170372, 3170372, 3170372, 3170372, 3170372, 3170372, 3458488, 3458488, 2493551, 2493551, 3302977, 5301733, 5301733, 5301733, 2725116, 5301733, 5301733, 5301733, 2725116, 5680919, 5418930, 3635453, 3635453, 2555533, 2147911]⟩,
⟨29424,137462608456,40665444910,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 183261834, 202924353, 202924353, 170456466, 148543721, 148543721, 148543721, 170456466, 148543721, 148543721, 148543721, 202924353, 138974953, 97264871, 122858499, 133268887, 153773134, 175818840],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2076168, 1838628, 1838628, 2230868, 2595867, 2595867, 2595867, 2230868, 2595867, 2595867, 2595867, 1838628, 2797562, 4077592, 3189468, 2922897, 2508761, 2166086]⟩,
⟨50208,115293776515,19285458569,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 160581283, 160581283, 123333031, 78447867, 78447867, 78447867, 145251222, 78447867, 78447867, 78447867, 145251222, 73394477, 64557691, 109514181, 109514181, 149827162, 177303145],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3596005, 3596005, 2395358, 2395358, 3176179, 5102475, 5102475, 5102475, 2659703, 5102475, 5102475, 5102475, 2659703, 5466385, 6241127, 3601511, 3601511, 2574489, 2148154]⟩,
⟨47855,115648508060,19881574889,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 164581877, 164581877, 126405653, 80402256, 80402256, 80402256, 141652248, 80402256, 80402256, 80402256, 141652248, 75222969, 62958108, 108861561, 110176501, 149634180, 177171119],[3125860, 3125860, 3125860, 3125860, 3125860, 3125860, 3721171, 3721171, 2328721, 2328721, 3090128, 4967250, 4967250, 4967250, 2738755, 4967250, 4967250, 4967250, 2738755, 5325607, 6405383, 3624208, 3578477, 2577704, 2149749]⟩,
⟨47901,116345318392,18084341648,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 152520384, 152520384, 117141929, 74509920, 74509920, 74509920, 138250243, 74509920, 74509920, 74509920, 138250243, 69710201, 61446068, 108179654, 108179654, 147657552, 176964698],[3239841, 3239841, 3239841, 3239841, 3239841, 3239841, 3848983, 3848983, 2529628, 2529628, 3349564, 5377569, 5377569, 5377569, 2813480, 5377569, 5377569, 5377569, 2813480, 5761405, 6564611, 3647924, 3647924, 2610628, 2152243]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 111712041968648644 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 111712041968648644 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 111712041968648644 ≤ 113991063675382402 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![0,43932060201,2100772637,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,917523451],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10690325618,0,266338985],
![0,0,0,0],
![214165845203,1451494253103,136944606909,1488309656],
![7912429586448,0,0,0],
![39403514250116,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552193,421838665]
  | some i => match i.val with
    | 1 => ![448961425578,131271576506,17016597504,402054442]
    | 3 => ![414257592087,131271585389,17016597504,437450629]
    | 4 => ![414257592087,131271585389,17016597504,437450629]
    | 5 => ![1842096389864,116816642062,18230113507,543346323]
    | 7 => ![2031974067436,116470077459,20109216654,430059383]
    | 9 => ![1828672653563,118299320113,24429462696,494360526]
    | 10 => ![2029361336120,116433581030,20083358623,430627332]
    | 12 => ![1706374003294,117558931868,24673263882,541205532]
    | 13 => ![2017217062132,116263900715,19963174599,433266629]
    | 15 => ![2935738063243,116816382890,18230113628,543346323]
    | 16 => ![3893780302514,165625765092,49898464684,332400310]
    | 17 => ![2351642113888,115312951651,19289591251,448059241]
    | 18 => ![2436213050359,116386786779,20050222911,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595147,17012770745,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 94698049, 170456466, 145283841, 173368310],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 4186125, 2230868, 2658986, 2195690]⟩,
⟨67524,131249604030,17012770745,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4203773, 2195685, 2661255, 2195690]⟩,
⟨67524,131249604030,17012770745,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4203773, 2195685, 2661255, 2195690]⟩,
⟨52162,116796995283,18226147224,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 100608249, 174716837, 147031512, 174634618],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6039623, 6039623, 6039623, 3804228, 6039623, 6039623, 6039623, 3804228, 6467558, 7891869, 3936224, 2179399, 2621056, 2180392]⟩,
⟨53724,116450486652,20104942703,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 102519466, 176804328, 147596667, 175021260],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5513276, 5513276, 5513276, 3436123, 5513276, 5513276, 5513276, 3436123, 5906174, 7215188, 3855412, 2154180, 2611642, 2175721]⟩,
⟨51492,118279433870,24424498141,0,0,0,0,[121434697, 121434697, 121434697, 121434697, 121434697, 121434697, 102984852, 102984852, 123204248, 123204248, 102984852, 86967597, 86967597, 86967597, 102984852, 86967597, 86967597, 86967597, 102984852, 81365387, 51055811, 100473130, 181603678, 146991557, 174607284],[3229343, 3229343, 3229343, 3229343, 3229343, 3229343, 3835734, 3835734, 3179785, 3179785, 3835734, 4576667, 4576667, 4576667, 3835734, 4576667, 4576667, 4576667, 3835734, 4909938, 7944063, 3941938, 2096200, 2621722, 2180722]⟩,
⟨54930,116413996117,20079091563,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 102493166, 176775602, 147588890, 175015940],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5520025, 5520025, 5520025, 3441167, 5520025, 5520025, 5520025, 3441167, 5913374, 7223483, 3856524, 2154527, 2611772, 2175786]⟩,
⟨51440,117539165203,24668252603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 99242133, 181874516, 146627546, 174358251],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4536292, 4536292, 4536292, 4122774, 4536292, 4536292, 4536292, 4122774, 4865457, 8452179, 3993988, 2092928, 2629471, 2183731]⟩,
⟨59598,116244343207,19958888378,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 102370928, 146945235, 147552744, 174991211],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5551394, 5551394, 5551394, 3464611, 5551394, 5551394, 5551394, 3464611, 5946838, 7262036, 3861693, 2622493, 2612374, 2176084]⟩,
⟨49350,116796736153,18226159274,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 111616317, 170456466, 150286644, 174716402],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 2853626, 2853626, 3766222, 6039623, 6039623, 6039623, 3116190, 6039623, 6039623, 6039623, 3116190, 6467558, 5108003, 3528402, 2230868, 2566836, 2179404]⟩,
⟨29424,165598235278,49889481454,0,0,0,0,[250671240, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 250671240, 217614588, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 217614588, 159476139, 102003618, 121259507, 146945235, 153138176, 178812397],[1445339, 2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1445339, 1717625, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1717625, 2413767, 3877224, 3234249, 2622493, 2519338, 2129921]⟩,
⟨50208,115293547729,19285458462,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 105737090, 175893808, 148548132, 175672190],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2697470, 2697470, 3576327, 5727207, 5727207, 5727207, 2950466, 5727207, 5727207, 5727207, 2950466, 6134392, 6302720, 3732872, 2165180, 2595794, 2167858]⟩,
⟨47855,116367209425,20045976816,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 106588340, 176738792, 148799850, 175844399],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2594335, 2594335, 3439995, 5528674, 5528674, 5528674, 2847353, 5528674, 5528674, 5528674, 2847353, 5922600, 6094230, 3703267, 2154972, 2591601, 2165777]⟩,
⟨60285,116978888196,20479155529,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 102900199, 177220176, 147709251, 175098283],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2792256, 2792256, 3371202, 5415570, 5415570, 5415570, 3371202, 5415570, 5415570, 5415570, 3371202, 5801943, 7095106, 3839314, 2149156, 2609767, 2174791]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 111643111302807330 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 111643111302807330 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 111643111302807330 ≤ 114035399085869120 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14603551749,0,200542547],
![0,0,0,0],
![229093487066,69751153816,3419445864,9139694],
![0,0,0,0],
![0,0,0,0],
![0,0,0,984082309],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7181193502,0,238292836],
![0,0,0,0],
![78123558429,515085337848,70292558026,1559482707],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,908251530074,67501952551,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080058572,115326024591,19298761508,447857726]
  | some i => match i.val with
    | 1 => ![448961411439,131106626095,17053921828,402054869]
    | 3 => ![414257554518,131106634980,17053921828,437450629]
    | 4 => ![414257554518,131106634980,17053921828,437450629]
    | 5 => ![1842096389864,117600151340,18230113619,544230279]
    | 7 => ![2031974067436,116470077459,20109216314,430059383]
    | 9 => ![1879652674528,115711148434,23684368512,474833498]
    | 10 => ![2029361336120,116433581030,20083358704,430627332]
    | 12 => ![1706374003294,116807572994,24673263851,541205960]
    | 13 => ![2017217062132,116263900715,19963174603,433266629]
    | 15 => ![2454872423034,115312955320,19289591593,448059650]
    | 16 => ![3309975048347,141148674665,44493935450,332400310]
    | 17 => ![2085973308687,115312955320,19289591274,448059650]
    | 18 => ![2057329738733,116386786779,20050223072,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131084671377,17050089041,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 96323350, 100831526, 147760845, 175818840],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3948536, 3948536, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4117403, 3926783, 2608908, 2166086]⟩,
⟨67524,131084680261,17050089041,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 95974038, 100831526, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4132173, 3926783, 2610628, 2166086]⟩,
⟨67524,131084680261,17050089041,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 95974038, 100831526, 147657552, 175818840],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4132173, 3926783, 2610628, 2166086]⟩,
⟨52162,117580378018,18226147335,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111574116, 70968441, 70968441, 70968441, 116446479, 70968441, 70968441, 70968441, 116446479, 66396854, 53682636, 102138155, 102138155, 149508516, 177085148],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2790228, 2790228, 3529870, 5659556, 5659556, 5659556, 3369041, 5659556, 5659556, 5659556, 3369041, 6062222, 7545977, 3871535, 3871535, 2579797, 2150788]⟩,
⟨53724,116450486652,20104942363,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121258351, 77128249, 77128249, 77128249, 126986184, 77128249, 77128249, 77128249, 126986184, 72159865, 58367065, 104144767, 104225645, 150073671, 177471790],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2539665, 2539665, 3234281, 5193780, 5193780, 5193780, 3073870, 5193780, 5193780, 5193780, 3073870, 5564690, 6919786, 3788250, 3785437, 2570383, 2146117]⟩,
⟨51492,115691680200,23679524296,0,0,0,0,[124820081, 124820081, 124820081, 124820081, 124820081, 124820081, 105814651, 105814651, 141802799, 141802799, 118531142, 88847805, 88847805, 88847805, 118531142, 88847805, 88847805, 88847805, 118531142, 83124480, 54609176, 102611573, 108197273, 149620299, 177161623],[3134533, 3134533, 3134533, 3134533, 3134533, 3134533, 3730174, 3730174, 2735448, 2735448, 3310658, 4481679, 4481679, 4481679, 3310658, 4481679, 4481679, 4481679, 3310658, 4805291, 7413692, 3851518, 3647311, 2577935, 2149864]⟩,
⟨54930,116413996117,20079091644,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121125090, 77043486, 77043486, 77043486, 126841151, 77043486, 77043486, 77043486, 126841151, 72080562, 58302604, 104118468, 104196920, 150065894, 177466470],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2542555, 2542555, 3238013, 5199645, 5199645, 5199645, 3077931, 5199645, 5199645, 5199645, 3077931, 5571004, 6928080, 3789164, 3786436, 2570513, 2146181]⟩,
⟨51440,116787927680,24668252572,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86157319, 50334258, 100867434, 109295834, 149104550, 176808781],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2988195, 2988195, 3622426, 4462949, 4462949, 4462949, 3622426, 4462949, 4462949, 4462949, 3622426, 4624870, 8057780, 3925265, 3609105, 2586526, 2154127]⟩,
⟨59598,116244343207,19958888382,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120505703, 76649516, 76649516, 76649516, 126167050, 76649516, 76649516, 76649516, 126167050, 71711970, 58002996, 103996230, 104063408, 150029748, 177441741],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2555988, 2555988, 3255360, 5226904, 5226904, 5226904, 3096810, 5226904, 5226904, 5226904, 3096810, 5600353, 6966634, 3793416, 3791079, 2571115, 2146480]⟩,
⟨49350,115293551397,19285466126,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 140152176, 74441470, 74441470, 74441470, 140152176, 69646161, 68800294, 103315126, 103315126, 151332392, 178302440],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353184, 3353184, 2531963, 2531963, 3352579, 5383020, 5383020, 5383020, 2771704, 5383020, 5383020, 5383020, 2771704, 5767219, 5844015, 3821769, 3821769, 2549417, 2136082]⟩,
⟨29424,141125098083,44485825092,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 185208804, 185208804, 202924353, 202924353, 197925295, 157062776, 157062776, 157062776, 170456466, 157062776, 157062776, 157062776, 197925295, 146945235, 89896336, 117008507, 131314568, 153877533, 180074143],[2230868, 1838628, 1838628, 1838628, 2230868, 2230868, 2052647, 2052647, 1838628, 1838628, 1899021, 2453966, 2453966, 2453966, 2230868, 2453966, 2453966, 2453966, 1899021, 2622493, 4428708, 3353301, 2965824, 2507022, 2114678]⟩,
⟨50208,115293551397,19285458485,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 129983567, 74441470, 74441470, 74441470, 129983567, 69646161, 59699268, 103315126, 103315126, 150234395, 177581747],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353184, 3353184, 2531963, 2531963, 3352579, 5383020, 5383020, 5383020, 2995060, 5383020, 5383020, 5383020, 2995060, 5767219, 6766047, 3821769, 3821769, 2567706, 2144788]⟩,
⟨47855,116367209425,20045976977,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120954320, 76934865, 76934865, 76934865, 128393623, 76934865, 76934865, 76934865, 128393623, 71978938, 58992609, 104160110, 104160110, 150149140, 177523421],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3390587, 3390587, 2511618, 2511618, 3242796, 5207160, 5207160, 5207160, 3034453, 5207160, 5207160, 5207160, 3034453, 5579096, 6847537, 3787716, 3787716, 2569126, 2145493]⟩,
⟨54277,115306618557,19294587740,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117081552, 74471531, 74471531, 74471531, 122440422, 74471531, 74471531, 74471531, 122440422, 69674285, 56346676, 103320462, 103325313, 149829920, 177305032],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2632721, 2632721, 3351255, 5380626, 5380626, 5380626, 3201177, 5380626, 5380626, 5380626, 3201177, 5764666, 7179768, 3821544, 3821339, 2574443, 2148131]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 111715812503138305 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 111715812503138305 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 111715812503138305 ≤ 114040856947605350 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14603551749,0,200542547],
![0,0,0,0],
![0,43798643767,2063448401,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920494781],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10713266059,0,266782977],
![0,0,0,0],
![214165845203,1452339636412,136944606909,1484894334],
![7912429586448,0,0,0],
![39403514250116,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080044733,115326098345,19298761603,447857726]
  | some i => match i.val with
    | 1 => ![448961425578,131106626095,17053921739,402054442]
    | 3 => ![414257592087,131106634980,17053921739,437450629]
    | 4 => ![414257592087,131106634980,17053921739,437450629]
    | 5 => ![1842096389864,116839538116,18230113817,543762890]
    | 7 => ![2031974067436,116470077459,20109216287,430059383]
    | 9 => ![1826118709794,116004188067,24466786931,495339014]
    | 10 => ![2029361336120,116433581030,20083358760,430627332]
    | 12 => ![1706374003294,116807525624,24673263753,541205532]
    | 13 => ![2017217062132,116263900715,19963174733,433266629]
    | 15 => ![2486602436814,116839538116,18230113511,543762890]
    | 16 => ![3446614237512,146554644810,42763484444,332400310]
    | 17 => ![2048253018957,115312951651,19289591423,448059213]
    | 18 => ![2026502695427,116387214922,20050223270,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131084671377,17050088952,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 94698049, 173368745, 145283841, 173368310],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 4186125, 2195685, 2658986, 2195690]⟩,
⟨67524,131084680261,17050088952,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4203773, 2195685, 2661255, 2195690]⟩,
⟨67524,131084680261,17050088952,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4203773, 2195685, 2661255, 2195690]⟩,
⟨52162,116819887639,18226147533,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66523419, 66523419, 66523419, 103729988, 66523419, 66523419, 66523419, 103729988, 62238165, 51386991, 100608249, 174675374, 147031512, 174634618],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6050732, 6050732, 6050732, 3804228, 6050732, 6050732, 6050732, 3804228, 6479312, 7891869, 3936224, 2179900, 2621056, 2180392]⟩,
⟨53724,116450486652,20104942336,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72683227, 72683227, 72683227, 114269693, 72683227, 72683227, 72683227, 114269693, 68001176, 56071420, 102519466, 176762864, 147596667, 175021260],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5523018, 5523018, 5523018, 3436123, 5523018, 5523018, 5523018, 3436123, 5916567, 7215188, 3855412, 2154681, 2611642, 2175721]⟩,
⟨51492,115984672505,24461816349,0,0,0,0,[121265112, 121265112, 121265112, 121265112, 121265112, 121265112, 102843098, 102843098, 123034663, 123034663, 102843098, 86967597, 86967597, 86967597, 102843098, 86967597, 86967597, 86967597, 102843098, 81365387, 50992808, 100447425, 181603678, 146983956, 174602083],[3234092, 3234092, 3234092, 3234092, 3234092, 3234092, 3841728, 3841728, 3184535, 3184535, 3841728, 4576667, 4576667, 4576667, 3841728, 4576667, 4576667, 4576667, 3841728, 4909938, 7953992, 3943024, 2096200, 2621848, 2180785]⟩,
⟨54930,116413996117,20079091700,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72598464, 72598464, 72598464, 114124660, 72598464, 72598464, 72598464, 114124660, 67921874, 56006959, 102493166, 170456466, 147588890, 175015940],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5529767, 5529767, 5529767, 3441167, 5529767, 5529767, 5529767, 3441167, 5923767, 7223483, 3856524, 2230868, 2611772, 2175786]⟩,
⟨51440,116787880317,24668252474,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87644440, 87644440, 87644440, 96196324, 87644440, 87644440, 87644440, 96196324, 81998630, 48038613, 99242133, 181833053, 146627546, 174358251],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4542473, 4542473, 4542473, 4122774, 4542473, 4542473, 4542473, 4122774, 4872267, 8452179, 3993988, 2093429, 2629471, 2183731]⟩,
⟨59598,116244343207,19958888512,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72204494, 72204494, 72204494, 113450558, 72204494, 72204494, 72204494, 113450558, 67553281, 55707351, 102370928, 176600627, 147552744, 174991211],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5561136, 5561136, 5561136, 3464611, 5561136, 5561136, 5561136, 3464611, 5957231, 7262036, 3861693, 2156641, 2612374, 2176084]⟩,
⟨49350,116819887639,18226159158,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136172112, 136172112, 104585782, 66523419, 66523419, 66523419, 125244702, 66523419, 66523419, 66523419, 125244702, 62238165, 67287453, 107095535, 170456466, 148949830, 174674938],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 2859127, 2859127, 3772912, 6050732, 6050732, 6050732, 3122641, 6050732, 6050732, 6050732, 3122641, 6479312, 5981365, 3685627, 2230868, 2589103, 2179905]⟩,
⟨29424,146530195123,42755653567,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 192793347, 192793347, 202924353, 230645176, 170456466, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 192793347, 137479435, 90971683, 116758548, 170456466, 151807224, 177901847],[1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1961019, 1961019, 1838628, 1610293, 2230868, 2622493, 2622493, 2622493, 2230868, 2622493, 2622493, 2622493, 1961019, 2830411, 4374381, 3360301, 2230868, 2541507, 2140921]⟩,
⟨50208,115293547729,19285458634,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110045958, 69996448, 69996448, 69996448, 115173298, 69996448, 69996448, 69996448, 115173298, 65487472, 56473032, 102683321, 175852345, 147645120, 175054408],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2823684, 2823684, 3583017, 5736949, 5736949, 5736949, 3404697, 5736949, 5736949, 5736949, 3404697, 6145650, 7163509, 3848484, 2165681, 2610835, 2175321]⟩,
⟨47855,116367637498,20045977175,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113965986, 113965986, 136341348, 136341348, 113965986, 72489843, 72489843, 72489843, 113965986, 72489843, 72489843, 72489843, 113965986, 67820250, 55936435, 102464393, 176697329, 147580382, 174459541],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3446685, 3446685, 2855410, 2855410, 3446685, 5538416, 5538416, 5538416, 3446685, 5538416, 5538416, 5538416, 3446685, 5932993, 7232558, 3857741, 2155473, 2611914, 2182507]⟩,
⟨54277,115306692300,19294587835,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70026509, 70026509, 70026509, 109723931, 70026509, 70026509, 70026509, 109723931, 65515597, 54051031, 101695160, 175862532, 147352916, 174854502],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2966881, 2966881, 3594216, 5734556, 5734556, 5734556, 3594216, 5734556, 5734556, 5734556, 3594216, 6142762, 7493380, 3890266, 2165558, 2615703, 2177736]⟩]  -- adjusted tangent
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 109587716760575599 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 109587716760575599 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 109587716760575599 ≤ 111912761205042644 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42831884014,0,221432255],
![0,0,0,0],
![375384530197,63019335734,4491405118,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1012398017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![78123558429,516383600015,69319631253,1532041025],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907732123280,67637065280,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707996,108306396042,31514293637,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,132141405468,16819776565,402054099]
    | 3 => ![414257554518,122050107979,19103189803,437450698]
    | 4 => ![414257554518,132141405468,16819776565,437450698]
    | 5 => ![1065815812505,96834231086,16819776565,568661411]
    | 7 => ![1158822203273,96841355076,16825629900,519071553]
    | 9 => ![1046388546821,94976748844,17793027685,579053928]
    | 10 => ![1158419071356,96834231086,16819776565,519274992]
    | 12 => ![1003619499435,95669947045,17359052217,604980533]
    | 13 => ![1179812604876,97218071984,21035877545,511031207]
    | 15 => ![3804942453122,96834231086,16819776611,519274992]
    | 16 => ![3245816307374,128671219563,47211922717,332400310]
    | 17 => ![2975003064177,96834231086,16819776611,519274992]
    | 18 => ![2712165795263,128671203531,44023293465,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981594,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 143000495, 143000495, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 65359085, 39196622, 96323350, 100681430, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2709140, 2709140, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6158834, 10403645, 4117403, 3933130, 2608908, 2166086]⟩,
⟨67524,122029615956,19099026044,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 103218068, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2691577, 2691577, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4132173, 3825873, 2610628, 2166086]⟩,
⟨67524,132119283626,16815981594,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143000495, 143000495, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 65359085, 38340451, 95974038, 100681430, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2709140, 2709140, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6158834, 10642971, 4132173, 3933130, 2610628, 2166086]⟩,
⟨52162,96817811613,16816038061,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 99750621, 100681430, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2709140, 2709140, 3845497, 5747876, 5747876, 5747876, 3845497, 5747876, 5747876, 5747876, 3845497, 6158834, 8533290, 3972487, 3933130, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886273,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 100686778, 100687932, 149051129, 175825342],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2708278, 2708278, 3657073, 5746348, 5746348, 5746348, 3657073, 5746348, 5746348, 5746348, 3657073, 6156990, 8131341, 3932904, 3932855, 2587415, 2166007]⟩,
⟨51492,94960629369,17789134964,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 99555074, 101762612, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2579420, 2579420, 3891093, 5493846, 5493846, 5493846, 3891093, 5493846, 5493846, 5493846, 3891093, 5885447, 8624091, 3980756, 3887414, 2592990, 2157334]⟩,
⟨54930,96817811613,16816036597,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 100681430, 100681430, 149049929, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2709140, 2709140, 3657852, 5747876, 5747876, 5747876, 3657852, 5747876, 5747876, 5747876, 3657852, 6158834, 8133063, 3933130, 3933130, 2587435, 2166086]⟩,
⟨51440,95653715613,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 99124583, 101280510, 148589181, 176417920],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2629657, 2629657, 3991474, 5607119, 5607119, 5607119, 3991474, 5607119, 5607119, 5607119, 3991474, 6006284, 8823987, 3998958, 3907799, 2595110, 2158848]⟩,
⟨59598,97201590519,21031418074,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 100898057, 105365086, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2220786, 2220786, 3616552, 4772253, 4772253, 4772253, 3616552, 4772253, 4772253, 4772253, 3616552, 5113438, 8045950, 3923970, 3745809, 2586375, 2154052]⟩,
⟨49350,96817811613,16816050038,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 115173298, 100681430, 100681430, 156927082, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 3404697, 3933130, 3933130, 2456226, 2166086]⟩,
⟨29424,128649658182,47203373383,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 169486441, 169486441, 169486441, 202924353, 169486441, 169486441, 169486441, 202924353, 158568602, 101379221, 121693450, 134443988, 155262890, 181021914],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2247026, 2247026, 2247026, 1838628, 2247026, 2247026, 2247026, 1838628, 2428883, 3903625, 3222096, 2897086, 2483947, 2103228]⟩,
⟨50208,96817811613,16816042715,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 4186125, 3933130, 3933130, 2497373, 2166086]⟩,
⟨47855,128649642152,44015175541,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 173302558, 173302558, 202924353, 202924353, 194139353, 159033928, 159033928, 159033928, 194139353, 159033928, 159033928, 159033928, 194139353, 148789412, 88213654, 116321983, 130901748, 153674525, 179935258],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2196485, 2196485, 1838628, 1838628, 1944758, 2421133, 2421133, 2421133, 1944758, 2421133, 2421133, 2421133, 1944758, 2591775, 4513717, 3372527, 2974892, 2510404, 2116356]⟩,
⟨75098,108288123730,31508042140,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 59799114, 104729034, 117005532, 150246441, 177589988],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1838628, 1838628, 2990125, 3700663, 3700663, 3700663, 2990125, 3700663, 3700663, 3700663, 2990125, 3700663, 6754533, 3767930, 3353384, 2567505, 2144689]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 116886703896064239 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 116886703896064239 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 116886703896064239 ≤ 119405250709922003 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,56396613860,0,1201221089],
![0,0,0,0],
![448408447382,58932795307,3442650626,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7592670898,0,254677825],
![0,0,0,0],
![78123558429,515055100868,67568137191,1606085284],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907543916413,69831827565,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890563418,93738854280,27955317457,452921324]
  | some i => match i.val with
    | 1 => ![448961411439,129465524527,17425262798,402054099]
    | 3 => ![414257554518,119572992565,19663700563,437450629]
    | 4 => ![414257554518,128287693077,17691777250,437450629]
    | 5 => ![763108730003,88669709740,17425262798,620698179]
    | 7 => ![854427886355,89204006228,17868531426,551884552]
    | 9 => ![749842119771,88669709740,17425262798,632562499]
    | 10 => ![822623187003,86878623857,18414126551,573931944]
    | 12 => ![725617605748,88669709740,17425262798,655306358]
    | 13 => ![850192953801,87217366541,23149551490,554621258]
    | 15 => ![2497267404717,87356002797,17868531426,551884552]
    | 16 => ![3123384626075,124541641641,48556591820,332400310]
    | 17 => ![2072563064539,87356002797,17868531426,551884552]
    | 18 => ![1702158782882,118886131312,33773238414,296871283]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129443834859,17421370037,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 140026127, 140026127, 83853751, 68406160, 68406160, 68406160, 83853751, 68406160, 68406160, 68406160, 83853751, 63999628, 39196622, 96323350, 98243274, 147760845, 175818840],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 2774473, 2774473, 4761907, 5879798, 5879798, 5879798, 4761907, 5879798, 5879798, 5879798, 4761907, 6298432, 10403645, 4117403, 4036223, 2608908, 2166086]⟩,
⟨67524,119552900614,19659446278,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 155046309, 155046309, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 100729949, 147657552, 175818840],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2487554, 2487554, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4132173, 3931078, 2610628, 2166086]⟩,
⟨67524,128266193638,17687841445,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 141814471, 141814471, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64817000, 38340451, 95974038, 98539344, 147657552, 175818840],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2735191, 2735191, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6214499, 10642971, 4132173, 4023704, 2610628, 2166086]⟩,
⟨52162,88654608899,17421426504,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 140026127, 140026127, 96800668, 68406160, 68406160, 68406160, 96800668, 68406160, 68406160, 68406160, 96800668, 63999628, 44950949, 98243274, 98243274, 148455078, 175818840],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 2774473, 2774473, 4097220, 5879798, 5879798, 5879798, 4097220, 5879798, 5879798, 5879798, 4097220, 6298432, 9049392, 4036223, 4036223, 2597344, 2166086]⟩,
⟨53724,89188819093,17864619362,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 76979401, 76979401, 143000510, 143000510, 101869598, 69859219, 69859219, 69859219, 101869598, 69859219, 69859219, 69859219, 101869598, 65359085, 47203862, 98735700, 98735700, 148726882, 176311266],[3703911, 3703911, 3703911, 3703911, 3703911, 3703911, 5204079, 5204079, 2709140, 2709140, 3882891, 5747876, 5747876, 5747876, 3882891, 5747876, 5747876, 5747876, 3882891, 6158834, 8607756, 4015401, 4015401, 2592816, 2160137]⟩,
⟨51492,88654608899,17421429474,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 140026127, 140026127, 96064267, 68406160, 68406160, 68406160, 96064267, 68406160, 68406160, 68406160, 96064267, 63999628, 44623651, 98243274, 98243274, 148415591, 175818840],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 2774473, 2774473, 4128357, 5879798, 5879798, 5879798, 4128357, 5879798, 5879798, 5879798, 4128357, 6298432, 9116970, 4036223, 4036223, 2598002, 2166086]⟩,
⟨54930,86863812289,18410129084,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 146661520, 146661520, 100104182, 71647713, 71647713, 71647713, 100104182, 71647713, 71647713, 71647713, 100104182, 67032369, 46419213, 99270121, 99341800, 148632218, 176485642],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2628725, 2628725, 3957538, 5605469, 5605469, 5605469, 3957538, 5605469, 5605469, 5605469, 3957538, 6004524, 8756407, 3992804, 3989774, 2594393, 2158030]⟩,
⟨51440,88654608899,17421422126,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 140026127, 140026127, 94719616, 68406160, 68406160, 68406160, 94719616, 68406160, 68406160, 68406160, 94719616, 63999628, 44026014, 98243274, 98243274, 148343489, 175818840],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 2774473, 2774473, 4185213, 5879798, 5879798, 5879798, 4185213, 5879798, 5879798, 5879798, 4185213, 6298432, 9240365, 4036223, 4036223, 2599203, 2166086]⟩,
⟨59598,87202500264,23144750646,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 178436785, 178436785, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 81555419, 47099379, 99547624, 104602372, 148714276, 176541782],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2134459, 2134459, 3892831, 4797445, 4797445, 4797445, 3892831, 4797445, 4797445, 4797445, 3892831, 4898633, 8627550, 3981071, 3772335, 2593026, 2157352]⟩,
⟨49350,87341114129,17864635471,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 110278255, 110278255, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 87733981, 98735700, 98735700, 153616655, 176311266],[3703911, 3703911, 3703911, 3703911, 3703911, 3703911, 3574938, 3574938, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 4537950, 4015401, 4015401, 2511368, 2160137]⟩,
⟨29424,124520747217,48547825313,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103180778, 122428473, 132826989, 155480240, 181170610],[1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3827450, 3201511, 2932603, 2480326, 2101432]⟩,
⟨50208,87341114129,17864628148,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 110278255, 110278255, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 77256199, 98735700, 98735700, 152352558, 176311266],[3703911, 3703911, 3703911, 3703911, 3703911, 3703911, 3574938, 3574938, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 5184927, 4015401, 4015401, 2532424, 2160137]⟩,
⟨47855,118866150295,33766775950,0,0,0,0,[190194277, 190194277, 190194277, 190194277, 190194277, 190194277, 124035135, 124035135, 202924353, 202924353, 148925332, 121995774, 121995774, 121995774, 148925332, 121995774, 121995774, 121995774, 148925332, 114137150, 68118038, 108123102, 116404199, 151250081, 178276613],[1992418, 1992418, 1992418, 1992418, 1992418, 1992418, 3156516, 3156516, 1838628, 1838628, 2589511, 3213629, 3213629, 3213629, 2589511, 3213629, 3213629, 3213629, 2589511, 3440732, 5905957, 3649890, 3370225, 2550788, 2136394]⟩,
⟨66114,93722934734,27949687928,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 101336244, 109941085, 149243179, 176903622],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4598063, 4598063, 1838628, 1838628, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 4355956, 4355956, 3532512, 4355956, 7876687, 3905442, 3586664, 2584217, 2152981]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 108023534552419457 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 108023534552419457 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 108023534552419457 ≤ 110441529742786011 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42457956278,0,390235800],
![0,0,0,0],
![0,36380253644,3179944268,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962638067],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![360456888335,1454112203402,136062256252,1623556357],
![7478926910633,0,0,0],
![39837016925931,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416734895,108306396042,31514293485,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,132141405468,16819776608,402054234]
    | 3 => ![414257554518,122050107979,19103189803,437450784]
    | 4 => ![414257554518,132141405468,16819776584,437450784]
    | 5 => ![1065815785806,96834304840,16819776608,566135063]
    | 7 => ![1158822231552,96841355076,16825630185,519071532]
    | 9 => ![1046388546821,95407915581,17793027746,578059888]
    | 10 => ![1158419072896,96834304840,16819776608,519274933]
    | 12 => ![1003619468656,96043869140,17359052217,604312031]
    | 13 => ![1179812610457,97218071984,21035877393,511031186]
    | 15 => ![3068054252886,96834304840,16819776608,519274933]
    | 16 => ![3442539074797,145158216711,48819293053,273956488]
    | 17 => ![3442539074797,96834304840,16819776608,519274933]
    | 18 => ![2752737052972,131018367290,43492741790,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981637,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 65560191, 65560191, 65560191, 63016956, 65560191, 65560191, 65560191, 63016956, 53236692, 36900977, 90334620, 173368745, 145283841, 173368310],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6138183, 6138183, 6138183, 6399340, 6138183, 6138183, 6138183, 6399340, 7609646, 11065507, 4406566, 2195685, 2658986, 2195690]⟩,
⟨67524,122029615956,19099026044,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 89985308, 175905383, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 4424213, 2165040, 2661255, 2195690]⟩,
⟨67524,132119283626,16815981613,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 61336986, 36044806, 89985308, 173368745, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6577190, 11332644, 4424213, 2195685, 2661255, 2195690]⟩,
⟨52162,96817885356,16816038104,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93761891, 173368745, 146297299, 173368310],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4233420, 2195685, 2636725, 2195690]⟩,
⟨53724,96824934454,16821886558,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239712, 134239712, 87079766, 65579378, 65579378, 65579378, 87079766, 65579378, 65579378, 65579378, 87079766, 61354937, 47595822, 94698049, 173375248, 146574125, 173374812],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2901573, 2901573, 4571001, 6136441, 6136441, 6136441, 4571001, 6136441, 6136441, 6136441, 4571001, 6575120, 8533499, 4186125, 2195607, 2630645, 2195612]⟩,
⟨51492,95391726469,17789135025,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140731067, 140731067, 80838806, 68750564, 68750564, 68750564, 80838806, 68750564, 68750564, 68750564, 80838806, 64321845, 44821994, 93566345, 174449927, 146239475, 174092759],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2758989, 2758989, 4941263, 5848530, 5848530, 5848530, 4941263, 5848530, 5848530, 5848530, 4941263, 6265345, 9076017, 4243299, 2182623, 2637995, 2186938]⟩,
⟨54930,96817885356,16816036640,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134200436, 134200436, 87057389, 65560191, 65560191, 65560191, 87057389, 65560191, 65560191, 65560191, 87057389, 61336986, 47585877, 94693991, 173368745, 146572925, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2902435, 2902435, 4572131, 6138183, 6138183, 6138183, 4572131, 6138183, 6138183, 6138183, 4572131, 6577190, 8535383, 4186330, 2195685, 2630671, 2195690]⟩,
⟨51440,96027577317,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327967, 67327967, 67327967, 78464793, 67327967, 67327967, 67327967, 78464793, 62990887, 43766851, 93135853, 173967825, 146112177, 173967390],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5977687, 5977687, 5977687, 5101304, 5977687, 5977687, 5977687, 5101304, 6402017, 9296809, 4265047, 2188448, 2640792, 2188453]⟩,
⟨59598,97201590519,21031417922,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380814, 79380814, 79380814, 88244898, 79380814, 79380814, 79380814, 88244898, 74267323, 48113672, 94909328, 178052401, 146636601, 174364446],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2490181, 2490181, 4512138, 5037924, 5037924, 5037924, 4512138, 5037924, 5037924, 5037924, 4512138, 5396886, 8439182, 4177192, 2139103, 2629272, 2183656]⟩,
⟨49350,96817885356,16816050035,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 113915453, 173368745, 152256793, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4186125, 3448443, 2195685, 2534019, 2195690]⟩,
⟨29424,145133992557,48810484117,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 117684838, 202924353, 153371415, 178971964],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3334360, 1838628, 2515453, 2127993]⟩,
⟨50208,96817885356,16816042712,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 103936881, 117684838, 173368745, 153371415, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 3795480, 3334360, 2195685, 2515453, 2195690]⟩,
⟨47855,130996426827,43484709554,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175554574, 175554574, 202924353, 202924353, 175554574, 152995721, 152995721, 152995721, 170456466, 152995721, 152995721, 152995721, 175554574, 143140166, 86918930, 110741623, 202999675, 151318278, 177567342],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2169278, 2169278, 1838628, 1838628, 2169278, 2521711, 2521711, 2521711, 2230868, 2521711, 2521711, 2521711, 2169278, 2706072, 4579563, 3558823, 1838007, 2549652, 2144962]⟩,
⟨75098,108288123730,31508041988,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113729671, 113729671, 113729671, 109371421, 113729671, 113729671, 113729671, 109371421, 106403524, 57503469, 98740305, 189692847, 147769437, 175139458],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1970964, 1970964, 3606476, 3454904, 3454904, 3454904, 3606476, 3454904, 3454904, 3454904, 3606476, 3709694, 7030913, 4015207, 1998476, 2608765, 2174293]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 114672693402141110 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 114672693402141110 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 114672693402141110 ≤ 117191240215998874 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42982616672,0,221432255],
![0,0,0,0],
![787258311005,84006132810,5986929434,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893341790],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530845,0,237517303],
![0,0,0,0],
![0,490038392943,72992450227,1466558036],
![8263367446900,0,0,0],
![39457985390330,0,0,0],
![0,911915902731,62468721989,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416710084,108306396042,31514293277,378136611]
  | some i => match i.val with
    | 1 => ![448961398827,132141405468,16819776943,402054099]
    | 3 => ![414257559751,122050107977,19103190177,437450698]
    | 4 => ![414257559751,132141405468,16819776943,437450698]
    | 5 => ![1065815812505,96834231086,16819776943,568661411]
    | 7 => ![1158822205361,96841355076,16825629930,519071309]
    | 9 => ![1046388546821,94976734510,17793027871,579053928]
    | 10 => ![1158419078149,96834231086,16819776943,519274948]
    | 12 => ![1003619499435,95519209977,17359052217,604980533]
    | 13 => ![1179812611669,97218071984,21035877274,509535595]
    | 15 => ![2641252698059,96834231086,16819776943,519274948]
    | 16 => ![3326884210358,128671203531,46012317814,332400310]
    | 17 => ![2641252698059,96834231086,16819776943,519274948]
    | 18 => ![2862517424843,128671203531,40674969298,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981972,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 153035641, 153035641, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 106422930, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2521046, 2521046, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5740991, 8564820, 3855119, 3709019, 2608908, 2166086]⟩,
⟨67524,122029615954,19099026418,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 168357616, 168357616, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 108959568, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2265828, 2265828, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 3869889, 3620800, 2610628, 2166086]⟩,
⟨67524,132119283626,16815981972,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 153035641, 153035641, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 106422930, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2521046, 2521046, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5740991, 8727021, 3869889, 3709019, 2610628, 2166086]⟩,
⟨52162,96817811613,16816038439,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 105953667, 106422930, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 3725339, 3709019, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886303,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153074917, 153074917, 117567808, 74780807, 74780807, 74780807, 130778797, 74780807, 74780807, 74780807, 130778797, 69963639, 58125343, 106429432, 106429432, 149051129, 175825342],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2520391, 2520391, 3337637, 5356201, 5356201, 5356201, 2977592, 5356201, 5356201, 5356201, 2977592, 5739562, 6950890, 3708793, 3708793, 2587415, 2166007]⟩,
⟨51492,94960615038,17789135150,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159566272, 159566272, 122553436, 77951994, 77951994, 77951994, 124537837, 77951994, 77951994, 77951994, 124537837, 72930546, 55351515, 105758120, 107504112, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2412265, 2412265, 3198012, 5136785, 5136785, 5136785, 3142437, 5136785, 5136785, 5136785, 3142437, 5503325, 7307825, 3732140, 3671418, 2592990, 2157334]⟩,
⟨54930,96817811613,16816036975,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 130756420, 74761620, 74761620, 74761620, 130756420, 69945687, 58115398, 106422930, 106422930, 149049929, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2978084, 5357528, 5357528, 5357528, 2978084, 5740991, 6952170, 3709019, 3709019, 2587435, 2166086]⟩,
⟨51440,95503002890,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156654244, 156654244, 120316879, 76529396, 76529396, 76529396, 122163824, 76529396, 76529396, 76529396, 122163824, 71599589, 54296372, 105327629, 107022009, 148589181, 176417920],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2460771, 2460771, 3260648, 5235215, 5235215, 5235215, 3208923, 5235215, 5235215, 5235215, 3208923, 5609301, 7458352, 3747112, 3688184, 2595110, 2158848]⟩,
⟨59598,97201590519,21031417803,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181326178, 170456466, 131943929, 88582243, 88582243, 88582243, 131943929, 88582243, 88582243, 88582243, 131943929, 82876025, 58643193, 107101103, 111106585, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2099552, 2230868, 2952000, 4495096, 4495096, 4495096, 2952000, 4495096, 4495096, 4495096, 2952000, 4820071, 6887830, 3685434, 3546130, 2586375, 2154052]⟩,
⟨49350,96817811613,16816050370,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 106422930, 106422930, 153463458, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 3709019, 3709019, 2513920, 2166086]⟩,
⟨29424,128649642152,46003962225,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 128712487, 138852850, 155504182, 181186990],[1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 3528514, 3025523, 2800244, 2479927, 2101234]⟩,
⟨50208,96817811613,16816043047,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 106422930, 106422930, 153463458, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 3709019, 3709019, 2513920, 2166086]⟩,
⟨47855,128649642152,40667392153,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 181648252, 202924353, 202924353, 202924353, 152960327, 152960327, 152960327, 202924353, 152960327, 152960327, 152960327, 202924353, 143107055, 100156819, 124038395, 132923603, 154122034, 180241414],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2095662, 1838628, 1838628, 1838628, 2522300, 2522300, 2522300, 1838628, 2522300, 2522300, 2522300, 1838628, 2706800, 3955312, 3156424, 2930481, 2502950, 2112657]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 110932080, 122747031, 150246441, 177589988],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1838628, 1838628, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 3797016, 3797016, 2520466, 3797016, 5913678, 3552199, 3192590, 2567505, 2144689]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 118163198160878700 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 118163198160878700 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 118163198160878700 ≤ 120681744974736464 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![546998270584,80766267688,4491405118,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,940011379],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![204768357123,516383600015,69319631253,1532041025],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907732123280,67637065280,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416707162,108306396042,31514293637,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,132141405469,16819776530,402054099]
    | 3 => ![414257554518,122050107979,19103189803,437450760]
    | 4 => ![414257554518,132141405469,16819776530,437450760]
    | 5 => ![1065815812505,96834231086,16819776569,566135063]
    | 7 => ![1158822202935,96841355076,16825629900,519071553]
    | 9 => ![1046388546821,94976748844,17793027685,578059888]
    | 10 => ![1158419076215,96834231086,16819776569,519274992]
    | 12 => ![1003619499435,96183991249,17359052217,604312031]
    | 13 => ![1179812605040,97218071984,21035877545,511031207]
    | 15 => ![2975003064177,96834231086,16819776569,519274992]
    | 16 => ![3090017642661,129375406118,47507837237,332400310]
    | 17 => ![2975003064177,96834231086,16819776569,519274992]
    | 18 => ![2769515321834,128671203531,43062084739,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283627,16815981559,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 96323350, 100681430, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2888333, 2888333, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4117403, 3933130, 2608908, 2166086]⟩,
⟨67524,122029615956,19099026044,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 103218068, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4132173, 3825873, 2610628, 2166086]⟩,
⟨67524,132119283627,16815981559,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 100681430, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4132173, 3933130, 2610628, 2166086]⟩,
⟨52162,96817811613,16816038065,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 99750621, 100681430, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3301447, 5747876, 5747876, 5747876, 3301447, 6158834, 8533290, 3972487, 3933130, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886273,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 100686778, 100687932, 149051129, 175825342],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2708278, 2708278, 3589469, 5746348, 5746348, 5746348, 3121921, 5746348, 5746348, 5746348, 3121921, 6156990, 8131341, 3932904, 3932855, 2587415, 2166007]⟩,
⟨51492,94960629369,17789134964,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 99555074, 101762612, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2579420, 2579420, 3416078, 5493846, 5493846, 5493846, 3338946, 5493846, 5493846, 5493846, 3338946, 5885447, 8624091, 3980756, 3887414, 2592990, 2157334]⟩,
⟨54930,96817811613,16816036601,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 100681430, 100681430, 149049929, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3122699, 5747876, 5747876, 5747876, 3122699, 6158834, 8133063, 3933130, 3933130, 2587435, 2166086]⟩,
⟨51440,96167676796,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 99124583, 101280510, 148589181, 176417920],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2629657, 2629657, 3493862, 5607119, 5607119, 5607119, 3425565, 5607119, 5607119, 5607119, 3425565, 6006284, 8823987, 3998958, 3907799, 2595110, 2158848]⟩,
⟨59598,97201590519,21031418074,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 100898057, 105365086, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2220786, 2220786, 3081404, 4777105, 4777105, 4777105, 3081404, 4777105, 4777105, 4777105, 3081404, 5113438, 8045950, 3923970, 3745809, 2586375, 2154052]⟩,
⟨49350,96817811613,16816049996,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4186125, 3933130, 3933130, 2497373, 2166086]⟩,
⟨29424,129353731005,47499240112,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 97535551, 120125257, 134772719, 154799169, 180704666],[1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 4066147, 3266014, 2889865, 2491671, 2107061]⟩,
⟨50208,96817811613,16816042673,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 4186125, 3933130, 3933130, 2497373, 2166086]⟩,
⟨47855,128649642152,43054122058,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 170456466, 202924353, 202924353, 170456466, 155883030, 155883030, 155883030, 202924353, 155883030, 155883030, 155883030, 202924353, 145841485, 89628511, 116899236, 129833944, 153845221, 180052037],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1891060, 2230868, 1838628, 1838628, 2230868, 2473617, 2473617, 2473617, 1838628, 2473617, 2473617, 2473617, 1838628, 2646737, 4442238, 3356361, 2998346, 2507561, 2114945]⟩,
⟨75098,108288123730,31508042140,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 170456466, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 104729034, 117005532, 150246441, 177589988],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3402587, 3402587, 1838628, 2230868, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 3923694, 3923694, 2522475, 3923694, 6754533, 3767930, 3353384, 2567505, 2144689]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 116210085314901742 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 116210085314901742 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 116210085314901742 ≤ 118728632128759506 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255671003310,32257019831,0,299684888],
![0,0,0,0],
![221516388539,53221209829,2561978531,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1072823985],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11556574114,0,280122296],
![0,0,0,0],
![496008995722,1450710569642,137236860630,1661967811],
![7407079291550,0,0,0],
![39908864545014,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890542248,93738854280,27955317482,452921212]
  | some i => match i.val with
    | 1 => ![448961411439,134601409619,16263137889,402054099]
    | 3 => ![414257559585,124327382014,18587898602,437450647]
    | 4 => ![414257559585,133607276692,16488085803,437450647]
    | 5 => ![763108762300,93027838424,16263137991,629754043]
    | 7 => ![833318381983,94117714926,16795983469,565527844]
    | 9 => ![749842133345,93027838424,16263137991,639642874]
    | 10 => ![822623077736,91196757535,17439706238,573931950]
    | 12 => ![725617692875,94234612181,16263137991,664199830]
    | 13 => ![850192850270,91046004850,22340420503,554621258]
    | 15 => ![2472466967698,90194110285,17437742345,499639925]
    | 16 => ![3062088192103,124541650311,44172222864,273956488]
    | 17 => ![2043134047345,90194110285,17437742345,499639925]
    | 18 => ![1636398227977,124541641641,35461137032,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134578890468,16259432819,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89611437, 173368745, 145283841, 173368310],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7552461, 7552461, 3138105, 3138105, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4443101, 2195685, 2658986, 2195690]⟩,
⟨67524,124306522195,18583818067,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89262125, 175951316, 145180548, 173368310],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4460748, 2164485, 2661255, 2195690]⟩,
⟨67524,133584918101,16484344402,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89262125, 173618639, 145180548, 173368310],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7914198, 7914198, 3259327, 3259327, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4460748, 2192666, 2661255, 2195690]⟩,
⟨52162,93012033712,16259489388,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126318716, 126318716, 85485842, 61709769, 61709769, 61709769, 85485842, 61709769, 61709769, 61709769, 85485842, 57734598, 42835987, 92032883, 173368745, 145999873, 173368310],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719300, 5719300, 3092563, 3092563, 4664816, 6534201, 6534201, 6534201, 4664816, 6534201, 6534201, 6534201, 4664816, 7001171, 9505535, 4320769, 2195685, 2643258, 2195690]⟩,
⟨53724,94101734191,16792244630,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 75057209, 75057209, 129894171, 129894171, 90324947, 63456467, 63456467, 63456467, 90324947, 63456467, 63456467, 63456467, 90324947, 59368778, 44568111, 92739579, 173960682, 146208846, 173960246],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 5337076, 5337076, 2997023, 2997023, 4407054, 6354208, 6354208, 6354208, 4407054, 6354208, 6354208, 6354208, 4407054, 6804158, 9128437, 4285067, 2188534, 2638668, 2188539]⟩,
⟨51492,93012033712,16259492358,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126318716, 126318716, 84571458, 61709769, 61709769, 61709769, 84571458, 61709769, 61709769, 61709769, 84571458, 57734598, 42508690, 91899348, 173368745, 145960386, 173368310],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5798309, 5798309, 3092563, 3092563, 4719211, 6534201, 6534201, 6534201, 4719211, 6534201, 6534201, 6534201, 4719211, 7001171, 9578924, 4327516, 2195685, 2644126, 2195690]⟩,
⟨54930,91181248557,17435866147,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 134213629, 134213629, 89587792, 65566628, 65566628, 65566628, 89587792, 65566628, 65566628, 65566628, 89587792, 61343009, 44304252, 92631926, 174675792, 146177012, 174050025],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5392687, 5392687, 2902146, 2902146, 4444295, 6137598, 6137598, 6137598, 4444295, 6137598, 6137598, 6137598, 4444295, 6576495, 9182917, 4290506, 2179895, 2639367, 2187455]⟩,
⟨51440,94218612567,16259485010,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126318716, 126318716, 82901814, 61709769, 61709769, 61709769, 82901814, 61709769, 61709769, 61709769, 82901814, 57734598, 41911053, 91655516, 173368745, 145888284, 173368310],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5949895, 5949895, 3092563, 3092563, 4818537, 6534201, 6534201, 6534201, 4818537, 6534201, 6534201, 6534201, 4818537, 7001171, 9718129, 4339834, 2195685, 2645709, 2195690]⟩,
⟨59598,91030520219,22335750339,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 92909429, 180119983, 146259071, 174106165],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5256604, 5256604, 2312437, 2312437, 4348297, 5114230, 5114230, 5114230, 4348297, 5114230, 5114230, 5114230, 4348297, 5350695, 9042481, 4276486, 2114124, 2637565, 2186776]⟩,
⟨49350,90178763241,17433915965,0,0,0,0,[117009271, 117009271, 117009271, 117009271, 117009271, 117009271, 107619598, 107619598, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85007176, 109238456, 174673610, 151087633, 174673175],[3353279, 3353279, 3353279, 3353279, 3353279, 3353279, 3667401, 3667401, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 4693291, 3611100, 2179921, 2553494, 2179926]⟩,
⟨29424,124520755885,44164164465,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 153197372, 153197372, 153197372, 202924353, 153197372, 153197372, 153197372, 202924353, 143328827, 99553587, 115173298, 202924353, 152842591, 178610177],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2518352, 2518352, 2518352, 1838628, 2518352, 2518352, 2518352, 1838628, 2701928, 3980819, 3404697, 1838628, 2524261, 2132364]⟩,
⟨50208,90178763241,17433908643,0,0,0,0,[117009271, 117009271, 117009271, 117009271, 117009271, 117009271, 107619598, 107619598, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 74415201, 104916999, 174673610, 149809760, 174673175],[3353279, 3353279, 3353279, 3353279, 3353279, 3353279, 3667401, 3667401, 2902435, 2902435, 3832073, 6138183, 6138183, 6138183, 3173428, 6138183, 6138183, 6138183, 3173428, 6577190, 5385111, 3761393, 2179921, 2574779, 2179926]⟩,
⟨47855,124520747217,35454401960,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 130408479, 130408479, 202924353, 202924353, 145676217, 124641925, 124641925, 124641925, 145676217, 124641925, 124641925, 124641925, 145676217, 116612842, 64380714, 100822993, 194695754, 148599145, 175707090],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2985726, 2985726, 1838628, 1838628, 2650367, 3139522, 3139522, 3139522, 2650367, 3139522, 3139522, 3139522, 2650367, 3364382, 6259300, 3927144, 1938036, 2594944, 2167436]⟩,
⟨66114,93722934734,27949687953,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 170456466, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 94698049, 186357558, 146787973, 174468005],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4500874, 4500874, 2230868, 2022272, 3803991, 4486260, 4486260, 4486260, 3803991, 4486260, 4486260, 4486260, 3803991, 4700736, 8221922, 4186125, 2038769, 2625948, 2182405]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 105328942241404621 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 105328942241404621 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 105328942241404621 ≤ 107746937431771175 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12144326876,0,257100261],
![0,0,0,0],
![571905965303,97185140671,3317747362,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083265387],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224057,0,268639112],
![0,0,0,0],
![291562314172,512367761117,70493289009,1411544361],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907732123280,67637065280,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416705850,108306396042,31514293637,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,132141405469,16819776530,402054099]
    | 3 => ![414257556758,122050107979,19103189803,437450702]
    | 4 => ![414257556758,132141405469,16819776530,437450702]
    | 5 => ![1065815812505,96834231086,16819776594,566135063]
    | 7 => ![1158822203161,96841355076,16825629886,519071553]
    | 9 => ![1046388546821,94976748844,17793027677,578059888]
    | 10 => ![1158419071356,96834231086,16819776594,519274992]
    | 12 => ![1003619499435,95421263376,17359052217,604312031]
    | 13 => ![1179812604876,97218071984,21035877545,511031207]
    | 15 => ![2975003064177,96834231086,16819776594,519274992]
    | 16 => ![3349487849305,128671207569,48681495288,332400310]
    | 17 => ![2661658375705,96834231086,16819776594,519274992]
    | 18 => ![2770281228903,130667013992,43042428560,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283627,16815981559,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 103781648, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 100681430, 147760845, 175818840],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 3090670, 3090670, 3802043, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4117403, 3933130, 2608908, 2166086]⟩,
⟨67524,122029615956,19099026044,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 103218068, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4132173, 3825873, 2610628, 2166086]⟩,
⟨67524,132119283627,16815981559,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 103781648, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 100681430, 147657552, 175818840],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3802043, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4132173, 3933130, 2610628, 2166086]⟩,
⟨52162,96817811613,16816038090,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 99750621, 100681430, 148774303, 175818840],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8533290, 3972487, 3933130, 2592027, 2166086]⟩,
⟨53724,96824934454,16821886259,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 100686778, 100687932, 149051129, 175825342],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 2881262, 2881262, 3800768, 6095430, 6095430, 6095430, 3148598, 6095430, 6095430, 6095430, 3148598, 6526611, 8131341, 3932904, 3932855, 2587415, 2166007]⟩,
⟨51492,94960629369,17789134956,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 99555074, 101762612, 148716479, 176543289],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 2738678, 2738678, 3626438, 5807520, 5807520, 5807520, 2988366, 5807520, 5807520, 5807520, 2988366, 6221948, 8624091, 3980756, 3887414, 2592990, 2157334]⟩,
⟨54930,96817811613,16816036626,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 100681430, 100681430, 149049929, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8133063, 3933130, 3933130, 2587435, 2166086]⟩,
⟨51440,95405072109,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 99124583, 101280510, 148589181, 176417920],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 2802641, 2802641, 3704221, 5936677, 5936677, 5936677, 3056401, 5936677, 5936677, 5936677, 3056401, 6358620, 8823987, 3998958, 3907799, 2595110, 2158848]⟩,
⟨59598,97201590519,21031418074,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 100898057, 105365086, 149113605, 176814976],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2348146, 2348146, 3115213, 5019181, 5019181, 5019181, 2671407, 5019181, 5019181, 5019181, 2671407, 5363236, 8045950, 3923970, 3745809, 2586375, 2154052]⟩,
⟨49350,96817811613,16816050021,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 100681430, 100681430, 154456838, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 4186125, 3933130, 3933130, 2497373, 2166086]⟩,
⟨29424,128649646189,48672708607,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 198468541, 198468541, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 122736959, 136076533, 155571460, 181233017],[2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1892458, 1892458, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3192872, 2861226, 2478807, 2100678]⟩,
⟨50208,96817811613,16816042698,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 86967597, 100681430, 100681430, 153524194, 175818840],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 4576667, 3933130, 3933130, 2512908, 2166086]⟩,
⟨47855,130645130275,43034469053,0,0,0,0,[207295603, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 202924353, 142181717, 89647404, 116906944, 129812108, 153847500, 180053597],[1802622, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2538775, 2538775, 2538775, 1838628, 2538775, 2538775, 2538775, 1838628, 2727125, 4441284, 3356145, 2998826, 2507523, 2114926]⟩,
⟨75098,108288123730,31508042140,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 170456466, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 104729034, 117005532, 150246441, 177589988],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 1838628, 1838628, 2161940, 4090567, 4090567, 4090567, 2230868, 4090567, 4090567, 4090567, 2161940, 4090567, 6754533, 3767930, 3353384, 2567505, 2144689]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 115745964025347237 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 115745964025347237 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 115745964025347237 ≤ 118264510839205001 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84382371878,14370782032,0,403872105],
![0,0,0,0],
![325881937026,69249975484,2605771366,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047685628],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12276253129,0,293240259],
![0,0,0,0],
![562932078667,1447986534533,138016665180,1569800988],
![7407079291550,0,0,0],
![39908864545014,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890542248,93935655966,27916428422,452921212]
  | some i => match i.val with
    | 1 => ![448961411439,138241209001,15439540504,402054099]
    | 3 => ![414257555260,127696815612,17825478273,437450838]
    | 4 => ![414257555260,138241209001,15439540504,437450751]
    | 5 => ![763108762300,96889666661,15439540604,637912797]
    | 7 => ![822433812930,98059008631,15935690744,574080808]
    | 9 => ![749842133345,97168621128,15439540604,637912797]
    | 10 => ![822623077736,95058585773,16568227019,573931944]
    | 12 => ![725617692875,98178522194,15439540604,655306612]
    | 13 => ![850192850270,94907833088,21524213771,554621258]
    | 15 => ![2438624162147,94517600232,16234546542,539624057]
    | 16 => ![3239759722932,140375669117,49393465955,273956488]
    | 17 => ![2001900309691,94517600232,16234546542,539624057]
    | 18 => ![1626954553789,124541641641,34043515434,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138218101995,15435968452,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 89611437, 173368745, 145283841, 173368310],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 8088244, 8088244, 3371870, 3371870, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 4443101, 2195685, 2658986, 2195690]⟩,
⟨67524,127675411604,17821520874,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 50701064, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89262125, 176019277, 145180548, 173368310],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7999971, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4460748, 2163664, 2661255, 2195690]⟩,
⟨67524,138218101995,15435968452,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89262125, 173368745, 145180548, 173368310],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4460748, 2195685, 2661255, 2195690]⟩,
⟨52162,96873238236,15436025019,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 96938308, 59153525, 59153525, 59153525, 96938308, 55343019, 42835987, 92032883, 173368745, 145999873, 173368310],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5735429, 5735429, 3239104, 3239104, 4271955, 6828980, 6828980, 6828980, 4091400, 6828980, 6828980, 6828980, 4091400, 7308918, 9505535, 4320769, 2195685, 2643258, 2195690]⟩,
⟨53724,98042391349,15932090849,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124415361, 124415361, 95556107, 60779934, 60779934, 60779934, 101839450, 60779934, 60779934, 60779934, 101839450, 56864659, 44299582, 92630020, 173919917, 146176449, 173919482],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5346799, 5346799, 3145867, 3145867, 4149844, 6641427, 6641427, 6641427, 3884165, 6641427, 6641427, 6641427, 3884165, 7113114, 9183881, 4290602, 2189026, 2639380, 2189032]⟩,
⟨51492,97152147649,15436027989,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 95842287, 59153525, 59153525, 59153525, 95842287, 55343019, 42508690, 91899348, 173368745, 145960386, 173368310],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5833190, 5833190, 3239104, 3239104, 4271955, 6828980, 6828980, 6828980, 4137743, 6828980, 6828980, 6828980, 4137743, 7308918, 9578924, 4327516, 2195685, 2644126, 2195690]⟩,
⟨54930,95042453081,16564527679,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 128659755, 128659755, 98815976, 62853424, 62853424, 62853424, 101855090, 62853424, 62853424, 62853424, 101855090, 58804582, 44304252, 92631926, 174622600, 146177012, 174050025],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5345717, 5345717, 3027000, 3027000, 4012007, 6416133, 6416133, 6416133, 3883504, 6416133, 6416133, 6416133, 3883504, 6869220, 9182917, 4290506, 2180537, 2639367, 2187455]⟩,
⟨51440,98161885609,15436020640,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 93840977, 59153525, 59153525, 59153525, 93840977, 54969319, 41911053, 91655516, 173368745, 145888284, 173368310],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6014888, 6014888, 3239104, 3239104, 4271955, 6828980, 6828980, 6828980, 4229425, 6828980, 6828980, 6828980, 4229425, 7362273, 9718129, 4339834, 2195685, 2645709, 2195690]⟩,
⟨59598,94891724743,21519675430,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 92909429, 180128193, 146259071, 174106165],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5188124, 5188124, 2451473, 2451473, 3788667, 5391783, 5391783, 5391783, 3788667, 5391783, 5391783, 5391783, 3788667, 5650186, 9042481, 4276486, 2114025, 2637565, 2186776]⟩,
⟨49350,94501554913,16230914488,0,0,0,0,[108935684, 108935684, 108935684, 108935684, 108935684, 108935684, 100193906, 100193906, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84172247, 108897811, 174251915, 150986903, 174251480],[3621630, 3621630, 3621630, 3621630, 3621630, 3621630, 3953744, 3953744, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 4742960, 3622947, 2185016, 2555171, 2185021]⟩,
⟨29424,140352217380,49384564286,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 116961654, 202924353, 153371415, 178971964],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1445339, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 3795480, 3354613, 1838628, 2515453, 2127993]⟩,
⟨50208,94501554913,16230907166,0,0,0,0,[108935684, 108935684, 108935684, 108935684, 108935684, 108935684, 100193906, 100193906, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 73397933, 104501960, 174251915, 149687031, 174251480],[3621630, 3621630, 3621630, 3621630, 3621630, 3621630, 3953744, 3953744, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 5466110, 3775827, 2185016, 2576823, 2185021]⟩,
⟨47855,124520747217,34037009318,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 141382231, 141382231, 202924353, 202924353, 168304994, 120138435, 120138435, 120138435, 168304994, 120138435, 120138435, 120138435, 168304994, 112399454, 64147729, 100727936, 194035854, 148571037, 175687860],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2744686, 2744686, 1838628, 1838628, 2266705, 3265645, 3265645, 3265645, 2266705, 3265645, 3265645, 3265645, 2266705, 3501166, 6283224, 3931164, 1946009, 2595412, 2167668]⟩,
⟨66114,93919704636,27910805174,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 94698049, 187229288, 146787973, 174468005],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4327962, 4327962, 2123112, 2123112, 3302757, 4704987, 4704987, 4704987, 3302757, 4704987, 4704987, 4704987, 3302757, 4925264, 8221922, 4186125, 2028238, 2625948, 2182405]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 104933419605368077 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 104933419605368077 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 104933419605368077 ≤ 107351414795734631 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116277511],
![0,0,0,0],
![132072214288,85974079580,542207886,228265792],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1316942889],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13070126642,0,303213037],
![0,0,0,0],
![638344864895,1444929099391,138734451093,1283749431],
![7478926910633,0,0,0],
![39837016925931,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416734895,116482971417,29905439516,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,132293690897,16785318153,402054195]
    | 3 => ![414257557146,122191081582,19071291226,437450908]
    | 4 => ![414257557146,132293690897,16785318071,437450908]
    | 5 => ![1065815776994,96799906226,16785318155,566135063]
    | 7 => ![1158822231552,96841356652,16825629825,519071532]
    | 9 => ![1046388546821,94976681499,17793027658,605423616]
    | 10 => ![1158419072896,96834123262,16819776696,519274791]
    | 12 => ![1003619624609,95088092294,17359052383,604312082]
    | 13 => ![1179812610457,97218073207,21035877559,511031186]
    | 15 => ![3068054252886,96799906226,16785318155,520473174]
    | 16 => ![3068054252886,138022347052,51457029434,332400310]
    | 17 => ![3068054252886,96799906226,16785318155,520473174]
    | 18 => ![2589800796367,128321435907,44284724960,275465851]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132271544460,16781528747,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 89299922, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 46970332, 36900977, 90334620, 173368745, 145283841, 173368310],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 5192496, 5192496, 4780923, 4780923, 4458838, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8651998, 11065507, 4406566, 2195685, 2658986, 2195690]⟩,
⟨67524,122170566791,19067132619,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89985308, 175908227, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4424213, 2165006, 2661255, 2195690]⟩,
⟨67524,132271544460,16781528665,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89985308, 173368745, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4424213, 2195685, 2661255, 2195690]⟩,
⟨52162,96783492297,16781585216,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 45301282, 93761891, 173368745, 146297299, 173368310],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 3930550, 3930550, 3373992, 3373992, 4458838, 7121360, 7121360, 7121360, 3691057, 7121360, 7121360, 7121360, 3691057, 7623217, 8977057, 4233420, 2195685, 2636725, 2195690]⟩,
⟨53724,96824936029,16821886198,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116540187, 116540187, 89507674, 56932725, 56932725, 56932725, 107188202, 56932725, 56932725, 56932725, 107188202, 53265277, 47595822, 94698049, 173413527, 146574125, 173413092],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 3921599, 3921599, 3366416, 3366416, 4448343, 7104356, 7104356, 7104356, 3682405, 7104356, 7104356, 7104356, 3682405, 7605565, 8533499, 4186125, 2195144, 2630645, 2195149]⟩,
⟨51492,94960562035,17789134937,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94493302, 60103911, 60103911, 60103911, 113158646, 60103911, 60103911, 60103911, 113158646, 56232184, 39826286, 93566345, 174488207, 146239475, 174092759],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4454937, 4454937, 3417149, 3417149, 4196469, 6719384, 6719384, 6719384, 3474763, 6719384, 6719384, 6719384, 3474763, 7194501, 10238714, 4243299, 2182161, 2637995, 2186938]⟩,
⟨54930,96817703807,16816036728,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116500911, 116500911, 89477508, 56769006, 56913538, 56913538, 107152078, 56913538, 56913538, 56913538, 107152078, 53247326, 47585877, 94693991, 173407025, 146572925, 173406590],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3923154, 3923154, 3367516, 3367516, 4449867, 7125423, 7106825, 7106825, 3683661, 7106825, 7106825, 7106825, 3683661, 7608128, 8535383, 4186330, 2195223, 2630671, 2195228]⟩,
⟨51440,95071954836,17355222404,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 90308490, 89512966, 110648344, 110648344, 92256745, 58681314, 58681314, 58681314, 110480300, 58681314, 58681314, 58681314, 110480300, 54901227, 43766851, 93135853, 174006105, 146112177, 174005670],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4407886, 4448075, 3562067, 3562067, 4309460, 6883434, 6883434, 6883434, 3567911, 6883434, 6883434, 6883434, 3567911, 7371994, 9296809, 4265047, 2187985, 2640792, 2187991]⟩,
⟨59598,97201591742,21031418088,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 111205807, 70734161, 70734161, 70734161, 133172387, 70734161, 70734161, 70734161, 133172387, 66177663, 48113672, 94909328, 178090681, 146636601, 174364446],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 3840599, 3840599, 3050672, 3050672, 3542679, 5678210, 5678210, 5678210, 2925017, 5678210, 5678210, 5678210, 2925017, 6082123, 8439182, 4177192, 2138640, 2629272, 2183656]⟩,
⟨49350,96783492297,16781597146,0,0,0,0,[112631412, 112631412, 112631412, 112631412, 112631412, 112631412, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 94698049, 113915453, 173368745, 152256793, 173368310],[3493099, 3493099, 3493099, 3493099, 3493099, 3493099, 3930550, 3930550, 3373992, 3373992, 4458838, 7121360, 7121360, 7121360, 3691057, 7121360, 7121360, 7121360, 3691057, 7623217, 4186125, 3448443, 2195685, 2534019, 2195690]⟩,
⟨29424,137999275394,51447794485,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 203270751, 203270751, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 113915453, 202924353, 152256793, 178209412],[1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1835775, 1835775, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4186125, 3448443, 1838628, 2534019, 2137206]⟩,
⟨50208,96783492297,16781589824,0,0,0,0,[112631412, 112631412, 112631412, 112631412, 112631412, 112631412, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 94698049, 113915453, 173368745, 152256793, 173368310],[3493099, 3493099, 3493099, 3493099, 3493099, 3493099, 3930550, 3930550, 3373992, 3373992, 4458838, 7121360, 7121360, 7121360, 3691057, 7121360, 7121360, 7121360, 3691057, 7623217, 4186125, 3448443, 2195685, 2534019, 2195690]⟩,
⟨47855,128299931018,44276564813,0,0,0,0,[202085843, 202085843, 202085843, 202085843, 202085843, 202085843, 183109872, 183109872, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 82899169, 109101587, 202924353, 150833312, 177235560],[1848758, 1848758, 1848758, 1848758, 1848758, 1848758, 2078004, 2078004, 1838628, 1838628, 1838628, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 2622493, 2230868, 2830411, 4818694, 3615860, 1838628, 2557730, 2148971]⟩,
⟨75098,116463378528,29899447860,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 157296907, 157296907, 164896072, 164896072, 156916409, 99809100, 99809100, 99809100, 180017393, 99809100, 99809100, 99809100, 180017393, 93379677, 57503469, 98740305, 187943855, 147769437, 175139458],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 2450066, 2450066, 2323487, 2323487, 2456404, 3970015, 3970015, 3970015, 2115364, 3970015, 3970015, 3970015, 2115364, 4252729, 7030913, 4015207, 2019605, 2608765, 2174293]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 113235906983182120 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 113235906983182120 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 113235906983182120 ≤ 115754453797039884 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11878313415,0,257100261],
![0,0,0,0],
![207485000516,68798348757,2315459910,3594488],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1180933681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11541834502,0,282934773],
![0,0,0,0],
![562932078667,1451720410325,136926740610,1523885458],
![7478926910633,0,0,0],
![39837016925931,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416734895,108306396042,31514293485,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,132141405469,16819776530,402054099]
    | 3 => ![414257556758,122050107979,19103189803,437450740]
    | 4 => ![414257556758,132141405469,16819776530,437450740]
    | 5 => ![1065815778591,96834304840,16819776601,566135063]
    | 7 => ![1158822231552,96841355076,16825630185,519071532]
    | 9 => ![1046388546821,95242699286,17793027635,578059888]
    | 10 => ![1158419075197,96834304840,16819776604,519274878]
    | 12 => ![1003619465997,95687278124,17359052217,604312031]
    | 13 => ![1179812610457,97218071984,21035877393,511031186]
    | 15 => ![3442539074797,96834304840,16819776604,519274878]
    | 16 => ![3068054252886,143319764460,49683777411,332400310]
    | 17 => ![3450653053862,96834304840,16819776604,519274878]
    | 18 => ![2754709606936,128671203531,43442108961,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283627,16815981559,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 90334620, 173368745, 145283841, 173368310],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 4378941, 4378941, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 4406566, 2195685, 2658986, 2195690]⟩,
⟨67524,122029615956,19099026044,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89985308, 175905383, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4424213, 2165040, 2661255, 2195690]⟩,
⟨67524,132119283627,16815981559,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89122158, 173368745, 145180548, 173368310],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨52162,96817885356,16816038097,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 93761891, 173368745, 146297299, 173368310],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 3155950, 3155950, 4020454, 6429181, 6429181, 6429181, 3751765, 6429181, 6429181, 6429181, 3751765, 6882928, 8977057, 4233420, 2195685, 2636725, 2195690]⟩,
⟨53724,96824934454,16821886558,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 94698049, 173375248, 146574125, 173374812],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 3033185, 3033185, 4019178, 6427211, 6427211, 6427211, 3484538, 6427211, 6427211, 6427211, 3484538, 6880858, 8533499, 4186125, 2195607, 2630645, 2195612]⟩,
⟨51492,95226536858,17789134914,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 93566345, 174449927, 146239475, 174092759],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 3208958, 3208958, 3810195, 6105812, 6105812, 6105812, 3810195, 6105812, 6105812, 6105812, 3810195, 6538723, 9076017, 4243299, 2182623, 2637995, 2186938]⟩,
⟨54930,96817885356,16816036636,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 94693991, 173368745, 146572925, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3485696, 6429181, 6429181, 6429181, 3485696, 6882928, 8535383, 4186330, 2195685, 2630671, 2195690]⟩,
⟨51440,95671043893,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 93135853, 173967825, 146112177, 173967390],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 3325655, 3325655, 3959596, 6247653, 6247653, 6247653, 3959596, 6247653, 6247653, 6247653, 3959596, 6692205, 9296809, 4265047, 2188448, 2640792, 2188453]⟩,
⟨59598,97201590519,21031417922,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 94909328, 178052401, 146636601, 174364446],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2881318, 2881318, 3424228, 5233998, 5233998, 5233998, 3424228, 5233998, 5233998, 5233998, 3424228, 5607991, 8439182, 4177192, 2139103, 2629272, 2183656]⟩,
⟨49350,96817885356,16816050031,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 103936881, 117684838, 173368745, 153371415, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 3795480, 3334360, 2195685, 2515453, 2195690]⟩,
⟨29424,143295837231,49674828855,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 113915453, 202924353, 152256793, 178209412],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1445339, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 4186125, 3448443, 1838628, 2534019, 2137206]⟩,
⟨50208,96817885356,16816042708,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 104137059, 117766509, 173368745, 153395566, 173368310],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 3788518, 3332072, 2195685, 2515050, 2195690]⟩,
⟨47855,128649642152,43434084903,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 202924353, 202924353, 202924353, 149995914, 149995914, 149995914, 170456466, 149995914, 149995914, 149995914, 202924353, 140333598, 86967597, 110761479, 202943427, 151324149, 177571359],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1899633, 1899633, 1838628, 1838628, 1838628, 2571678, 2571678, 2571678, 2230868, 2571678, 2571678, 2571678, 1838628, 2767719, 4576667, 3558132, 1838471, 2549554, 2144914]⟩,
⟨75098,108288123730,31508041988,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 172243401, 170456466, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 98740305, 189692847, 147769437, 175139458],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 2209280, 2230868, 2642040, 3784370, 3784370, 3784370, 2642040, 3784370, 3784370, 3784370, 2642040, 3974437, 7030913, 4015207, 1998476, 2608765, 2174293]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 113637853511231342 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 113637853511231342 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 113637853511231342 ≤ 116156400325089106 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78379130482,0,0,540698688],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250870694601,36190623667,0,303952614],
![0,0,0,0],
![991486786094,100271753829,5168056415,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773176842],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8713950538,0,237517304],
![0,0,0,0],
![0,488021006144,70992973035,1534818869],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,911820313032,65072212010,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890582670,95099579383,27686368494,452921632]
  | some i => match i.val with
    | 1 => ![448961398827,131191854146,17034636720,402054099]
    | 3 => ![414257560091,121171089716,19302090103,437450678]
    | 4 => ![414257560091,129181301673,17489575464,437450678]
    | 5 => ![763108713684,89401681687,17034636809,626843236]
    | 7 => ![843164399430,90386338240,17610455832,559164559]
    | 9 => ![749842121873,89381461879,17034636809,640241268]
    | 10 => ![822623206254,87368305401,18303630469,573931963]
    | 12 => ![725617614406,90540170057,17034636809,664798224]
    | 13 => ![850192744295,87217549470,23149551384,554621258]
    | 15 => ![2523604234777,87455112167,17610455832,559164559]
    | 16 => ![3426053409547,124541641641,46831190489,273956488]
    | 17 => ![2096384213417,87455112167,17610455832,559164559]
    | 18 => ![1827419748926,110117336043,30115434480,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131169885664,17030807048,140361184,2767113,103142248,3829079,[65773344, 65773344, 65773344, 65773344, 65773344, 65773344, 53637224, 53637224, 148982658, 148982658, 114424791, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 103530719, 147760845, 175818840],[6118830, 6118830, 6118830, 6118830, 6118830, 6118830, 7552461, 7552461, 2588556, 2588556, 3430729, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 3855119, 3812653, 2608908, 2166086]⟩,
⟨67524,121150739661,19297894221,129511539,3005428,95169554,4166189,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 164197540, 164197540, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106049627, 147657552, 175818840],[6564750, 6564750, 6564750, 6564750, 6564750, 6564750, 7914198, 7914198, 2335123, 2335123, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3722002, 2610628, 2166086]⟩,
⟨67524,129159657910,17485672316,129511539,3005428,95169554,4166189,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 146945235, 152035351, 116769385, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 104036109, 147657552, 175818840],[6564750, 6564750, 6564750, 6564750, 6564750, 6564750, 7914198, 7914198, 2622493, 2537707, 3359998, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 3869889, 3792029, 2610628, 2166086]⟩,
⟨52162,89386462627,17030863604,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69887249, 69887249, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 137027219, 72781631, 72781631, 72781631, 137027219, 68093243, 49476399, 103530719, 103530719, 148462589, 175818840],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5745644, 5745644, 2588556, 2588556, 3430729, 5515182, 5515182, 5515182, 2840344, 5515182, 5515182, 5515182, 2840344, 5908208, 8203214, 3812653, 3812653, 2597219, 2166086]⟩,
⟨53724,90370960150,17606585450,0,0,0,0,[105164952, 105164952, 105164952, 105164952, 105164952, 105164952, 75404985, 75404985, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 51451435, 104170395, 104170395, 148700868, 176458516],[3752770, 3752770, 3752770, 3752770, 3752770, 3752770, 5313013, 5313013, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7881712, 3787358, 3787358, 2593250, 2158358]⟩,
⟨51492,89366246085,17030866574,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68972866, 68972866, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 137027219, 72781631, 72781631, 72781631, 137027219, 68093243, 49149102, 103530719, 103530719, 148423102, 175818840],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5828348, 5828348, 2588556, 2588556, 3430729, 5515182, 5515182, 5515182, 2840344, 5515182, 5515182, 5515182, 2840344, 5908208, 8259888, 3812653, 3812653, 2597876, 2166086]⟩,
⟨54930,87353414746,18299650847,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73989200, 73989200, 157497755, 157497755, 120964737, 76941465, 76941465, 76941465, 142326174, 76941465, 76941465, 76941465, 142326174, 71985113, 50944664, 104940441, 104940441, 148639729, 176490781],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5419031, 5419031, 2446720, 2446720, 3242504, 5206704, 5206704, 5206704, 2723952, 5206704, 5206704, 5206704, 2723952, 5578604, 7961579, 3760578, 3760578, 2594268, 2157968]⟩,
⟨51440,90524767122,17030859226,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67303221, 67303221, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 135640196, 72781631, 72781631, 72781631, 135640196, 68093243, 48551465, 103530719, 103530719, 148351000, 175818840],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5979934, 5979934, 2588556, 2588556, 3430729, 5515182, 5515182, 5515182, 2870811, 5515182, 5515182, 5515182, 2870811, 5908208, 8363375, 3812653, 3812653, 2599077, 2166086]⟩,
⟨59598,87202683163,23144750540,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75889405, 75889405, 190014463, 190014463, 144226380, 78841870, 78841870, 78841870, 144226380, 78841870, 78841870, 78841870, 144226380, 78841870, 51624829, 105776070, 110323762, 148721787, 176546920],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5279496, 5279496, 1994590, 1994590, 2682213, 5075214, 5075214, 5075214, 2682213, 5075214, 5075214, 5075214, 2682213, 5075214, 7854385, 3731516, 3573355, 2592901, 2157290]⟩,
⟨49350,87440207492,17606601558,0,0,0,0,[106946805, 106946805, 106946805, 106946805, 106946805, 106946805, 108685524, 108685524, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 92909184, 104170395, 104170395, 153702555, 176458516],[3690800, 3690800, 3690800, 3690800, 3690800, 3690800, 3630330, 3630330, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4276499, 3787358, 3787358, 2509937, 2158358]⟩,
⟨29424,124520747217,46822702647,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 131703436, 136631635, 156388619, 181792063],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3404697, 2957282, 2849034, 2465195, 2093924]⟩,
⟨50208,87440207492,17606594236,0,0,0,0,[106946805, 106946805, 106946805, 106946805, 106946805, 106946805, 108685524, 108685524, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82369334, 104170395, 104170395, 152430971, 176458516],[3690800, 3690800, 3690800, 3690800, 3690800, 3690800, 3630330, 3630330, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4850214, 3787358, 3787358, 2531118, 2158358]⟩,
⟨47855,110098771251,30109562778,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 143243533, 143243533, 202924353, 202924353, 181838619, 115661246, 115661246, 115661246, 202924353, 115661246, 115661246, 115661246, 211580507, 108210675, 75733771, 115612363, 118062144, 151630421, 178536816],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2703802, 2703802, 1838628, 1838628, 2093362, 3391032, 3391032, 3391032, 1838628, 3391032, 3391032, 3391032, 1767328, 3646845, 5290265, 3392401, 3323793, 2544452, 2133250]⟩,
⟨66114,95083440070,27680782403,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88137000, 88137000, 170456466, 170456466, 156473974, 85537061, 85537061, 85537061, 156473974, 85537061, 85537061, 85537061, 156473974, 85537061, 56008771, 107564690, 115363701, 149250690, 176908760],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4517589, 4517589, 2230868, 2230868, 2463774, 4661769, 4661769, 4661769, 2463774, 4661769, 4661769, 4661769, 2463774, 4661769, 7223250, 3669311, 3399365, 2584091, 2152919]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 108684775895308712 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 108684775895308712 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 108684775895308712 ≤ 111102771085675266 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43223242494,0,221432255],
![0,0,0,0],
![1451007582143,112402522632,7707971030,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774241618],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9983323339,0,221136810],
![0,0,0,0],
![0,339178961698,65138201518,1844482730],
![4227157149251,0,0,0],
![39369631213579,0,0,0],
![0,1070910932247,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,108306401007,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961405522,132141405468,16819776657,402054099]
    | 3 => ![414257554518,122050107977,19103189874,437450698]
    | 4 => ![414257554518,132141405468,16819776657,437450698]
    | 5 => ![1065815785806,96832995220,16820000263,568661411]
    | 7 => ![1158822214549,96841355076,16825629815,519071795]
    | 9 => ![1046388546821,95278625555,17793027669,579053928]
    | 10 => ![1158419071238,96834154683,16819776657,519319342]
    | 12 => ![1003619468656,95278625555,17359052217,604980533]
    | 13 => ![1179812614552,97218096525,21035877268,509535595]
    | 15 => ![1977503553801,96832995220,16820000263,519309440]
    | 16 => ![3790068811637,129065376380,44291282796,332400310]
    | 17 => ![1977503553801,96832995220,16820000263,519309440]
    | 18 => ![3003580779195,128671203531,37054245026,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132119283626,16815981686,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164584035, 164584035, 126407285, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75223921, 63805705, 99609600, 99609600, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2328685, 2328685, 3090082, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5325541, 6318346, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,122029615954,19099026115,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179906010, 179906010, 138175194, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102146238, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2116709, 2116709, 2815129, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3978450, 3871193, 2833107, 2311701]⟩,
⟨67524,132119283626,16815981686,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164584035, 164584035, 126407285, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75223921, 62949534, 99609600, 99609600, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2328685, 2328685, 3090082, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5325541, 6406264, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,96816575947,16816261723,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 99609848, 99609848, 138473479, 165603908],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 5561016, 3978440, 3978440, 2808577, 2311697]⟩,
⟨53724,96824934454,16821886188,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164623311, 164623311, 126437451, 80422460, 80422460, 80422460, 151412750, 80422460, 80422460, 80422460, 151412750, 75241872, 74500551, 99616102, 99616102, 138750305, 165610162],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2328030, 2328030, 3089237, 4966031, 4966031, 4966031, 2548078, 4966031, 4966031, 4966031, 2548078, 5324299, 5378315, 3978175, 3978175, 2802497, 2311593]⟩,
⟨51492,95262457325,17789134948,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171114665, 170456466, 131423079, 83593646, 83593646, 83593646, 157383194, 83593646, 83593646, 83593646, 157383194, 78208779, 71726722, 99609600, 99609600, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2222916, 2230868, 2963441, 4777381, 4777381, 4777381, 2448629, 4777381, 4777381, 4777381, 2448629, 5119018, 5599178, 3978450, 3978450, 2809847, 2299634]⟩,
⟨54930,96817735223,16816036689,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164584035, 164584035, 126407285, 80403273, 80403273, 80403273, 151376626, 80403273, 80403273, 80403273, 151376626, 75223921, 74490605, 99609600, 99609600, 138749105, 165603660],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2328685, 2328685, 3090082, 4967180, 4967180, 4967180, 2548680, 4967180, 4967180, 4967180, 2548680, 5325541, 5379107, 3978450, 3978450, 2802523, 2311701]⟩,
⟨51440,95262457325,17355222238,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168202638, 168202638, 129186522, 82171049, 82171049, 82171049, 154704847, 82171049, 82171049, 82171049, 154704847, 76877822, 70671579, 99609600, 99609600, 138288357, 166202740],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2268410, 2268410, 3012567, 4862010, 4862010, 4862010, 2493242, 4862010, 4862010, 4862010, 2493242, 5211107, 5683193, 3978450, 3978450, 2812643, 2301722]⟩,
⟨59598,97201615055,21031417797,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192874572, 192874572, 148135585, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154258, 75018400, 104022041, 104022041, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 1960038, 1960038, 2602666, 4336508, 4336508, 4336508, 2258672, 4336508, 4336508, 4336508, 2258672, 4516717, 5339761, 3792518, 3792518, 2801124, 2295108]⟩,
⟨49350,96816575947,16816273653,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 99609848, 99609848, 141187041, 165603908],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4186125, 3978440, 3978440, 2748973, 2311697]⟩,
⟨29424,129043751339,44283205168,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 233134657, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 130127627, 130127627, 146581988, 171914978],[1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1589787, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2230868, 1838628, 2413767, 2787887, 2991895, 2991895, 2630472, 2213248]⟩,
⟨50208,96816575947,16816266331,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 99609848, 99609848, 141187041, 165603908],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2328660, 2328660, 3090050, 4967129, 4967129, 4967129, 2548657, 4967129, 4967129, 4967129, 2548657, 5325494, 4186125, 3978440, 3978440, 2748973, 2311697]⟩,
⟨47855,128649642152,37047252655,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478382, 189478382, 250671240, 202924353, 202924353, 146733035, 146733035, 146733035, 202924353, 146733035, 146733035, 146733035, 250671240, 137280907, 120012170, 122088020, 122088020, 144241073, 170313477],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2001067, 2001067, 1445339, 1838628, 1838628, 2627154, 2627154, 2627154, 1838628, 2627154, 2627154, 2627154, 1445339, 2834772, 3269181, 3211046, 3211046, 2681891, 2233250]⟩,
⟨75098,108288128694,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 112390814, 115603332, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3606476, 3606476, 1838628, 1838628, 1995807, 3826561, 3826561, 3826561, 1995807, 3826561, 3826561, 3826561, 1995807, 3826561, 4728924, 3501467, 3392654, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 116037452367218107 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 116037452367218107 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 116037452367218107 ≤ 118555999181075871 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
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
  | none => ![1027890524273,96380957178,27433103949,452920975]
  | some i => match i.val with
    | 1 => ![448961405522,129351584189,17451045091,402054099]
    | 3 => ![414257555006,119467515763,19687567409,437450718]
    | 4 => ![414257555006,126823673137,18023049271,437450718]
    | 5 => ![763108821715,87470327750,17451045091,620698179]
    | 7 => ![833318422755,86665256402,18422681621,565527959]
    | 9 => ![749842192761,87470327750,17451045091,632562499]
    | 10 => ![822623064695,86395578893,18523108018,573931975]
    | 12 => ![725617752290,88546143033,17451045091,655306358]
    | 13 => ![850192918227,87217366541,23149551337,554621462]
    | 15 => ![1475072256525,85954925183,17781097663,592651074]
    | 16 => ![3452971514134,124541641910,43819606194,273956488]
    | 17 => ![1812519431265,85954925183,17781097663,592651074]
    | 18 => ![1851418570231,110117336043,29082574406,332400310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129329912924,17447148166,140361184,2767113,103142248,3829079,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161357879, 161357879, 123929454, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73749383, 63805705, 95541006, 95541011, 132401847, 160586905],[5745530, 5745530, 5745530, 5745530, 5745530, 5745530, 6850887, 6850887, 2382423, 2382423, 3159475, 5132624, 5132624, 5132624, 2696866, 5132624, 5132624, 5132624, 2696866, 5438126, 6318346, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,119447440848,19683309269,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176365211, 170456466, 135455703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98025558, 132298554, 160586905],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2159485, 2230868, 2874863, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 4150483, 4045428, 2944211, 2395265]⟩,
⟨67524,126802410148,18019059963,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 165196096, 165196096, 126877362, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75503660, 62949534, 95541006, 96176449, 132298554, 160586905],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2318490, 2318490, 3076917, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5306186, 6406264, 4150483, 4123614, 2944211, 2395265]⟩,
⟨52162,87455420618,17447204633,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68808279, 95541006, 95541011, 133005385, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719223, 5719223, 2382423, 2382423, 3159475, 5076228, 5076228, 5076228, 2598106, 5076228, 5076228, 5076228, 2598106, 5438126, 5843290, 4150483, 4150482, 2928685, 2395265]⟩,
⟨53724,86650479294,18418680058,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 74116251, 74116251, 167877677, 167877677, 128936927, 82012290, 82012290, 82012290, 154405949, 82012290, 82012290, 82012290, 154405949, 76729290, 70540403, 96620395, 96620399, 133214357, 161213438],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 5408915, 5408915, 2273823, 2273823, 3019238, 4871454, 4871454, 4871454, 2498221, 4871454, 4871454, 4871454, 2498221, 5221384, 5693638, 4104843, 4104843, 2924095, 2384829]⟩,
⟨51492,87455420618,17447207603,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68480982, 95541006, 95541011, 132965898, 160586905],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5782063, 5782063, 2382423, 2382423, 3159475, 5076228, 5076228, 5076228, 2598106, 5076228, 5076228, 5076228, 2598106, 5438126, 5873005, 4150483, 4150482, 2929552, 2395265]⟩,
⟨54930,86380845341,18519092949,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 168551550, 168551550, 129454489, 82341494, 82341494, 82341494, 155025747, 82341494, 82341494, 82341494, 155025747, 77037287, 70276544, 96399547, 96731963, 133182524, 161191659],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5456185, 5456185, 2262598, 2262598, 3006681, 4851870, 4851870, 4851870, 2487897, 4851870, 4851870, 4851870, 2487897, 5200074, 5714647, 4114181, 4100125, 2924794, 2385191]⟩,
⟨51440,88531062148,17447200255,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 67883344, 95541006, 95541011, 132893796, 160586905],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5904143, 5904143, 2382423, 2382423, 3159475, 5076228, 5076228, 5076228, 2598106, 5076228, 5076228, 5076228, 2598106, 5438126, 5927265, 4150483, 4150482, 2931136, 2395265]⟩,
⟨59598,87202500264,23144750493,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199595537, 199595537, 153297551, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 96906993, 101871467, 133264583, 161247799],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5337373, 5337373, 1878843, 1878843, 2516683, 4589296, 4589296, 4589296, 2410893, 4589296, 4589296, 4589296, 2410893, 4589296, 5660490, 4092724, 3882812, 2922992, 2384256]⟩,
⟨49350,85940262799,17777215829,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 86372969, 95907661, 95907665, 135124484, 160953560],[3944055, 3944055, 3944055, 3944055, 3944055, 3944055, 3593705, 3593705, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4612041, 4134979, 4134979, 2882138, 2389157]⟩,
⟨29424,124520747486,43811604744,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 165264885, 165264885, 165264885, 202924353, 165264885, 165264885, 165264885, 202924353, 154618988, 135169271, 124833774, 124833779, 141011534, 166547754],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2317344, 2317344, 2317344, 1838628, 2317344, 2317344, 2317344, 1838628, 2494672, 2881155, 3134149, 3134149, 2752828, 2295975]⟩,
⟨50208,85940262799,17777208507,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 95907661, 95907665, 136128867, 160953560],[3944055, 3944055, 3944055, 3944055, 3944055, 3944055, 3593705, 3593705, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4186125, 4134979, 4134979, 2860077, 2389157]⟩,
⟨47855,110098771251,29076869519,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 130628824, 130628824, 202924353, 202924353, 183874262, 116956038, 116956038, 116956038, 202924353, 116956038, 116956038, 116956038, 202924353, 109422060, 95657722, 108462443, 108462447, 136244647, 163286563],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2980886, 2980886, 1838628, 1838628, 2068769, 3354770, 3354770, 3354770, 1838628, 3354770, 3354770, 3354770, 1838628, 3604715, 4145547, 3638089, 3638089, 2857534, 2350297]⟩,
⟨66114,96364610913,27427558761,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 104348709, 106630055, 133793485, 161609639],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4698683, 4698683, 1838628, 1838628, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 5317465, 3781157, 3701816, 2911374, 2378229]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 105223771901258136 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 105223771901258136 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 105223771901258136 ≤ 107641767091624690 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111374007625,0,0,477140014],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501920396199,57452064108,0,929944721],
![0,0,0,0],
![1524031499328,109448698604,6401183507,0],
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
![0,337424815578,65986854594,1804550782],
![4227157149251,0,0,0],
![39369631213579,0,0,0],
![0,1068910430843,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890524273,100387650032,26641180120,452920975]
  | some i => match i.val with
    | 1 => ![448961405522,130116729931,17277911029,402054099]
    | 3 => ![414257555006,120175826166,19527294067,437450718]
    | 4 => ![414257555006,129148990741,17496887080,437450718]
    | 5 => ![763108821715,89375249190,17277911029,651035509]
    | 7 => ![822433872345,86393938376,18481913171,574081057]
    | 9 => ![749842192761,89260018254,17298935877,650073504]
    | 10 => ![822623064695,86395623315,18523107932,573932529]
    | 12 => ![725617752290,89375249190,17277911029,655306358]
    | 13 => ![850192918227,87217399586,23149551334,554621258]
    | 15 => ![1812519431265,86152340527,17975825105,595475730]
    | 16 => ![3524633948362,124541641641,44673750933,273956488]
    | 17 => ![1812519431265,86152340527,17975825105,595475730]
    | 18 => ![1808451224238,120488517493,28881928690,290378701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130094935089,17274042066,140361184,2767113,103142248,3829079,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 143559294, 77621338, 77621338, 77621338, 143559294, 72621191, 63805705, 99609600, 99609600, 137460021, 165603660],[5745530, 5745530, 5745530, 5745530, 5745530, 5745530, 6850887, 6850887, 2423538, 2423538, 3212569, 5159663, 5159663, 5159663, 2696866, 5159663, 5159663, 5159663, 2696866, 5527957, 6318346, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,120155636853,19523061813,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 173983113, 173983113, 133626154, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102108434, 137356728, 165603660],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2188263, 2188263, 2915050, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5205053, 6406264, 3978450, 3872792, 2833107, 2311701]⟩,
⟨67524,129127352196,17492982751,129511539,3005428,95169554,4166189,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160358839, 160358839, 123162150, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 73292766, 62949534, 99609600, 99852860, 137356728, 165603660],[6138183, 6138183, 6138183, 6138183, 6138183, 6138183, 7090910, 7090910, 2399064, 2399064, 3180964, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5474484, 6406264, 3978450, 3968164, 2833107, 2311701]⟩,
⟨52162,89360034398,17274098533,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 146139034, 77621338, 77621338, 77621338, 146139034, 72621191, 68808279, 99609600, 99609600, 138063559, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5719223, 5719223, 2423538, 2423538, 3212569, 5159663, 5159663, 5159663, 2640202, 5159663, 5159663, 5159663, 2640202, 5527957, 5843290, 3978450, 3978450, 2817581, 2311701]⟩,
⟨53724,86379205088,18477902042,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 166968484, 146945235, 128238629, 81568127, 81568127, 81568127, 153569716, 81568127, 81568127, 81568127, 153569716, 76313739, 70271873, 100947123, 100947123, 138240135, 166208029],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5457022, 5457022, 2288967, 2622493, 3038794, 4897877, 4897877, 4897877, 2512150, 4897877, 4897877, 4897877, 2512150, 5250136, 5715019, 3921896, 3921896, 2813703, 2301634]⟩,
⟨51492,89244822074,17295122956,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 159030565, 159030565, 122141980, 77690259, 77690259, 77690259, 146268792, 77690259, 77690259, 77321941, 146268792, 72685672, 68480982, 99632956, 99632956, 138024072, 165627016],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5782063, 5782063, 2421189, 2421189, 3209535, 5154894, 5154894, 5154894, 2637351, 5154894, 5154894, 5180379, 2637351, 5522823, 5873005, 3977463, 3977463, 2818448, 2311312]⟩,
⟨54930,86380889755,18519092863,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 167244906, 167244906, 128450932, 81703166, 81703166, 81703166, 153823956, 81703166, 81703166, 81703166, 153823956, 76440079, 70276544, 100951032, 100951032, 138240698, 166208414],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5456185, 5456185, 2284363, 2284363, 3032848, 4889843, 4889843, 4889843, 2507915, 4889843, 4889843, 4889843, 2507915, 5241395, 5714647, 3921730, 3921730, 2813690, 2301628]⟩,
⟨51440,89360034398,17274094155,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 146139034, 77621338, 77621338, 77621338, 146139034, 72621191, 67883344, 99609600, 99609600, 137951970, 165603660],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5904143, 5904143, 2423538, 2423538, 3212569, 5159663, 5159663, 5159663, 2640202, 5159663, 5159663, 5159663, 2640202, 5527957, 5927265, 3978450, 3978450, 2820032, 2311701]⟩,
⟨59598,87202533304,23144750490,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 198288892, 198288892, 152293994, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 102863510, 102863510, 138322757, 166264554],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5337373, 5337373, 1894628, 1894628, 2533399, 4589296, 4589296, 4589296, 2410893, 4589296, 4589296, 4589296, 2410893, 4589296, 5660490, 3840865, 3840865, 2811888, 2300692]⟩,
⟨49350,86137646259,17971911821,0,0,0,0,[101399615, 101399615, 101399615, 101399615, 101399615, 101399615, 110940436, 110940436, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 100384911, 100384911, 141187041, 166378971],[3902763, 3902763, 3902763, 3902763, 3902763, 3902763, 3551908, 3551908, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4186125, 3945668, 3945668, 2748973, 2298787]⟩,
⟨29424,124520747217,44665611533,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 167426494, 167426494, 167426494, 202924353, 167426494, 167426494, 167426494, 202924353, 156641352, 136937240, 130043569, 130043569, 146283005, 171710433],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1445339, 2230868, 2281338, 2281338, 2281338, 1838628, 2281338, 2281338, 2281338, 1838628, 2460986, 2842321, 2993742, 2993742, 2637039, 2215719]⟩,
⟨50208,86137646259,17971904499,0,0,0,0,[101399615, 101399615, 101399615, 101399615, 101399615, 101399615, 110940436, 110940436, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 100384911, 100384911, 141187041, 166378971],[3902763, 3902763, 3902763, 3902763, 3902763, 3902763, 3551908, 3551908, 2345533, 2345533, 3111838, 5001369, 5001369, 5001369, 2564176, 5001369, 5001369, 5001369, 2564176, 5357528, 4186125, 3945668, 3945668, 2748973, 2298787]⟩,
⟨47855,120468277679,28876256208,0,0,0,0,[193801122, 193801122, 193801122, 193801122, 193801122, 193801122, 128243799, 128243799, 236753825, 236753825, 181836649, 115659982, 115659982, 115659982, 202924353, 115659982, 115659982, 115659982, 202924353, 108209493, 94597685, 112500474, 112500474, 141174932, 168215825],[1948844, 1948844, 1948844, 1948844, 1948844, 1948844, 3038649, 3038649, 1559976, 1559976, 2093386, 3391067, 3391067, 3391067, 1838628, 3391067, 3391067, 3391067, 1838628, 3646886, 4191196, 3497653, 3497653, 2749239, 2268190]⟩,
⟨66114,100370656656,26635762834,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 106989999, 110011232, 138851659, 166626394],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4698683, 4698683, 1838628, 1838628, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 4316603, 4316603, 2246595, 4316603, 5317465, 3689298, 3584225, 2800270, 2294665]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 107167221614684496 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 107167221614684496 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 107167221614684496 ≤ 109585216805051050 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80

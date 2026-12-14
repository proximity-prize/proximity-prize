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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12228730836,0,228520089],
![0,0,0,0],
![445671524068,85691300461,3822268816,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1026115999],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254628857],
![0,0,0,0],
![204728986164,388304917874,60490271985,1932697284],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069180878485,68102479145,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244198784,105021936321,17709998339,491826744]
  | some i => match i.val with
    | 1 => ![448875089306,132945856990,16628766239,401976952]
    | 3 => ![414177908540,122794857536,18925688639,437366530]
    | 4 => ![414177908540,132945856990,16628766239,437366530]
    | 5 => ![1379631211824,104726611811,17484815639,524484564]
    | 7 => ![1510346136990,105721166681,18242680439,476911397]
    | 9 => ![1353570014760,104926599404,20647662527,535429955]
    | 10 => ![1509145258740,105702129349,18228175444,477317571]
    | 12 => ![1289118852600,105543066346,20338341456,562498636]
    | 13 => ![1519429815210,105865194875,19200292419,473839315]
    | 15 => ![1955314142071,104726611811,17484815639,498132177]
    | 16 => ![2573071422318,134945208149,38051347742,273903814]
    | 17 => ![1644122407595,104726611811,17484815639,498132177]
    | 18 => ![1612227108520,105631767939,18174576948,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132945076987,16627687820,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 89934709, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 3508407, 3508407, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6427252, 10401654, 4696508, 4425922, 2830296, 2311258]⟩,
⟨67524,122794077533,18924610220,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92486845, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4297013, 2832564, 2311258]⟩,
⟨67524,132945076987,16627687820,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 89934709, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4425922, 2832564, 2311258]⟩,
⟨52162,104725831808,17483793685,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 90885875, 90885875, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3105630, 5746776, 5746776, 5746776, 3105630, 6157655, 8095053, 4377878, 4377878, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654307,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 148086823, 148086823, 113736775, 72344022, 72344022, 72344022, 134841962, 72344022, 72344022, 72344022, 134841962, 67683824, 53317536, 91727947, 91727947, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2602980, 2602980, 3453996, 5548964, 5548964, 5548964, 2887791, 5548964, 5548964, 5548964, 2887791, 5944241, 7596650, 4335345, 4335345, 2792883, 2290671]⟩,
⟨51492,104925819401,20646643543,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 124034295, 80229210, 80229210, 80229210, 124034295, 80229210, 80229210, 80229210, 124034295, 75061070, 49449007, 91044509, 94400149, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2645980, 2645980, 3155935, 4978270, 4978270, 4978270, 3155935, 4978270, 4978270, 4978270, 3155935, 5335788, 8206386, 4369865, 4200371, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 147989475, 147989475, 113662008, 72296465, 72296465, 72296465, 134759176, 72296465, 72296465, 72296465, 134759176, 67639331, 53287903, 91711830, 91711830, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2604601, 2604601, 3456595, 5552750, 5552750, 5552750, 2889609, 5552750, 5552750, 5552750, 2889609, 5948280, 7600880, 4336159, 4336159, 2792961, 2290712]⟩,
⟨51440,105542286343,20337315124,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 78897140, 78897140, 78897140, 119591226, 78897140, 78897140, 78897140, 119591226, 74112233, 47858641, 90097255, 94056459, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2760718, 2760718, 3280342, 5070419, 5070419, 5070419, 3280342, 5070419, 5070419, 5070419, 3280342, 5408199, 8482084, 4417711, 4217731, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230431,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 154513750, 154513750, 118672920, 75483734, 75483734, 75483734, 135468169, 75483734, 75483734, 75483734, 135468169, 70621285, 53541682, 92791960, 92791960, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2495947, 2495947, 3306055, 5306549, 5306549, 5306549, 2874039, 5306549, 5306549, 5306549, 2874039, 5686109, 7564654, 4281601, 4281601, 2792289, 2290363]⟩,
⟨49350,104725831808,17483805615,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 64297355, 90885875, 90885875, 140488309, 166554826],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3728832, 3728832, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 6266660, 4377878, 4377878, 2763792, 2295418]⟩,
⟨29424,134944428146,38050423512,0,0,0,0,[208582312, 208582312, 208582312, 208582312, 208582312, 202924353, 177379802, 177379802, 202924353, 202924353, 170456466, 137290473, 137290473, 137290473, 202924353, 137290473, 137290473, 137290473, 202924353, 128446608, 79540835, 108967810, 113737577, 142327365, 169004244],[1791681, 1791681, 1791681, 1791681, 1791681, 1838276, 2146817, 2146817, 1838276, 1838276, 2230441, 2834019, 2834019, 2834019, 1838276, 2834019, 2834019, 2834019, 1838276, 3032389, 5025890, 3619820, 3453968, 2723404, 2254626]⟩,
⟨50208,104725831808,17483798293,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 56618538, 90885875, 90885875, 139561895, 166554826],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3728832, 3728832, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 7143418, 4377878, 4377878, 2784137, 2295418]⟩,
⟨47855,105630987936,18173569143,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 147629753, 147629753, 113385727, 72120732, 72120732, 72120732, 135782908, 72120732, 72120732, 72120732, 135782908, 67474918, 55831499, 91652276, 91652276, 139466943, 167047331],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3544218, 3544218, 2610592, 2610592, 3466202, 5566740, 5566740, 5566740, 2867127, 5566740, 5566740, 5566740, 2867127, 5963204, 7244674, 4339167, 4339167, 2786222, 2287216]⟩,
⟨54277,105021156318,17708941496,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 144511775, 144511775, 110990991, 70597523, 70597523, 70597523, 131801717, 70597523, 70597523, 70597523, 131801717, 66049830, 52229301, 91136078, 91136078, 139032354, 166750013],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 3915593, 3915593, 2675433, 2675433, 3549471, 5688001, 5688001, 5688001, 2954558, 5688001, 5688001, 5688001, 2954558, 6092562, 7757635, 4365240, 4365240, 2795766, 2292167]⟩]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 102165507408109159 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 102165507408109159 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 102165507408109159 ≤ 104489970736744045 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12228730836,0,228520089],
![0,0,0,0],
![61453573246,59842451682,1966085919,124991918],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1076095999],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11335209055,0,289192049],
![0,0,0,0],
![495913627716,360824600372,52912761640,2252632680],
![2828387279848,0,0,0],
![40151268481720,0,0,0],
![0,1143305656991,73021092887,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164846080,108092362209,16870609855,561190971]
  | some i => match i.val with
    | 1 => ![448875089306,132945856990,16628765954,401976795]
    | 3 => ![414177909986,122794857538,18925688317,437367146]
    | 4 => ![414177909986,132945856990,16628765954,437367146]
    | 5 => ![1379631216054,104726700704,17484815755,524484564]
    | 7 => ![1510346136990,105721166681,18242680555,476911397]
    | 9 => ![1353569987976,104926599404,20647662743,535429955]
    | 10 => ![1509145258740,105702129349,18228175643,477317571]
    | 12 => ![1289118834180,105543155239,20338341743,562498636]
    | 13 => ![1519429815210,105865194875,19200292643,473839315]
    | 15 => ![1680241353150,104726700704,17484815755,498132571]
    | 16 => ![2273747631660,125165397205,35715761765,332336399]
    | 17 => ![1447600885262,104726700704,17484815755,498132571]
    | 18 => ![1413419735520,104681521686,18112182743,510293804]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132945076987,16627687535,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75838149, 79452844, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 5282031, 5031977, 2941379, 2394806]⟩,
⟨67524,122794077535,18924609898,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 54858333, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 75229576, 82004980, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7376706, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5324131, 4870956, 2943647, 2394806]⟩,
⟨67524,132945076987,16627687535,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 75229576, 79452844, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5324131, 5031977, 2943647, 2394806]⟩,
⟨52162,104725920701,17483793801,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 99344049, 63773390, 63773390, 63773390, 99344049, 63773390, 63773390, 63773390, 99344049, 59665286, 47796436, 80404006, 80404010, 133716334, 161538071],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 3988915, 6320454, 6320454, 6320454, 3988915, 6320454, 6320454, 6320454, 3988915, 6768670, 8493867, 4966179, 4966178, 2912511, 2378966]⟩,
⟨53724,105720386678,18241654423,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 104168822, 66258193, 66258193, 66258193, 108355132, 66258193, 66258193, 66258193, 108355132, 61990025, 51021891, 81246078, 81246082, 134105471, 161823079],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 3786688, 6073649, 6073649, 6073649, 3641124, 6073649, 6073649, 6073649, 3641124, 6503548, 7947887, 4916094, 4916094, 2903965, 2374219]⟩,
⟨51492,104925819401,20646643759,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 74143381, 74143381, 74143381, 97547466, 74143381, 74143381, 74143381, 97547466, 69367271, 47153362, 83125625, 83918285, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5405720, 5405720, 5405720, 4064865, 5405720, 5405720, 5405720, 4064865, 5791431, 8615674, 4804303, 4757157, 2914215, 2379537]⟩,
⟨54930,105701349346,18227152225,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 104094055, 66210636, 66210636, 66210636, 108272346, 66210636, 66210636, 66210636, 108272346, 61945532, 50992258, 81229961, 81229966, 134101896, 161820633],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 3789288, 6077965, 6077965, 6077965, 3644002, 6077965, 6077965, 6077965, 3644002, 6508116, 7952556, 4917053, 4917052, 2904044, 2374260]⟩,
⟨51440,105542375236,20337315411,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 73129213, 73129213, 73129213, 93104397, 73129213, 73129213, 73129213, 93104397, 68418433, 45562996, 81995181, 83574595, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5486456, 5486456, 5486456, 4265820, 5486456, 5486456, 5486456, 4265820, 5877559, 8921313, 4871539, 4777599, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230655,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 108981339, 69397905, 69397905, 69397905, 108981339, 69397905, 69397905, 69397905, 108981339, 64927486, 51246037, 82310091, 82310096, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3619350, 5788650, 5788650, 5788650, 3619350, 5788650, 5788650, 5788650, 3619350, 6201966, 7912568, 4852809, 4852809, 2903371, 2373911]⟩,
⟨49350,104725920701,17483805731,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 130542878, 130542878, 100262302, 63773390, 63773390, 63773390, 120067201, 63773390, 63773390, 63773390, 120067201, 59665286, 55214144, 80404006, 80404010, 134611247, 161538071],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3728832, 3728832, 2982203, 2982203, 3950096, 6320454, 6320454, 6320454, 3267015, 6320454, 6320454, 6320454, 3267015, 6768670, 7325916, 4966179, 4966178, 2892858, 2378966]⟩,
⟨29424,125164617202,35714837535,0,0,0,0,[184318056, 184318056, 170456466, 184318056, 170456466, 170456466, 156745315, 146945235, 189299701, 189299701, 160981740, 123546985, 123546985, 123546985, 160981740, 123546985, 123546985, 123546985, 160981740, 115588434, 69859219, 99265127, 100660617, 136378108, 163377868],[2063013, 2063013, 2230441, 2063013, 2230441, 2230441, 2458783, 2621991, 2002842, 2002842, 2388231, 3169580, 3169580, 3169580, 2388231, 3169580, 3169580, 3169580, 2388231, 3392421, 5746776, 3992251, 3933257, 2854056, 2348326]⟩,
⟨50208,104725920701,17483798409,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 122329315, 122329315, 100262302, 63773390, 63773390, 63773390, 104029672, 63773390, 63773390, 63773390, 104029672, 59665286, 49473623, 80404006, 80404010, 133918679, 161538071],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3969925, 3969925, 3203675, 3203675, 3950096, 6320454, 6320454, 6320454, 3791527, 6320454, 6320454, 6320454, 3791527, 6768670, 8202124, 4966179, 4966178, 2908067, 2378966]⟩,
⟨47855,104680741683,18111174938,0,0,0,0,[114576823, 114576823, 114576823, 114576823, 114576823, 114576823, 97436901, 97436901, 119558468, 119558468, 101673325, 65830331, 65830331, 65830331, 101673325, 65830331, 65830331, 65830331, 101673325, 61589725, 48630185, 81101080, 81101085, 133816922, 161625673],[3424786, 3424786, 3424786, 3424786, 3424786, 3424786, 4069539, 4069539, 3281259, 3281259, 3890445, 6112487, 6112487, 6112487, 3890445, 6112487, 6112487, 6112487, 3890445, 6546791, 8348145, 4924718, 4924718, 2910302, 2377507]⟩,
⟨47901,108091582206,16869586486,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 115403567, 115403567, 97096292, 61759600, 61759600, 61759600, 98139970, 61759600, 61759600, 61759600, 98139970, 57781219, 47365444, 79721555, 79721559, 133664337, 160855620],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4225455, 4225455, 3397598, 3397598, 4083939, 6527205, 6527205, 6527205, 4039817, 6527205, 6527205, 6527205, 4039817, 6993833, 8575503, 5013389, 5013388, 2913653, 2390331]⟩]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 97908463164889628 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 97908463164889628 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 97908463164889628 ≤ 100186915258599958 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12228730836,0,228520089],
![0,0,0,0],
![61453573246,60736633911,1545619981,124991918],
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
![495913627716,409555651056,59240470798,1863150676],
![4057326637270,0,0,0],
![40621420352638,0,0,0],
![0,1068668682292,71628929167,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244198784,105021936321,17709998268,491826744]
  | some i => match i.val with
    | 1 => ![448875089306,132945856990,16628766061,401977560]
    | 3 => ![414177913888,122794857536,18925688461,442514219]
    | 4 => ![414177913888,132945856990,16628766061,437366533]
    | 5 => ![1379631216054,104726611811,17484815461,524484564]
    | 7 => ![1510346136990,105721166681,18242680287,476911397]
    | 9 => ![1353569987976,104926599404,20647662498,535429955]
    | 10 => ![1509145258740,105702129349,18228175861,477317571]
    | 12 => ![1289118834180,105543066346,20338341318,562498636]
    | 13 => ![1519429815210,105865194875,19200292861,473839315]
    | 15 => ![1955314142071,104726611811,17484815461,498132099]
    | 16 => ![2503274934660,132459048250,38935279561,273903814]
    | 17 => ![1514112196988,104726611811,17484815461,498132099]
    | 18 => ![1571218888706,105631767939,18174577261,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132945076987,16627687642,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81610458, 86016431, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7255211, 11063389, 4894422, 4632365, 2830296, 2311258]⟩,
⟨67524,122794077533,18924610042,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 53748584, 56909178, 66513043, 54424538, 36044806, 81100506, 88568567, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7535119, 7106025, 6050515, 7438629, 11330475, 4924752, 4494926, 2832564, 2311258]⟩,
⟨67524,132945076987,16627687642,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81100506, 86016431, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4924752, 4632365, 2832564, 2311258]⟩,
⟨52162,104725831808,17483793507,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4575791, 4575791, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654155,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 87809669, 87809669, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 3876573, 6206881, 6206881, 6206881, 3641124, 6206881, 6206881, 6206881, 3641124, 6649343, 7947887, 4533258, 4533258, 2792883, 2290671]⟩,
⟨51492,104925819401,20646643514,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 87716986, 90481871, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5515466, 5515466, 5515466, 4064865, 5515466, 5515466, 5515466, 4064865, 5908506, 8615674, 4537940, 4398284, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152443,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 87793553, 87793553, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 3879733, 6211763, 6211763, 6211763, 3644002, 6211763, 6211763, 6211763, 3644002, 6654473, 7952556, 4534072, 4534072, 2792961, 2290712]⟩,
⟨51440,105542286343,20337314986,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 86769732, 90138181, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5596203, 5596203, 5596203, 4265820, 5596203, 5596203, 5596203, 4265820, 5994634, 8921313, 4587560, 4415644, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230873,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 88873683, 88873683, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3690413, 5913787, 5913787, 5913787, 3619350, 5913787, 5913787, 5913787, 3619350, 6334384, 7912568, 4479514, 4479514, 2792289, 2290363]⟩,
⟨49350,104725831808,17483805437,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 86967597, 86967597, 140488309, 166554826],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 6502349, 4575791, 4575791, 2763792, 2295418]⟩,
⟨29424,132458268247,38934355331,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 172568235, 170456466, 202924353, 170456466, 176804659, 132724203, 132724203, 132724203, 170456466, 132724203, 132724203, 132724203, 176804659, 124174482, 75522923, 104614471, 110801446, 142119582, 168862092],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2204934, 2230441, 1838276, 2230441, 2153764, 2934299, 2934299, 2934299, 2230441, 2934299, 2934299, 2934299, 2153764, 3152010, 5303838, 3771192, 3556062, 2727967, 2256993]⟩,
⟨50208,104725831808,17483798115,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 104378338, 104378338, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 108614762, 62394813, 62394813, 62394813, 108614762, 58375513, 51114824, 86967597, 86967597, 139174856, 166554826],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3779403, 3779403, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3632096, 6461990, 6461990, 6461990, 3632096, 6917374, 7933244, 4575791, 4575791, 2792637, 2295418]⟩,
⟨47855,105630987936,18173569456,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 87733999, 87733999, 139344862, 166963811],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3642516, 3642516, 2942512, 2942512, 3891413, 6229805, 6229805, 6229805, 3495208, 6229805, 6229805, 6229805, 3495208, 6673429, 7711206, 4537080, 4537080, 2788903, 2288607]⟩,
⟨54277,105021156318,17708941425,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 87217800, 87217800, 139032354, 166750013],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 3915593, 3915593, 3161358, 3161358, 3992650, 6386190, 6386190, 6386190, 3746838, 6386190, 6386190, 6386190, 3746838, 6837735, 8122481, 4563154, 4563154, 2795766, 2292167]⟩]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 100997228157682716 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 100997228157682716 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 100997228157682716 ≤ 103321691486317602 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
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
![495913627716,361467629097,53679821792,2193884567],
![2801707203696,0,0,0],
![40177948557872,0,0,0],
![0,1144474564722,72131569015,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633241105,530133154]
  | some i => match i.val with
    | 1 => ![448875091898,133499797137,16503422893,401976795]
    | 3 => ![414177910876,123307650782,18809655793,437367245]
    | 4 => ![414177910876,133499797137,16503422893,437367245]
    | 5 => ![1065610857602,96815636530,16816542793,566026211]
    | 7 => ![1158599394702,96822735319,16822395105,518971415]
    | 9 => ![1046187356944,94958460477,17789606609,577948744]
    | 10 => ![1158196345492,96815636530,16816542793,519175740]
    | 12 => ![1003426657944,96165497884,17355714793,604195839]
    | 13 => ![1179585771490,97199379795,21031832597,508376025]
    | 15 => ![1660534591146,96815636530,16816542793,519175740]
    | 16 => ![2060845882084,127770100331,35568370422,277685583]
    | 17 => ![1380147108964,96815636530,16816542793,519175740]
    | 18 => ![1346213282424,97715717603,17439641205,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133499017134,16502344474,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 75370193, 80441204, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 4071031, 4071031, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 5314403, 4963966, 2941379, 2394806]⟩,
⟨67524,123306870779,18808577374,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 83003685, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5356503, 4811556, 2943647, 2394806]⟩,
⟨67524,133499017134,16502344474,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74761620, 80441204, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5356503, 4963966, 2943647, 2394806]⟩,
⟨52162,96814856527,16815520839,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 80789110, 80789115, 133415305, 160934816],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 3052707, 3052707, 4302751, 6461990, 6461990, 6461990, 4302751, 6461990, 6461990, 6461990, 4302751, 6917374, 8975339, 4943274, 4943273, 2919122, 2389012]⟩,
⟨53724,96821955316,16821368973,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 80795613, 80795617, 133692131, 160941318],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 3051607, 3051607, 4040445, 6460020, 6460020, 6460020, 4012608, 6460020, 6460020, 6460020, 4012608, 6915305, 8531866, 4942887, 4942887, 2913043, 2388904]⟩,
⟨51492,94957680474,17788587625,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 81000514, 81870297, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 3025777, 3025777, 4370385, 6134739, 6134739, 6134739, 4370385, 6134739, 6134739, 6134739, 4370385, 6573234, 9074280, 4930700, 4878967, 2920392, 2382741]⟩,
⟨54930,96814856527,16815519375,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 80789110, 80789115, 133690931, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 4013783, 6461990, 6461990, 6461990, 4013783, 6917374, 8533750, 4943274, 4943273, 2913069, 2389012]⟩,
⟨51440,96164717881,17354688461,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 80250510, 81388195, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 3142451, 3142451, 4519279, 6280496, 6280496, 6280496, 4519279, 6280496, 6280496, 6280496, 4519279, 6726688, 9295030, 4976797, 4907641, 2923188, 2384192]⟩,
⟨59598,97198599792,21030770609,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 83340265, 85472770, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2737576, 2737576, 3951448, 5255932, 5255932, 5255932, 3951448, 5255932, 5255932, 5255932, 3951448, 5631612, 8437567, 4791537, 4664700, 2911671, 2378217]⟩,
⟨49350,96814856527,16815532769,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 80789110, 80789115, 135186386, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 6732231, 4943274, 4943273, 2880227, 2389012]⟩,
⟨29424,127769320328,35567446192,0,0,0,0,[200823016, 200823016, 200823016, 200823016, 200823016, 200823016, 149767404, 149767404, 202924353, 202924353, 160981740, 123876216, 123876216, 123876216, 160981740, 123876216, 123876216, 123876216, 160981740, 115896457, 69859219, 98797171, 101624479, 136378108, 163377868],[1863657, 1863657, 1863657, 1863657, 1863657, 1863657, 2574992, 2574992, 1838276, 1838276, 2388231, 3160361, 3160361, 3160361, 2388231, 3160361, 3160361, 3160361, 2388231, 3383797, 5746776, 4012034, 3892510, 2854056, 2348326]⟩,
⟨50208,96814856527,16815525447,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 80789110, 80789115, 134351676, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3841036, 3841036, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3442881, 6461990, 6461990, 6461990, 3442881, 6917374, 7633038, 4943274, 4943273, 2898558, 2389012]⟩,
⟨47855,97714937600,17438633400,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 81481442, 81481446, 134250655, 161627147],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3939929, 3939929, 2952337, 2952337, 3905940, 6252245, 6252245, 6252245, 3524222, 6252245, 6252245, 6252245, 3524222, 6697006, 7758267, 4902095, 4902095, 2900777, 2377482]⟩,
⟨54277,104833708572,17632184262,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 81696553, 81696557, 133626316, 161495273],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2923803, 2923803, 4077038, 6187077, 6187077, 6187077, 4077038, 6187077, 6187077, 6187077, 4077038, 6628536, 8635196, 4889301, 4889301, 2914488, 2379679]⟩]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 96090475699230100 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 96090475699230100 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 96090475699230100 ≤ 98414939027864986 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248299458750,32668639062,0,309301182],
![0,0,0,0],
![605691748246,81783989525,4942660830,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,908571039],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,258813547],
![0,0,0,0],
![204728986164,388411157705,59758815055,1965458691],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069895337368,68684173375,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![785834706972,92064222137,15658136855,603224062]
  | some i => match i.val with
    | 1 => ![448875089306,137235448051,15658136855,401976795]
    | 3 => ![414177904920,126765816022,18027157745,437366520]
    | 4 => ![414177904920,136931420520,15726931055,437366520]
    | 5 => ![762962006540,95754105195,15658136855,623822652]
    | 7 => ![831364671188,97673601561,16012636955,566828747]
    | 9 => ![749697951040,93656905663,15658136855,637268814]
    | 10 => ![822465020652,89971904140,17708746786,573821593]
    | 12 => ![725478090730,95091247182,16077336320,661821048]
    | 13 => ![850029486592,115394021190,17186351255,554514620]
    | 15 => ![1085883963102,89595579479,17160829955,507203395]
    | 16 => ![1458678224742,115210589067,27113660855,332336399]
    | 17 => ![880383630582,88193899072,16364423555,534895856]
    | 18 => ![859881892592,90266171050,16364423555,548146658]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137234668048,15657058436,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 138260331, 138260331, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 84937980, 89288382, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 7551015, 7551015, 2812720, 2812720, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4696508, 4458568, 2830296, 2311258]⟩,
⟨67524,126765036019,18026079326,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 154159801, 154159801, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 91920627, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2501842, 2501842, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4325612, 2832564, 2311258]⟩,
⟨67524,136930640517,15725852636,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 138722035, 138722035, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 89364820, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2802581, 2802581, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4454707, 2832564, 2311258]⟩,
⟨52162,95753325192,15657114901,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 111467888, 67543525, 67543525, 67543525, 111467888, 63192562, 44950949, 88365374, 89288382, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5760019, 5760019, 2812720, 2812720, 3716423, 5956976, 5956976, 5956976, 3532888, 5956976, 5956976, 5956976, 3532888, 6380087, 9047660, 4505189, 4458568, 2815050, 2311258]⟩,
⟨53724,97672821558,16011610823,0,0,0,0,[103713156, 103713156, 103713156, 103713156, 103713156, 103713156, 74428796, 74428796, 140639526, 140639526, 108016921, 68705820, 68705820, 68705820, 116183363, 68705820, 68705820, 68705820, 116183363, 64279985, 46638820, 89370704, 89682271, 138357888, 165997549],[3804211, 3804211, 3804211, 3804211, 3804211, 3804211, 5382998, 5382998, 2760471, 2760471, 3652884, 5851472, 5851472, 5851472, 3375763, 5851472, 5851472, 5851472, 3375763, 6268443, 8713135, 4454410, 4438672, 2810578, 2304699]⟩,
⟨51492,93656125660,15657117871,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 110553505, 67543525, 67543525, 67543525, 110553505, 63192562, 44623651, 88170429, 89288382, 138114767, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5843020, 5843020, 2812720, 2812720, 3716423, 5956976, 5956976, 5956976, 3564683, 5956976, 5956976, 5956976, 3564683, 6380087, 9115225, 4515036, 4458568, 2815917, 2311258]⟩,
⟨54930,89971124137,17707723368,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 152022814, 152022814, 115569839, 74266837, 74266837, 74266837, 115569839, 74266837, 74266837, 74266837, 115569839, 69482777, 46419213, 89239902, 91566837, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5431840, 5431840, 2537431, 2537431, 3392942, 5395892, 5395892, 5395892, 3392942, 5395892, 5395892, 5395892, 3392942, 5780946, 8754731, 4461017, 4343482, 2811160, 2300154]⟩,
⟨51440,95090467179,16076309988,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 141073751, 141073751, 108350425, 68917950, 68917950, 68917950, 108883860, 68917950, 68917950, 68917950, 108883860, 64478450, 44026014, 87814464, 89754159, 138042665, 166069437],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5994577, 5994577, 2750935, 2750935, 3641287, 5832217, 5832217, 5832217, 3622739, 5832217, 5832217, 5832217, 3622739, 6248067, 9238597, 4533016, 4435041, 2817501, 2303501]⟩,
⟨59598,115393241187,17185289267,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 148516802, 148516802, 114066995, 72554063, 72554063, 72554063, 117470044, 72554063, 72554063, 72554063, 117470044, 67880335, 47099379, 89645022, 90986398, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5290518, 5290518, 2595819, 2595819, 3442513, 5532243, 5532243, 5532243, 3339736, 5532243, 5532243, 5532243, 3339736, 5926403, 8625899, 4440554, 4372801, 2809358, 2299219]⟩,
⟨49350,89594799476,17159819931,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 91974580, 91974580, 148345519, 148345519, 113935442, 72470387, 72470387, 72470387, 133729147, 72470387, 72470387, 72470387, 133729147, 67802050, 52919211, 90958041, 90958041, 139115589, 166806957],[3404045, 3404045, 3404045, 3404045, 3404045, 3404045, 4322887, 4322887, 2598671, 2598671, 3447088, 5538904, 5538904, 5538904, 2912230, 5538904, 5538904, 5538904, 2912230, 5933509, 7653509, 4374233, 4374233, 2793938, 2291219]⟩,
⟨29424,115209809064,27112736625,0,0,0,0,[181970822, 181970822, 181970822, 170456466, 170456466, 181970822, 117673898, 117673898, 202924353, 202924353, 159428465, 105102620, 105102620, 105102620, 159428465, 105102620, 105102620, 105102620, 159428465, 98332206, 62118104, 98590479, 102016742, 140225393, 167566212],[2091364, 2091364, 2091364, 2230441, 2230441, 2091364, 3334028, 3334028, 1838276, 1838276, 2414099, 3754219, 3754219, 3754219, 2414099, 3754219, 3754219, 3754219, 2414099, 4031690, 6490399, 4020772, 3875927, 2769566, 2278575]⟩,
⟨50208,88193119069,16363406209,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 119562579, 69859219, 69859219, 69859219, 119562579, 65359085, 47848387, 90073145, 90073145, 138503817, 166388423],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5145762, 5145762, 2708621, 2708621, 3589831, 5746776, 5746776, 5746776, 3281144, 5746776, 5746776, 5746776, 3281144, 6157655, 8484027, 4418929, 4418929, 2807373, 2298189]⟩,
⟨47855,90265391047,16363415750,0,0,0,0,[107270669, 107270669, 107270669, 107270669, 107270669, 107270669, 76394674, 76394674, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 118149240, 69859219, 69859219, 69859219, 118149240, 65359085, 47342492, 89789826, 90073145, 138442783, 166346668],[3678832, 3678832, 3678832, 3678832, 3678832, 3678832, 5243533, 5243533, 2708621, 2708621, 3589831, 5746776, 5746776, 5746776, 3320718, 5746776, 5746776, 5746776, 3320718, 6157655, 8579850, 4433240, 4418929, 2808714, 2298885]⟩,
⟨47901,92063442134,15657113486,0,0,0,0,[98033267, 98033267, 98033267, 98033267, 98033267, 98033267, 71290095, 71290095, 138260331, 138260331, 106189602, 67543525, 67543525, 67543525, 113044662, 67543525, 67543525, 67543525, 113044662, 63192562, 45515344, 88701539, 89288382, 138222346, 165603660],[4044328, 4044328, 4044328, 4044328, 4044328, 4044328, 5632866, 5632866, 2812720, 2812720, 3716423, 5956976, 5956976, 5956976, 3478061, 5956976, 5956976, 5956976, 3478061, 6380087, 8931150, 4488209, 4458568, 2813555, 2311258]⟩]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 95349296197796580 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 95349296197796580 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 95349296197796580 ≤ 97627748291506910 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![162675148012,56667550477,2918933599,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1133455420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11604341710,0,288576200],
![0,0,0,0],
![495913627716,411361347041,59240470798,1858731773],
![4025502848725,0,0,0],
![40653244141183,0,0,0],
![0,1068966759317,71245028571,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910451817,98531430442,15639352973,600015913]
  | some i => match i.val with
    | 1 => ![448875099673,137318460612,15639352932,401976795]
    | 3 => ![414177909986,126842662374,18009769299,437366651]
    | 4 => ![414177909986,137318460612,15639352932,437366651]
    | 5 => ![1065610857602,95944413892,16111501932,587663413]
    | 7 => ![1158599394702,96822735319,16822394743,518971415]
    | 9 => ![1046187356944,94958843447,17789606743,602945413]
    | 10 => ![1158196345492,96815504895,16816542943,519175213]
    | 12 => ![1003426657944,96165497884,17355714597,636586513]
    | 13 => ![1179585778577,115674324409,17127108075,508376025]
    | 15 => ![1378921089206,95944413892,16111501932,543690527]
    | 16 => ![1857232449944,119495205719,29520797143,313394476]
    | 17 => ![1128507186574,95944413892,16111501932,543690527]
    | 18 => ![1095409615944,95688658062,16604165607,564220213]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137317680609,15638274513,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 81142737, 86442987, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 4071031, 4071031, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4922241, 4606994, 2830296, 2311258]⟩,
⟨67524,126841882371,18008690880,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80632784, 89076783, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4952571, 4469256, 2832564, 2311258]⟩,
⟨67524,137317680609,15638274513,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80632784, 86442987, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4952571, 4606994, 2832564, 2311258]⟩,
⟨52162,95943633889,16110479978,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 86146128, 86967597, 138473479, 166128270],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 3052707, 3052707, 4302751, 6461990, 6461990, 6461990, 4302751, 6461990, 6461990, 6461990, 4302751, 6917374, 8975339, 4624650, 4575791, 2808040, 2302522]⟩,
⟨53724,96821955316,16821368611,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 132492066, 132492066, 98783586, 64725610, 64725610, 64725610, 98783586, 64725610, 64725610, 64725610, 98783586, 60556166, 47595822, 87512803, 87757478, 138750305, 166557054],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2939397, 2939397, 4012608, 6222692, 6222692, 6222692, 4012608, 6222692, 6222692, 6222692, 4012608, 6665956, 8531866, 4548253, 4535894, 2801960, 2295381]⟩,
⟨51492,94958063444,17788587759,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 67896796, 67896796, 67896796, 91034230, 67896796, 67896796, 67896796, 91034230, 63523074, 44821994, 85860655, 88832158, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 3025777, 3025777, 4370385, 5924909, 5924909, 5924909, 4370385, 5924909, 5924909, 5924909, 4370385, 6346154, 9074280, 4641630, 4481612, 2809309, 2299194]⟩,
⟨54930,96814724892,16815519525,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 132452790, 132452790, 98755801, 64706423, 64706423, 64706423, 98755801, 64706423, 64706423, 64706423, 98755801, 60538215, 47585877, 87506879, 87750976, 138749105, 166556233],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2940260, 2940260, 4013783, 6224662, 6224662, 6224662, 4013783, 6224662, 6224662, 6224662, 4013783, 6668025, 8533750, 4548552, 4536223, 2801986, 2295395]⟩,
⟨51440,96164717881,17354688265,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 66474199, 66474199, 66474199, 88086434, 66474199, 66474199, 66474199, 88086434, 62192117, 43766851, 85232190, 88350055, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 3142451, 3142451, 4519279, 6054041, 6054041, 6054041, 4519279, 6054041, 6054041, 6054041, 4519279, 6482800, 9295030, 4679009, 4505963, 2812105, 2300644]⟩,
⟨59598,115673544406,17126046087,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 134537122, 134537122, 100230323, 65724670, 65724670, 65724670, 100230323, 65724670, 65724670, 65724670, 100230323, 61490870, 48113672, 87821245, 88096048, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2894486, 2894486, 3951448, 6122078, 6122078, 6122078, 3951448, 6122078, 6122078, 6122078, 3951448, 6558189, 8437567, 4532673, 4518793, 2800588, 2294669]⟩,
⟨49350,95943633889,16110491908,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 113971901, 62394813, 62394813, 62394813, 113971901, 58375513, 53032374, 86967597, 86967597, 139406200, 166128270],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3445820, 6461990, 6461990, 6461990, 3445820, 6917374, 7637356, 4575791, 4575791, 2787556, 2302522]⟩,
⟨29424,119494425716,29519872913,0,0,0,0,[180981510, 180981510, 180981510, 180981510, 180981510, 180981510, 135730900, 135730900, 202924353, 202924353, 146945235, 106359715, 106359715, 106359715, 146945235, 106359715, 106359715, 106359715, 146945235, 99508320, 64834950, 97780776, 101866814, 140830127, 167979932],[2103314, 2103314, 2103314, 2103314, 2103314, 2103314, 2868269, 2868269, 1838276, 1838276, 2621991, 3710508, 3710508, 3710508, 2621991, 3710508, 3710508, 3710508, 2621991, 3981970, 6211466, 4055002, 3882265, 2756285, 2271685]⟩,
⟨50208,95943633889,16110484586,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 127720972, 127720972, 96709117, 62394813, 62394813, 62394813, 96709117, 62394813, 62394813, 62394813, 96709117, 58375513, 46853281, 86967597, 86967597, 138660721, 166128270],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 3052707, 3052707, 4100306, 6461990, 6461990, 6461990, 4100306, 6461990, 6461990, 6461990, 4100306, 6917374, 8672513, 4575791, 4575791, 2803927, 2302522]⟩,
⟨47855,95687878059,16603157802,0,0,0,0,[106744247, 106744247, 106744247, 106744247, 106744247, 106744247, 83213128, 83213128, 131027441, 131027441, 94427463, 64010104, 64010104, 64010104, 94427463, 64010104, 64010104, 64010104, 94427463, 59886752, 46036578, 86584086, 87515001, 138562189, 166428358],[3697137, 3697137, 3697137, 3697137, 3697137, 3697137, 4799099, 4799099, 2971562, 2971562, 4198991, 6296151, 6296151, 6296151, 4198991, 6296151, 6296151, 6296151, 4198991, 6743136, 8827208, 4598602, 4548142, 2806091, 2297524]⟩,
⟨47901,98530650439,15638329604,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 124552189, 124552189, 91290897, 60846784, 60846784, 60723501, 91290897, 60846784, 60846784, 60846784, 91290897, 56927204, 44913866, 85915376, 86442987, 138426739, 165603660],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4988830, 4988830, 3141434, 3141434, 4357420, 6632449, 6632449, 6646663, 4357420, 6632449, 6632449, 6632449, 4357420, 7103706, 9055315, 4638375, 4606994, 2809066, 2311258]⟩]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 96624778426800799 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 96624778426800799 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 96624778426800799 ≤ 98903230520511129 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10085929464,0,257050828],
![0,0,0,0],
![571796004532,99222517227,3317109456,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083057106],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7925699883,0,268587460],
![0,0,0,0],
![291506255276,384251653984,61968174233,1796844915],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070138264533,67630273608,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633240837,530133297]
  | some i => match i.val with
    | 1 => ![448875089306,135157927565,16128229051,401976795]
    | 3 => ![414177907160,124842614605,18462331351,437366593]
    | 4 => ![414177907160,135157927565,16128229051,437629018]
    | 5 => ![1065610851830,96977591529,16787042551,577490397]
    | 7 => ![1158599390158,96822735319,16822395003,518971415]
    | 9 => ![1046187356944,97014905859,17789606598,590468397]
    | 10 => ![1158196341290,96815870139,16816542751,519174988]
    | 12 => ![1003426657944,97458979074,17355714751,619037097]
    | 13 => ![1179585784384,97199379795,21031832656,508376025]
    | 15 => ![1660534591146,96815870139,16816542751,519174988]
    | 16 => ![2150067609004,128646463826,34438432060,273903814]
    | 17 => ![1380147108964,96815870139,16816542751,519174988]
    | 18 => ![1346213397944,97715718312,17439640928,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135157147562,16127150632,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100233638, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90459382, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 3090079, 3090079, 3951308, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4696508, 4399420, 2830296, 2311258]⟩,
⟨67524,124841834602,18461252932,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 93052829, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4268425, 2832564, 2311258]⟩,
⟨67524,135157147562,16127150632,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100233638, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 55281999, 104303329, 57407626, 38340451, 84428028, 90459382, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3951308, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7316230, 3782011, 7041898, 10640934, 4726839, 4399420, 2832564, 2311258]⟩,
⟨52162,96976811526,16786020597,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 134927122, 134927122, 103629584, 65915178, 65915178, 65915178, 124099626, 65915178, 65915178, 65915178, 124099626, 61669108, 47596927, 89941372, 91191397, 138473479, 166335675],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 2885921, 2885921, 3807744, 6104785, 6104785, 6104785, 3154106, 6104785, 6104785, 6104785, 3154106, 6537639, 8531657, 4425585, 4362446, 2808040, 2299068]⟩,
⟨53724,96821955316,16821368871,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94785847, 94785847, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 91230677, 91230677, 138750305, 166374956],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4181612, 4181612, 2880710, 2880710, 3800040, 6094263, 6094263, 6094263, 3147995, 6094263, 6094263, 6094263, 3147995, 6525362, 8129785, 4360462, 4360462, 2801960, 2298413]⟩,
⟨51492,97014125856,17788587614,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 89655899, 92305357, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 2738154, 2738154, 3625744, 5806408, 5806408, 5806408, 2987794, 5806408, 5806408, 5806408, 2987794, 6220757, 8622440, 4440005, 4306180, 2809309, 2299194]⟩,
⟨54930,96815090136,16815519333,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 91224175, 91224175, 138749105, 166368453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4185324, 4185324, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8131507, 4360790, 4360790, 2801986, 2298522]⟩,
⟨51440,97458199071,17354688419,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 89027434, 91823255, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 2802105, 2802105, 3703513, 5935540, 5935540, 5935540, 3055816, 5935540, 5935540, 5935540, 3055816, 6357403, 8822299, 4471748, 4330531, 2812105, 2300644]⟩,
⟨59598,97198599792,21030770668,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 91616489, 95907830, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2347697, 2347697, 3114616, 5018220, 5018220, 5018220, 2670895, 5018220, 5018220, 5018220, 2670895, 5362209, 8044410, 4340975, 4134181, 2800588, 2294669]⟩,
⟨49350,96815090136,16815532727,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 62276978, 91224175, 91224175, 140244560, 166368453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4185324, 4185324, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 6474087, 4360790, 4360790, 2769145, 2298522]⟩,
⟨29424,128645683823,34437507830,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177662160, 177662160, 202924353, 170456466, 194616130, 123788587, 123788587, 123788587, 202924353, 123788587, 123788587, 123788587, 202924353, 115814476, 74356455, 105879888, 110804052, 141701894, 168576337],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2143407, 2143407, 1838276, 2230441, 1938627, 3162815, 3162815, 3162815, 1838276, 3162815, 3162815, 3162815, 1838276, 3386092, 5388757, 3727192, 3555971, 2737140, 2261752]⟩,
⟨50208,96815090136,16815525405,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55358268, 91224175, 91224175, 139409850, 166368453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4185324, 4185324, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 7305557, 4360790, 4360790, 2787476, 2298522]⟩,
⟨47855,97714938309,17438633123,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 104739666, 104739666, 139306979, 139306979, 106993495, 68054846, 68054846, 68054846, 128128013, 68054846, 68054846, 68054846, 128128013, 63670945, 54520937, 91916506, 91916506, 139308829, 166939160],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3766839, 3766839, 2789735, 2789735, 3688470, 5910563, 5910563, 5910563, 3041310, 5910563, 5910563, 5910563, 3041310, 6330972, 7424869, 4325821, 4325821, 2789694, 2289017]⟩,
⟨54277,104833708572,17632183994,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 93909383, 93909383, 140606307, 140606307, 107991432, 68689600, 68689600, 68689600, 129323073, 68689600, 68689600, 68689600, 129323073, 64264809, 49345941, 90983120, 92131617, 138684490, 166512028],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4225160, 4225160, 2761200, 2761200, 3653770, 5852945, 5852945, 5852945, 3008992, 5852945, 5852945, 5852945, 3008992, 6270001, 8224230, 4372966, 4314955, 2803405, 2296131]⟩]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 98605676018204388 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 98605676018204388 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 98605676018204388 ≤ 100930139346839274 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84366147618,19833704717,0,403794452],
![0,0,0,0],
![325819279472,70076273565,2472272071,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052108748],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11869103196,0,293162475],
![0,0,0,0],
![562823843312,408878873324,59434210722,1834254679],
![4072323919999,0,0,0],
![40606423069909,0,0,0],
![0,1069415829129,71492588357,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![759295917090,92137774014,15644715047,623519652]
  | some i => match i.val with
    | 1 => ![448875089306,137294764638,15644715047,401976795]
    | 3 => ![414177905662,126820726547,18014732839,437366642]
    | 4 => ![414177905662,137007412891,15709735547,437366642]
    | 5 => ![762962038830,95816361746,15644715047,623519457]
    | 7 => ![828395963190,97423504941,16067227247,569161252]
    | 9 => ![749697975439,93719198121,15644715047,632440875]
    | 10 => ![822464918359,89357584903,17847378143,573821652]
    | 12 => ![725478177840,94641481835,16171259673,655180361]
    | 13 => ![850029383080,115394021190,17186351147,554514620]
    | 15 => ![1085883808898,89595579479,17160829847,507203395]
    | 16 => ![1368145892580,110194065298,27763464823,332336399]
    | 17 => ![880383592200,88194075634,16364423447,534895790]
    | 18 => ![861248297100,88578250393,16329348647,547263535]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137293984635,15643636628,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 81830877, 86167921, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 8086696, 8086696, 3371225, 3371225, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 4881312, 4623354, 2830296, 2311258]⟩,
⟨67524,126819946544,18013654420,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81320924, 88801274, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4911642, 4483172, 2832564, 2311258]⟩,
⟨67524,137006632888,15708657128,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81320924, 86240166, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4911642, 4619057, 2832564, 2311258]⟩,
⟨52162,95815581743,15643693093,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121590461, 121590461, 93386467, 59239383, 59399900, 59399900, 96938308, 59399900, 59399900, 59399900, 96938308, 55573524, 42835987, 85365889, 86167921, 138176053, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5734331, 5734331, 3224363, 3224363, 4251572, 6817774, 6799267, 6799267, 4090617, 6799267, 6799267, 6799267, 4090617, 7277864, 9503716, 4671057, 4623354, 2814571, 2311258]⟩,
⟨53724,97422724938,16066201115,0,0,0,0,[103342793, 103342793, 103342793, 103342793, 103342793, 103342793, 75422407, 75422407, 124426113, 124426113, 95564364, 60785186, 60785186, 60785186, 102345170, 60785186, 60785186, 60785186, 102345170, 56869573, 44450601, 86327586, 86637379, 138370849, 166073118],[3819868, 3819868, 3819868, 3819868, 3819868, 3819868, 5310791, 5310791, 3144964, 3144964, 4148701, 6639551, 6639551, 6639551, 3862043, 6639551, 6639551, 6639551, 3862043, 7111121, 9150948, 4613858, 4595432, 2810293, 2303440]⟩,
⟨51492,93718418118,15643696063,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 95842287, 59399900, 59399900, 59399900, 95842287, 55573524, 42508690, 85170945, 86167921, 138136566, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5832074, 5832074, 3224363, 3224363, 4251572, 6799267, 6799267, 6799267, 4136952, 6799267, 6799267, 6799267, 4136952, 7277864, 9577091, 4682652, 4623354, 2815438, 2311258]⟩,
⟨54930,89356804900,17846354725,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 86240418, 88615324, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5344694, 5344694, 2854159, 2854159, 3882761, 6040648, 6040648, 6040648, 3882761, 6040648, 6040648, 6040648, 3882761, 6468627, 9181159, 4619042, 4492564, 2810681, 2299905]⟩,
⟨51440,94640701832,16170233341,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 84814980, 86752970, 138064464, 166087846],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6013737, 6013737, 3125414, 3125414, 4228615, 6600224, 6600224, 6600224, 4228615, 6600224, 6600224, 6600224, 4228615, 7070065, 9716269, 4703824, 4588557, 2817022, 2303195]⟩,
⟨59598,115393241187,17185289159,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 86645538, 87880850, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5187131, 5187131, 2951587, 2951587, 3904830, 6250532, 6250532, 6250532, 3787942, 6250532, 6250532, 6250532, 3787942, 6695206, 9040751, 4594947, 4529663, 2808879, 2298970]⟩,
⟨49350,89594799476,17159819823,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 96698888, 96698888, 131765728, 131765728, 101201492, 64370769, 64370769, 64370769, 121191910, 64370769, 64370769, 64370769, 121191910, 60224183, 50804250, 87852493, 87852493, 139137387, 166821870],[3404045, 3404045, 3404045, 3404045, 3404045, 3404045, 4100739, 4100739, 2955348, 2955348, 3910392, 6259123, 6259123, 6259123, 3235523, 6259123, 6259123, 6259123, 3235523, 6704232, 7982181, 4531095, 4531095, 2793459, 2290971]⟩,
⟨29424,110193285295,27762540593,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170456466, 170456466, 120022472, 120022472, 202924353, 202924353, 146945235, 99133507, 99133507, 99133507, 146945235, 99133507, 99133507, 99133507, 146945235, 92747603, 57769211, 94260419, 99633198, 139977678, 167396742],[2227779, 2227779, 2227779, 2227779, 2230441, 2230441, 3268267, 3268267, 1838276, 1838276, 2621991, 3997815, 3997815, 3997815, 2621991, 3997815, 3997815, 3997815, 2621991, 4283842, 6995378, 4207429, 3976691, 2775006, 2281397]⟩,
⟨50208,88193295631,16363406101,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 86967597, 86967597, 138525615, 166403336],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5013620, 5013620, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3700728, 6527205, 6527205, 6527205, 3700728, 6993833, 8886130, 4575791, 4575791, 2806895, 2297941]⟩,
⟨47855,88577470390,16328340842,0,0,0,0,[107441143, 107441143, 107441143, 107441143, 107441143, 107441143, 78137031, 78137031, 126185317, 126185317, 96915506, 61644600, 61644600, 61644600, 105059794, 61644600, 61644600, 61644600, 105059794, 57673627, 45261251, 86810425, 86928625, 138468650, 166364364],[3672905, 3672905, 3672905, 3672905, 3672905, 3672905, 5123001, 5123001, 3095706, 3095706, 4091581, 6540464, 6540464, 6540464, 3755708, 6540464, 6540464, 6540464, 3755708, 7007675, 8983603, 4585140, 4578109, 2808146, 2298590]⟩,
⟨47901,92136994011,15643691678,0,0,0,0,[94713082, 94713082, 94713082, 94713082, 94713082, 94722542, 69712613, 69712613, 121590461, 121590461, 93386467, 59239383, 59399900, 59399900, 96635376, 59399900, 59399900, 59399900, 96635376, 55573524, 42745525, 85312008, 86167921, 138165139, 165603660],[4184689, 4184689, 4184689, 4184689, 4184689, 4184289, 5760084, 5760084, 3224363, 3224363, 4251572, 6817774, 6799267, 6799267, 4103424, 6799267, 6799267, 6799267, 4103424, 7277864, 9523996, 4674262, 4623354, 2814811, 2311258]⟩]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 93760275572645107 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 93760275572645107 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 93760275572645107 ≤ 96038727666355437 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6248317223,0,277215612],
![0,0,0,0],
![334787140532,85472412665,1832107774,8676594],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1278108896],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12294591457,0,307929075],
![0,0,0,0],
![638222129870,406551500041,60701824897,1679697505],
![4112607361578,0,0,0],
![40566139628330,0,0,0],
![0,1069897502304,70793872024,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![813589787712,91747234255,15715981224,580804824]
  | some i => match i.val with
    | 1 => ![448875089306,136979810263,15715981205,401976795]
    | 3 => ![414177920540,126529167109,18080705869,437366777]
    | 4 => ![414177920540,136603914793,15801037369,437366777]
    | 5 => ![762962038830,95485796987,15715981224,620635224]
    | 7 => ![840854248118,98379263211,15858607215,560445024]
    | 9 => ![749697960660,93388442711,15715981224,632440875]
    | 10 => ![822464898980,88385076430,18066858870,573821724]
    | 12 => ![725478177840,93929414872,16319958660,655180361]
    | 13 => ![850029383080,115394021190,17186350930,554514620]
    | 15 => ![1071287445540,90631030217,17648213060,493556634]
    | 16 => ![1366379222080,110096163703,28282572499,332336399]
    | 17 => ![880383592200,88194209550,16364423430,534895824]
    | 18 => ![849522686730,88829020143,16630315369,554842122]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136979030260,15714902786,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 90454017, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 82422932, 86944272, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3690348, 3690348, 4399691, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4846098, 4577179, 2830296, 2311258]⟩,
⟨67524,126528387106,18079627450,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46319889, 36044806, 81912980, 89571744, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8773545, 11330475, 4876428, 4444255, 2832564, 2311258]⟩,
⟨67524,136603134790,15799958950,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81912980, 87038779, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4876428, 4572196, 2832564, 2311258]⟩,
⟨52162,95485016984,15714959270,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 42835987, 85957945, 86944272, 138176053, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3331271, 3331271, 4399691, 7025554, 7025554, 7025554, 3642294, 7025554, 7025554, 7025554, 3642294, 7523720, 9503716, 4635843, 4577179, 2814571, 2311258]⟩,
⟨53724,98378483208,15857581083,0,0,0,0,[104896984, 104896984, 104896984, 104896984, 104896984, 104896984, 89452577, 89452577, 118729576, 118729576, 91189203, 58002287, 58002287, 58002287, 109201885, 58002287, 58002287, 58002287, 109201885, 54265941, 44758019, 87102745, 87102745, 138407937, 165762133],[3761369, 3761369, 3761369, 3761369, 3761369, 3761369, 4450274, 4450274, 3304469, 3304469, 4362557, 6965392, 6965392, 6965392, 3611681, 6965392, 6965392, 6965392, 3611681, 7461268, 9087487, 4568965, 4568965, 2809479, 2308619]⟩,
⟨51492,93387662708,15714962240,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 42508690, 85763000, 86944272, 138136566, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3331271, 3331271, 4399691, 7025554, 7025554, 7025554, 3642294, 7025554, 7025554, 7025554, 3642294, 7523720, 9577091, 4647438, 4577179, 2815438, 2311258]⟩,
⟨54930,88384296427,18065835452,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 85882181, 85882181, 133550056, 133550056, 102571943, 65242457, 65242457, 65242457, 122833068, 65242457, 65242457, 65242457, 122833068, 61039719, 44304252, 86832473, 89556358, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4640349, 4640349, 2916163, 2916163, 3852456, 6169629, 6169629, 6169629, 3189570, 6169629, 6169629, 6169629, 3189570, 6610204, 9181159, 4583828, 4445032, 2810681, 2299905]⟩,
⟨51440,93928634869,16318932328,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121825893, 121825893, 93567303, 59514915, 59514915, 59514915, 112049733, 59514915, 59514915, 59514915, 112049733, 55681130, 41911053, 85407035, 87615358, 138064464, 166087846],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3217771, 3217771, 4242438, 6786007, 6786007, 6786007, 3512657, 6786007, 6786007, 6786007, 3512657, 7264020, 9716269, 4668610, 4543073, 2817022, 2303195]⟩,
⟨59598,115393241187,17185288942,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 127640607, 127640607, 98033242, 62355545, 62355545, 62355545, 117397833, 62355545, 62355545, 62355545, 117397833, 58338775, 44984417, 87237593, 88578016, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 3054957, 3054957, 4044329, 6466021, 6466021, 6466021, 3341758, 6466021, 6466021, 6466021, 3341758, 6922101, 9040751, 4562154, 4494449, 2808879, 2298970]⟩,
⟨49350,90630250214,17647203036,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 130740352, 130740352, 100413975, 63869847, 63869847, 63869847, 120248834, 63869847, 63869847, 63869847, 120248834, 59755530, 50444074, 89091196, 89091196, 139093934, 166792142],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 3908677, 3908677, 2977867, 2977867, 3943684, 6310551, 6310551, 6310551, 3261929, 6310551, 6310551, 6310551, 3261929, 6758265, 8038934, 4468528, 4468528, 2794414, 2291466]⟩,
⟨29424,110095383700,28281648269,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 202111893, 202111893, 155230261, 98736600, 98736600, 98736600, 170456466, 98736600, 98736600, 98736600, 180975124, 92376264, 57725615, 94826508, 100907151, 139972418, 167393144],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2656816, 2656816, 1848089, 1848089, 2484014, 4014595, 4014595, 4014595, 2230441, 4014595, 4014595, 4014595, 2103391, 4302598, 7000987, 4179893, 3922835, 2775121, 2281457]⟩,
⟨50208,88193429547,16363406084,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 122124315, 122124315, 93796502, 59660701, 59660701, 59660701, 112324207, 59660701, 59660701, 59660701, 112324207, 55817525, 45733426, 87664763, 87664763, 138525615, 166324151],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 4966179, 4966179, 3209415, 3209415, 4230861, 6769198, 6769198, 6769198, 3503113, 6769198, 6769198, 6769198, 3503113, 7246472, 8886130, 4540577, 4540577, 2806895, 2299260]⟩,
⟨47855,88828240140,16629307564,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 123908823, 123908823, 95167079, 60532477, 60532477, 60532477, 113965514, 60532477, 60532477, 60532477, 113965514, 56633143, 44971914, 87230146, 87960199, 138433743, 166340483],[3723768, 3723768, 3723768, 3723768, 3723768, 3723768, 4403696, 4403696, 3159448, 3159448, 4165496, 6668687, 6668687, 6668687, 3446042, 6668687, 6668687, 6668687, 3446042, 7141539, 9043332, 4562530, 4525655, 2808912, 2298988]⟩,
⟨47901,91746454252,15714957855,0,0,0,0,[101495731, 101495731, 101495731, 101495731, 101495731, 101495731, 86552104, 86552104, 117772354, 117772354, 90454017, 57534661, 57534661, 57534661, 108321478, 57534661, 57534661, 57534661, 108321478, 53828438, 44085254, 86702033, 86944272, 138326771, 165603660],[3897953, 3897953, 3897953, 3897953, 3897953, 3897953, 4600504, 4600504, 3331271, 3331271, 4399691, 7025554, 7025554, 7025554, 3642294, 7025554, 7025554, 7025554, 3642294, 7523720, 9226368, 4591587, 4577179, 2811261, 2311258]⟩]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 93325203318566599 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 93325203318566599 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 93325203318566599 ≤ 95603655412276929 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10397497310,0,257050828],
![0,0,0,0],
![571796004532,98910949381,3317109456,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083057106],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7925699883,0,268587460],
![0,0,0,0],
![291506255276,334493375637,58441318594,1974986838],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144950719858,66585194240,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633241152,530133154]
  | some i => match i.val with
    | 1 => ![448875089306,134906660812,16185084452,401977079]
    | 3 => ![414177907160,124610012049,18514963343,437366593]
    | 4 => ![414177907160,134906660812,16185084452,438275213]
    | 5 => ![1065610851830,96815930046,16816543010,566026211]
    | 7 => ![1158599395584,96822735319,16822395152,518971415]
    | 9 => ![1046187356944,96702957033,17789606598,577948744]
    | 10 => ![1158196341290,96815930046,16816543010,519175374]
    | 12 => ![1003426657944,97147411228,17355714530,604195839]
    | 13 => ![1179585761460,97199415631,21031832852,508376025]
    | 15 => ![1660534591146,96815930046,16816543010,519175374]
    | 16 => ![2150067609004,128646463826,34438432060,273903814]
    | 17 => ![1380147108964,96815930046,16816543010,519175374]
    | 18 => ![1346213397944,97715721868,17439641252,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134905880809,16184006033,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100526708, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86603843, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 3090079, 3090079, 3938918, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4932633, 4597427, 2941379, 2394806]⟩,
⟨67524,124609232046,18513884924,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 89192597, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4463406, 2943647, 2394806]⟩,
⟨67524,134905880809,16184006033,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100526708, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 52798021, 38340451, 80359434, 86603843, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3938918, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7670809, 10640934, 4969262, 4597427, 2943647, 2394806]⟩,
⟨52162,96815150043,16815521056,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86939010, 87305463, 133415305, 161288526],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8531657, 4577492, 4558726, 2919122, 2383122]⟩,
⟨53724,96821955316,16821369020,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94698049, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 87311961, 87311966, 133692131, 161295028],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4185324, 4141437, 2880710, 2880710, 3800040, 6094263, 6094263, 6094263, 3147995, 6094263, 6094263, 6094263, 3147995, 6525362, 8129785, 4558397, 4558397, 2913043, 2383013]⟩,
⟨51492,96702177030,17788587614,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 86598328, 88386645, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 2738154, 2738154, 3625744, 5806408, 5806408, 5806408, 2987794, 5806408, 5806408, 5806408, 2987794, 6220757, 8622440, 4597755, 4504115, 2920392, 2382741]⟩,
⟨54930,96815150043,16815519592,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 87305459, 87305463, 133690931, 161288526],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8131507, 4558726, 4558726, 2913069, 2383122]⟩,
⟨51440,97146631225,17354688198,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 85848324, 87904543, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 2802105, 2802105, 3703513, 5935540, 5935540, 5935540, 3055816, 5935540, 5935540, 5935540, 3055816, 6357403, 8822299, 4642363, 4528466, 2923188, 2384192]⟩,
⟨59598,97198635628,21030770864,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 88206148, 91989119, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2347697, 2347697, 3114616, 5018220, 5018220, 5018220, 2670895, 5018220, 5018220, 5018220, 2670895, 5362209, 8044410, 4513232, 4322153, 2911671, 2378217]⟩,
⟨49350,96815150043,16815532986,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 62276978, 87305459, 87305463, 135186386, 161288526],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4025454, 4025454, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 6474087, 4558726, 4558726, 2880227, 2383122]⟩,
⟨29424,128645683823,34437507830,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177662160, 177662160, 202924353, 202924353, 194616130, 123788587, 123788587, 123788587, 202924353, 123788587, 123788587, 123788587, 170456466, 115814476, 74356455, 105959893, 106885340, 136643720, 163559582],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2143407, 2143407, 1838276, 1838276, 1938627, 3162815, 3162815, 3162815, 1838276, 3162815, 3162815, 3162815, 2230441, 3386092, 5388757, 3724410, 3692231, 2848223, 2345300]⟩,
⟨50208,96815150043,16815525664,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55358268, 87305459, 87305463, 134351676, 161288526],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4025454, 4025454, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 7305557, 4558726, 4558726, 2898558, 2383122]⟩,
⟨47855,97714941865,17438633447,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 106538615, 106538615, 139306979, 139306979, 106993495, 68054846, 68054846, 68054846, 128128013, 68054846, 68054846, 68054846, 128128013, 63670945, 54520937, 87997790, 87997795, 134250655, 161922405],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3704287, 3704287, 2789735, 2789735, 3688470, 5910563, 5910563, 5910563, 3041310, 5910563, 5910563, 5910563, 3041310, 6330972, 7424869, 4523756, 4523756, 2900777, 2372565]⟩,
⟨54277,104833708572,17632184309,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 93909383, 93909383, 140606307, 140606307, 107991432, 68689600, 68689600, 68689600, 129323073, 68689600, 68689600, 68689600, 129323073, 64264809, 49345941, 88182223, 88212906, 133626316, 161495273],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4225160, 4225160, 2761200, 2761200, 3653770, 5852945, 5852945, 5852945, 3008992, 5852945, 5852945, 5852945, 3008992, 6270001, 8224230, 4514440, 4512890, 2914488, 2379679]⟩]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 96766343967075045 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 96766343967075045 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 96766343967075045 ≤ 99090807295709931 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11139526614,0,257050828],
![0,0,0,0],
![571796004532,99040398405,4022150338,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1058541725],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7925699883,0,278498401],
![0,0,0,0],
![291506255276,334363926613,57983295578,1989591278],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144950719858,67066839366,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910443358,99533984597,15456421298,609307154]
  | some i => match i.val with
    | 1 => ![448875089306,138126907938,15456421118,401977079]
    | 3 => ![414177907160,127591057903,17840425735,437366593]
    | 4 => ![414177907160,138126907938,15456421118,437366593]
    | 5 => ![1065610851830,95944502012,16111501986,566026211]
    | 7 => ![1158599395584,96822735319,16822394886,518971415]
    | 9 => ![1046187356944,95960927729,17789606886,577948744]
    | 10 => ![1158196341290,96815504895,16816542698,519174949]
    | 12 => ![1003426657944,96405381924,17355714490,604195839]
    | 13 => ![1179585761460,115674324409,17127108398,508376025]
    | 15 => ![1378921089206,95944502012,16111501986,543690474]
    | 16 => ![1851556203600,119264530926,29592680795,314389945]
    | 17 => ![1128507186574,95944502012,16111501986,543690474]
    | 18 => ![1093314518944,95929475547,16657943286,551931854]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138126127935,15455342699,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100404944, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86068681, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 3090079, 3090079, 3944066, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4932633, 4629257, 2941379, 2394806]⟩,
⟨67524,127590277900,17839347316,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 55906759, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 88717575, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3782011, 7041898, 7041898, 7234991, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4487400, 2943647, 2394806]⟩,
⟨67524,138126127935,15455342699,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100404944, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 86068681, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3944066, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4629257, 2943647, 2394806]⟩,
⟨52162,95943722009,16110480032,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86796544, 86796549, 133415305, 161314772],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8531657, 4585965, 4585965, 2919122, 2382685]⟩,
⟨53724,96821955316,16821368754,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 139896206, 139896206, 107446045, 68342698, 68342698, 68342698, 128669955, 68342698, 68342698, 68342698, 128669955, 63940254, 49891467, 87586425, 87586430, 133692131, 161540299],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 2776795, 2776795, 3672734, 5884434, 5884434, 5884434, 3026135, 5884434, 5884434, 5884434, 3026135, 6303323, 8129785, 4544534, 4544534, 2913043, 2378929]⟩,
⟨51492,95960147726,17788587902,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 146387560, 146387560, 112431673, 71513884, 71513884, 71513884, 133695523, 71513884, 71513884, 71513884, 133695523, 66907161, 47117639, 86598328, 88661110, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 2634238, 2634238, 3499376, 5615050, 5615050, 5615050, 2912968, 5615050, 5615050, 5615050, 2912968, 6014740, 8622440, 4597755, 4490252, 2920392, 2382741]⟩,
⟨54930,96814724892,16815519280,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 139856930, 139856930, 107415879, 68323510, 68323510, 68323510, 128633831, 68323510, 68323510, 68323510, 128633831, 63922302, 49881522, 87579923, 87579927, 133690931, 161539478],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 2777658, 2777658, 3673783, 5886175, 5886175, 5886175, 3027147, 5886175, 5886175, 5886175, 3027147, 6305166, 8131507, 4544863, 4544862, 2913069, 2378942]⟩,
⟨51440,96404601921,17354688158,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 143475533, 143475533, 110195116, 70091287, 70091287, 70091287, 130162162, 70091287, 70091287, 70091287, 130162162, 65576204, 46062496, 85848324, 88179007, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 2698189, 2698189, 3577145, 5728301, 5728301, 5728301, 2990564, 5728301, 5728301, 5728301, 2990564, 6135554, 8822299, 4642363, 4514603, 2923188, 2384192]⟩,
⟨59598,115673544406,17126046410,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 141941262, 141941262, 109016732, 69341758, 69341758, 69341758, 130550902, 69341758, 69341758, 69341758, 130550902, 64874957, 50409317, 87924996, 87925000, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2731884, 2731884, 3618119, 5793747, 5793747, 5793747, 2982027, 5793747, 5793747, 5793747, 2982027, 6207359, 8044410, 4527433, 4527433, 2911671, 2378217]⟩,
⟨49350,95943722009,16110491962,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 96908524, 96908524, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 55328019, 86796544, 86796549, 134348026, 161314772],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4091876, 4091876, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 7309660, 4585965, 4585965, 2898639, 2382685]⟩,
⟨29424,119263750923,29591756565,0,0,0,0,[180428395, 180428395, 180428395, 180428395, 180428395, 180428395, 152995884, 152995884, 202924353, 202924353, 173272262, 110212488, 110212488, 110212488, 200243942, 110212488, 110212488, 110212488, 200243942, 103112910, 66990535, 100724139, 101775636, 135755055, 162951616],[2109995, 2109995, 2109995, 2109995, 2109995, 2109995, 2521225, 2521225, 1838276, 1838276, 2196430, 3576541, 3576541, 3576541, 1870651, 3576541, 3576541, 3576541, 1870651, 3829587, 6007172, 3930572, 3886120, 2867739, 2355425]⟩,
⟨50208,95943722009,16110484640,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 93249639, 93249639, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49148926, 86796544, 86796549, 133602547, 161314772],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4258484, 4258484, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8258338, 4585965, 4585965, 2915010, 2382685]⟩,
⟨47855,95928695544,16656935481,0,0,0,0,[106540079, 106540079, 106540079, 106540079, 106540079, 106540079, 90341620, 90341620, 138792503, 138792503, 106598356, 67803511, 67803511, 67803511, 127654821, 67803511, 67803511, 67803511, 127654821, 63435801, 48280524, 86967597, 87403706, 133497778, 161407336],[3704236, 3704236, 3704236, 3704236, 3704236, 3704236, 4405369, 4405369, 2801033, 2801033, 3702210, 5933377, 5933377, 5933377, 3054559, 5933377, 5933377, 5933377, 3054559, 6355114, 8408681, 4575791, 4553763, 2917311, 2381143]⟩,
⟨47901,99533204594,15455397929,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 86755117, 86755117, 130728598, 130728598, 100404944, 63864096, 63864096, 63864096, 120238020, 63864096, 63864096, 63864096, 120238020, 59750151, 47209511, 86068677, 86068681, 133368565, 160586905],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4588429, 4588429, 2978125, 2978125, 3944066, 6311142, 6311142, 6311142, 3262232, 6311142, 6311142, 6311142, 3262232, 6758885, 8605038, 4629257, 4629257, 2920149, 2394806]⟩]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 95506202412508003 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 95506202412508003 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 95506202412508003 ≤ 97784654506218333 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6248317223,0,277215612],
![0,0,0,0],
![676750697120,116519610213,2472277105,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1203415993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7802389001,193739150,270185079],
![0,0,0,0],
![389291882552,329635827261,59231361640,1833044552],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1145130176249,66891736485,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![810946446420,91617936023,15739592137,584636970]
  | some i => match i.val with
    | 1 => ![448875089306,136875464825,15739592099,401976795]
    | 3 => ![414177904920,126432572495,18102562642,437366620]
    | 4 => ![414177904920,136470234527,15831285771,437366620]
    | 5 => ![762962038830,95376279780,15739592137,629688270]
    | 7 => ![839615021280,98091583331,15921401033,561245970]
    | 9 => ![749697962200,93278862340,15739592137,642142470]
    | 10 => ![822464886676,88255778198,18096057028,573821670]
    | 12 => ![725478177840,93834686598,16339740707,664881870]
    | 13 => ![850029383080,115394021190,17186350913,554514620]
    | 15 => ![1071287445540,90631030217,17648213023,493556634]
    | 16 => ![1458678117168,115210589067,27113660743,311613926]
    | 17 => ![880383592200,88193857988,16364423719,534895790]
    | 18 => ![849522686730,88829020143,16630315173,554842122]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136874684822,15738513680,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 122227255, 122227255, 93875565, 54538404, 54538404, 54538404, 112418886, 54538404, 54538404, 54538404, 113614807, 54538404, 39196622, 80968007, 86263240, 132401847, 160586905],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3206533, 3206533, 4226868, 7422375, 7422375, 7422375, 3499821, 7422375, 7422375, 7422375, 3458237, 7422375, 10401654, 4932633, 4617685, 2941379, 2394806]⟩,
⟨67524,126431792492,18101484223,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 138086118, 138086118, 106055825, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 88888763, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 2816546, 2816546, 3721074, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4969262, 4478753, 2943647, 2394806]⟩,
⟨67524,136469454524,15830207352,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 122842649, 122842649, 94348212, 52960399, 52960399, 52960399, 112984897, 52960399, 52960399, 52960399, 114180817, 52960399, 38340451, 80359434, 86365122, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3189301, 3189301, 4202994, 7647630, 7647630, 7647630, 3480139, 7647630, 7647630, 7647630, 3438555, 7647630, 10640934, 4969262, 4611625, 2943647, 2394806]⟩,
⟨52162,95375499777,15738570183,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 122227255, 122227255, 93875565, 59710973, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 45131632, 85186659, 86263240, 133117879, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3206533, 3206533, 4226868, 6763402, 6763402, 6763402, 3499821, 6763402, 6763402, 6763402, 3458237, 7163962, 9010361, 4681717, 4617685, 2925654, 2394806]⟩,
⟨53724,98090803328,15920374901,0,0,0,0,[104742375, 104742375, 104742375, 104742375, 104742375, 104742375, 89320731, 89320731, 123447449, 123447449, 94812724, 60307068, 60307068, 60307068, 113541164, 60307068, 60307068, 60307068, 114737084, 57016549, 47023082, 86465245, 86465250, 133346074, 160788915],[3766745, 3766745, 3766745, 3766745, 3766745, 3766745, 4456934, 4456934, 3172367, 3172367, 4180476, 6694675, 6694675, 6694675, 3460797, 6694675, 6694675, 6694675, 3419213, 7092212, 8640351, 4605670, 4605670, 2920642, 2391442]⟩,
⟨51492,93278082337,15738573153,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 122227255, 122227255, 93875565, 59710973, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 44804335, 84954014, 86263240, 133078392, 160586905],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3206533, 3206533, 4226868, 6763402, 6763402, 6763402, 3499821, 6763402, 6763402, 6763402, 3458237, 7163962, 9077926, 4695555, 4617685, 2926521, 2394806]⟩,
⟨54930,88254998195,18095033610,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 82175847, 80404006, 138042455, 138042455, 106022291, 67437088, 67437088, 67437088, 126964966, 67437088, 67437088, 67437088, 128160886, 63687272, 46599897, 86230313, 88881534, 133295018, 161268620],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4860794, 4966179, 2817505, 2817505, 3722240, 5966638, 5966638, 5966638, 3073875, 5966638, 5966638, 5966638, 3040389, 6329296, 8720507, 4619643, 4479118, 2921764, 2383453]⟩,
⟨51440,93833906595,16338714375,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126255096, 126255096, 96969113, 61678673, 61678673, 61678673, 116123506, 61678673, 61678673, 61678673, 117319426, 58299798, 44206698, 84529208, 86930072, 133006290, 161071091],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3093752, 3093752, 4089315, 6536536, 6536536, 6536536, 3377439, 6536536, 6536536, 6536536, 3343953, 6927115, 9201298, 4720821, 4578023, 2928104, 2386743]⟩,
⟨59598,115393241187,17185288925,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 86713780, 87870750, 133377077, 161324760],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 2951586, 2951586, 3904829, 6250532, 6250532, 6250532, 3231110, 6250532, 6250532, 6250532, 3197624, 6626686, 8591675, 4590888, 4530173, 2919962, 2382518]⟩,
⟨49350,90630250214,17647202999,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 88383925, 88383930, 134035760, 161775387],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 3908677, 3908677, 2883513, 2883513, 3804183, 6099922, 6099922, 6099922, 3151281, 6099922, 6099922, 6099922, 3117795, 6470336, 7679131, 4504252, 4504252, 2905496, 2375014]⟩,
⟨29424,115209809064,27112736513,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 155178522, 155178522, 198563286, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 97389208, 98901094, 135189017, 162564370],[2091364, 2091364, 2091364, 2091364, 2091364, 2091364, 2484876, 2484876, 1890951, 1890951, 2529404, 4087882, 4087882, 4087882, 2083412, 4087882, 4087882, 4087882, 2068967, 4354504, 6471848, 4071556, 4007641, 2880170, 2361874]⟩,
⟨50208,88193077985,16363406373,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 86957493, 86957497, 133467441, 161281162],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 4966179, 4966179, 3089114, 3089114, 4083936, 6527205, 6527205, 6527205, 3373173, 6527205, 6527205, 6527205, 3339687, 6917374, 8452214, 4576392, 4576392, 2917977, 2383244]⟩,
⟨47855,88828240140,16629307368,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 86704892, 87252932, 133375569, 161323728],[3723768, 3723768, 3723768, 3723768, 3723768, 3723768, 4403696, 4403696, 3039147, 3039147, 4025995, 6437702, 6437702, 6437702, 3327216, 6437702, 6437702, 6437702, 3293730, 6823337, 8594043, 4591416, 4561379, 2919995, 2382535]⟩,
⟨47901,91617156020,15738568768,0,0,0,0,[101165955, 101165955, 101165955, 101165955, 101165955, 101165955, 86270883, 86270883, 122227255, 122227255, 93875565, 59641902, 59710973, 59710973, 112418886, 59710973, 59710973, 59710973, 113614807, 56458853, 46315670, 86028282, 86263240, 133260728, 160586905],[3911894, 3911894, 3911894, 3911894, 3911894, 3911894, 4617230, 4617230, 3206533, 3206533, 4226868, 6771366, 6763402, 6763402, 3499821, 6763402, 6763402, 6763402, 3458237, 7163962, 8774344, 4631660, 4617685, 2922517, 2394806]⟩]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 92555028783544808 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 92555028783544808 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 92555028783544808 ≤ 94833480877255138 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84366147618,19833704717,0,403794452],
![0,0,0,0],
![325819279472,70076273565,2472272071,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052108748],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11869103196,0,298807068],
![0,0,0,0],
![562823843312,358984507757,53526967501,2179958599],
![2753033559203,0,0,0],
![40226622202365,0,0,0],
![0,1144052803828,72884752078,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![782123352960,92137862907,15644714830,617874864]
  | some i => match i.val with
    | 1 => ![448875089306,137294764638,15644714830,401976795]
    | 3 => ![414177905662,126820726547,18014732839,437366642]
    | 4 => ![414177905662,137007412891,15709735407,437366642]
    | 5 => ![762962038830,95816361746,15644714830,638799639]
    | 7 => ![828395963190,97423504941,16067227030,569161252]
    | 9 => ![749697964213,93719198121,15644714830,653283354]
    | 10 => ![822464886676,89357584903,17847378430,573822339]
    | 12 => ![725478177840,94641481835,16171259830,679731639]
    | 13 => ![850029383080,115394021190,17186350930,554514620]
    | 15 => ![1071287445540,90631028744,17648213023,493556634]
    | 16 => ![1368145892580,110194065298,28260197530,331939761]
    | 17 => ![880383592200,88194164527,16364423742,534896439]
    | 18 => ![852333646080,88757388859,16558163530,553025216]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137293984635,15643636411,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 74516479, 79604334, 132401847, 160586905],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 8086696, 8086696, 3371225, 3371225, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 5376018, 5021498, 2941379, 2394806]⟩,
⟨67524,126819946544,18013654420,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 73907906, 82237687, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 5424466, 4857116, 2943647, 2394806]⟩,
⟨67524,137006632888,15708656988,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 73907906, 79676579, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 5424466, 5016500, 2943647, 2394806]⟩,
⟨52162,95815581743,15643692876,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 96938308, 59399900, 59399900, 59399900, 96938308, 55573524, 42835987, 78735131, 79604334, 133117879, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5734331, 5734331, 3224363, 3224363, 4251572, 6799267, 6799267, 6799267, 4090617, 6799267, 6799267, 6799267, 4090617, 7277864, 9503716, 5081627, 5021498, 2925654, 2394806]⟩,
⟨53724,97422724938,16066200898,0,0,0,0,[103342793, 103342793, 103342793, 103342793, 103342793, 103342793, 75422407, 75422407, 124426113, 124426113, 95564364, 60785186, 60785186, 60785186, 102345170, 60785186, 60785186, 60785186, 102345170, 56869573, 44450601, 79882811, 80073792, 133312675, 161056363],[3819868, 3819868, 3819868, 3819868, 3819868, 3819868, 5310791, 5310791, 3144964, 3144964, 4148701, 6639551, 6639551, 6639551, 3862043, 6639551, 6639551, 6639551, 3862043, 7111121, 9150948, 5002233, 4989022, 2921376, 2386988]⟩,
⟨51492,93718418118,15643695846,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 95842287, 59399900, 59399900, 59399900, 95842287, 54789873, 42508690, 78502486, 79604334, 133078392, 160586905],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5832074, 5832074, 3224363, 3224363, 4251572, 6799267, 6799267, 6799267, 4136952, 6799267, 6799267, 6799267, 4136952, 7386479, 9577091, 5097720, 5021498, 2926521, 2394806]⟩,
⟨54930,89356804900,17846355012,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 79778785, 82051738, 133295018, 161268620],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5344694, 5344694, 2854159, 2854159, 3882761, 6040648, 6040648, 6040648, 3882761, 6040648, 6040648, 6040648, 3882761, 6468627, 9181159, 5009430, 4868175, 2921764, 2383453]⟩,
⟨51440,94640701832,16170233498,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 78077680, 80189384, 133006290, 161071091],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6013737, 6013737, 3125414, 3125414, 4228615, 6600224, 6600224, 6600224, 4228615, 6600224, 6600224, 6600224, 4228615, 7070065, 9716269, 5127107, 4981026, 2928104, 2386743]⟩,
⟨59598,115393241187,17185288942,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 80262252, 81317263, 133377077, 161324760],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5187131, 5187131, 2951587, 2951587, 3904830, 6250532, 6250532, 6250532, 3787942, 6250532, 6250532, 6250532, 3787942, 6695206, 9040751, 4975985, 4911860, 2919962, 2382518]⟩,
⟨49350,90630248741,17647202999,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 95492765, 95492765, 135036757, 135036757, 103713777, 65968747, 65968747, 65968747, 122415528, 65968747, 65968747, 65968747, 122415528, 61719224, 50444074, 81830438, 81830443, 134035760, 161775387],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4151728, 4151728, 2883513, 2883513, 3804185, 6099922, 6099922, 6099922, 3201261, 6099922, 6099922, 6099922, 3201261, 6531861, 8038934, 4881338, 4881337, 2905496, 2375014]⟩,
⟨29424,110193285295,28259273300,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170676873, 170676873, 120022472, 120022472, 206258129, 202924353, 146945235, 100762138, 100762138, 100762138, 146945235, 100762138, 100762138, 100762138, 146945235, 94271323, 57769211, 89349784, 93621537, 134919504, 162379987],[2227779, 2227779, 2227779, 2227779, 2227779, 2227779, 3268267, 3268267, 1810821, 1838276, 2621991, 3928965, 3928965, 3928965, 2621991, 3928965, 3928965, 3928965, 2621991, 4206878, 6995378, 4455466, 4239699, 2886088, 2364945]⟩,
⟨50208,88193384524,16363406396,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 80404006, 80404010, 133467441, 161386581],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5013620, 5013620, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3700728, 6527205, 6527205, 6527205, 3700728, 6993833, 8886130, 4966179, 4966178, 2917977, 2381489]⟩,
⟨47855,88756608856,16557155725,0,0,0,0,[106329039, 106329039, 106329039, 106329039, 106329039, 106329039, 77400406, 77400406, 127720987, 127720987, 98094964, 62394813, 62394813, 62394813, 104323169, 62394813, 62394813, 62394813, 104323169, 58375513, 45041278, 80302669, 80619277, 133383937, 161329453],[3711574, 3711574, 3711574, 3711574, 3711574, 3711574, 5173959, 5173959, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3781321, 6461990, 6461990, 6461990, 3781321, 6917374, 9029013, 4973189, 4953375, 2919811, 2382440]⟩,
⟨47901,92137082904,15643691461,0,0,0,0,[95609197, 97570272, 97570272, 97570272, 97570272, 97570272, 71598863, 71598863, 121590461, 121590461, 93386467, 59399900, 59399900, 59399900, 98521626, 59399900, 59399900, 59399900, 98521626, 55573524, 43308803, 79071212, 79604334, 133174922, 160586905],[4146805, 4063901, 4063901, 4063901, 4063901, 4063901, 5608285, 5608285, 3224363, 3224363, 4251572, 6799267, 6799267, 6799267, 4023683, 6799267, 6799267, 6799267, 4023683, 7277864, 9397718, 5058377, 5021498, 2924401, 2394806]⟩]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 91964536032176902 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 91964536032176902 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 91964536032176902 ≤ 94242988125887232 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277215612],
![0,0,0,0],
![334787140532,87205674088,1611534672,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1286785490],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13186908061,0,304882647],
![0,0,0,0],
![638222129870,354122689863,54734788657,2028428841],
![2788679870322,0,0,0],
![40190975891246,0,0,0],
![0,1144634585241,72944559232,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817339094080,94670608670,19625969573,577849816]
  | some i => match i.val with
    | 1 => ![448875089306,139092974923,15237824273,401976795]
    | 3 => ![414177907548,128485365037,17638065951,437366777]
    | 4 => ![414177907548,139092974923,15237824273,437366777]
    | 5 => ![762962038830,97525163047,15288794873,680030219]
    | 7 => ![824522920890,97648391124,16018139582,572205016]
    | 9 => ![749697960660,96152291802,15539353539,651713716]
    | 10 => ![822464914374,94442240892,16699989473,573821593]
    | 12 => ![725478177840,98363985271,15393899573,678162016]
    | 13 => ![850029383080,94442062758,21614599673,554514620]
    | 15 => ![1508209613460,94442066732,16018139582,572205016]
    | 16 => ![1703993836000,127415624160,35065856573,332336399]
    | 17 => ![1247449398660,94442066732,16018139582,572205016]
    | 18 => ![1124593675260,94749704156,18894021173,458673648]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139092194920,15236745854,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 86852314, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 79537882, 132401847, 160586905],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3690348, 3690348, 4582648, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 5330210, 5026095, 2941379, 2394806]⟩,
⟨67524,128484585034,17636987532,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46369225, 36044806, 74533126, 82204817, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8764200, 11330475, 5374693, 4859071, 2943647, 2394806]⟩,
⟨67524,139092194920,15236745854,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 86852314, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 79537882, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4582648, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5374693, 5026095, 2943647, 2394806]⟩,
⟨52162,97524383044,15287772919,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 113424973, 113424973, 87115049, 55410859, 55410859, 55410859, 104322960, 55410859, 55410859, 55410859, 104322960, 51841445, 42835987, 79360351, 79594516, 133117879, 160643539],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3464837, 3464837, 4568344, 7298791, 7298791, 7298791, 3781329, 7298791, 7298791, 7298791, 3781329, 7818750, 9503716, 5038376, 5022177, 2925654, 2393863]⟩,
⟨53724,97647611121,16017113450,0,0,0,0,[102859637, 102859637, 102859637, 102859637, 102859637, 102859637, 87715197, 87715197, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 44355033, 80404894, 80404899, 133301145, 161272812],[3840294, 3840294, 3840294, 3840294, 3840294, 3840294, 4538030, 4538030, 3315939, 3315939, 4378450, 6991140, 6991140, 6991140, 3624783, 6991140, 6991140, 6991140, 3624783, 7487996, 9170676, 4966126, 4966126, 2921629, 2383383]⟩,
⟨51492,96151511799,15538334555,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 115106577, 115106577, 88406590, 56232363, 56232363, 56232363, 105869620, 56232363, 56232363, 56232363, 105869620, 52610031, 42508690, 79127706, 79872914, 133078392, 160921938],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3406365, 3406365, 4503107, 7193101, 7193101, 7193101, 3727549, 7193101, 7193101, 7193101, 3727549, 7697644, 9577091, 5054469, 5002918, 2926521, 2389227]⟩,
⟨54930,94441460889,16698966055,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 122896079, 122896079, 94389249, 60037727, 60037727, 60037727, 113034040, 60037727, 60037727, 60037727, 113034040, 56170264, 44304252, 80404006, 81162510, 133295018, 161268620],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 3187805, 3187805, 4200922, 6725729, 6725729, 6725729, 3478431, 6725729, 6725729, 6725729, 3478431, 7201090, 9181159, 4966179, 4921065, 2921764, 2383453]⟩,
⟨51440,98363205268,15392873241,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114130375, 114130375, 87656827, 55755465, 55755465, 55755465, 104971756, 55755465, 55755465, 55755465, 104971756, 52163853, 41911053, 78702900, 79711299, 133006290, 160760322],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3440309, 3440309, 4540978, 7254456, 7254456, 7254456, 3758769, 7254456, 7254456, 7254456, 3758769, 7767948, 9716269, 5083856, 5014098, 2928104, 2391918]⟩,
⟨59598,94441282755,21613537685,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 119722292, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 80887472, 86623188, 133377077, 161324760],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4966179, 4966179, 2607649, 2607649, 3276672, 5744789, 5744789, 5744789, 3099654, 5744789, 5744789, 5744789, 3099654, 6021467, 9040751, 4937423, 4596276, 2919962, 2382518]⟩,
⟨49350,94441286729,16017129558,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 61225357, 80404894, 80404899, 135336472, 161453922],[3670711, 3670711, 3670711, 3670711, 3670711, 3670711, 4966179, 4966179, 3315939, 3315939, 4378450, 6991140, 6991140, 6991140, 3624783, 6991140, 6991140, 6991140, 3624783, 7487996, 6588801, 4966126, 4966126, 2876931, 2380367]⟩,
⟨29424,127414844157,35064932343,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 181275939, 181275939, 202924353, 202924353, 189058666, 120253684, 120253684, 120253684, 202924353, 120253684, 120253684, 120253684, 170456466, 112507279, 66056434, 95865628, 101569029, 135919319, 163063995],[2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 2099757, 2099757, 1838276, 1838276, 2005753, 3261793, 3261793, 3261793, 1838276, 3261793, 3261793, 3261793, 2230441, 3496747, 6091963, 4135965, 3894854, 2864131, 2353553]⟩,
⟨50208,94441286729,16017122236,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 54790963, 80404894, 80404899, 134560192, 161453922],[3670711, 3670711, 3670711, 3670711, 3670711, 3670711, 4966179, 4966179, 3315939, 3315939, 4378450, 6991140, 6991140, 6991140, 3624783, 6991140, 6991140, 6991140, 3624783, 7487996, 7386323, 4966126, 4966126, 2893979, 2380367]⟩,
⟨47855,94748924153,18893013368,0,0,0,0,[126805456, 126805456, 126805456, 126805456, 126805456, 126805456, 87626273, 87626273, 137621125, 137621125, 105698692, 67231274, 67231274, 67231274, 126577446, 67231274, 67231274, 67231274, 126577446, 62900422, 51759435, 83600318, 83600323, 134194452, 161883954],[3078342, 3078342, 3078342, 3078342, 3078342, 3078342, 4542521, 4542521, 2826758, 2826758, 3733492, 5985320, 5985320, 5985320, 3084726, 5985320, 5985320, 5985320, 3084726, 6410080, 7831672, 4776069, 4776069, 2902011, 2373206]⟩,
⟨54277,94669828667,19624912730,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 86950954, 86950954, 142533530, 142533530, 109471621, 67956004, 67956004, 67956004, 122566607, 67956004, 67956004, 67956004, 122566607, 64989062, 44177767, 80314099, 84413599, 133279758, 161258181],[3878180, 3878180, 3878180, 3878180, 3878180, 3878180, 4576781, 4576781, 2718877, 2718877, 3602302, 5919535, 5919535, 5919535, 3197031, 5919535, 5919535, 5919535, 3197031, 6195644, 9207270, 4972398, 4727697, 2922099, 2383627]⟩]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 92844748411467165 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 92844748411467165 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 92844748411467165 ≤ 95169211740102051 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5097608513,0,277215612],
![0,0,0,0],
![334787140532,85963459393,1901929692,8981052],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1277804438],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12424470587,0,312017946],
![0,0,0,0],
![638222129870,356078937478,54852885905,2019723970],
![2788679870322,0,0,0],
![40190975891246,0,0,0],
![0,1144634585241,72275268590,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![800529205500,92755194758,15498622405,597775788]
  | some i => match i.val with
    | 1 => ![448875089306,137940404773,15498622405,401976795]
    | 3 => ![414177907548,127418408268,17879492305,437366777]
    | 4 => ![414177907548,137834563061,15522571598,437366777]
    | 5 => ![762962038830,96494002353,15498622405,638799588]
    | 7 => ![833158159260,98876272579,15750122005,565419100]
    | 9 => ![749697960660,94397229553,15498622405,653283288]
    | 10 => ![822464914374,89393036933,17839417528,573822288]
    | 12 => ![725478177840,94667308523,16165866362,679731588]
    | 13 => ![850029383080,117504551034,16740285367,554514620]
    | 15 => ![1056750203080,90495078787,17338999147,502214726]
    | 16 => ![1366379222080,110096163703,27604457605,332336399]
    | 17 => ![867287696352,89344853608,16120999405,543360033]
    | 18 => ![835551920304,89802562075,16417170807,563871671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137939624770,15497543986,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 89693517, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 80281538, 132401847, 160586905],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3690348, 3690348, 4438104, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 5330210, 4974651, 2941379, 2394806]⟩,
⟨67524,127417628265,17878413886,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 82926949, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5374693, 4816120, 2943647, 2394806]⟩,
⟨67524,137833783058,15521493179,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 80308148, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5374693, 4972810, 2943647, 2394806]⟩,
⟨52162,96493222350,15497600451,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 42835987, 79360351, 80281538, 133117879, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3358996, 3358996, 4438104, 7087788, 7087788, 7087788, 3673961, 7087788, 7087788, 7087788, 3673961, 7588323, 9503716, 5038376, 4974651, 2925654, 2394806]⟩,
⟨53724,98875492576,15749095873,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 118470088, 118470088, 90989906, 57875521, 57875521, 57875521, 108963221, 57875521, 57875521, 57875521, 108963221, 54071183, 44568111, 80560977, 80560982, 133326852, 160866349],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 4491629, 4491629, 3311734, 3311734, 4372623, 6981701, 6981701, 6981701, 3619980, 6981701, 6981701, 6981701, 3619980, 7489069, 9126690, 4956842, 4956842, 2921065, 2390152]⟩,
⟨51492,94396449550,15497603421,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 42508690, 79127706, 80281538, 133078392, 160586905],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3358996, 3358996, 4438104, 7087788, 7087788, 7087788, 3673961, 7087788, 7087788, 7087788, 3673961, 7588323, 9577091, 5054469, 4974651, 2926521, 2394806]⟩,
⟨54930,89392256930,17838394110,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 81790569, 81790569, 132492208, 132492208, 101759472, 64725672, 64725672, 64725672, 121860109, 64725672, 64725672, 64725672, 121860109, 60556224, 44304252, 80404006, 82882421, 133295018, 161268620],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4883709, 4883709, 2939394, 2939394, 3886803, 6222686, 6222686, 6222686, 3216813, 6222686, 6222686, 6222686, 3216813, 6665949, 9181159, 4966179, 4818768, 2921764, 2383453]⟩,
⟨51440,94666528520,16164840030,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121260320, 121260320, 93132919, 59238619, 59238619, 59238619, 111529545, 59238619, 59238619, 59238619, 111529545, 55422631, 41911053, 78702900, 81022920, 133006290, 161071091],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3233607, 3233607, 4264379, 6817862, 6817862, 6817862, 3530744, 6817862, 6817862, 6817862, 3530744, 7297277, 9716269, 5083856, 4929367, 2928104, 2386743]⟩,
⟨59598,117503771031,16739223379,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 125115482, 125115482, 96093842, 61121960, 61121960, 61121960, 115075342, 61121960, 61121960, 61121960, 115075342, 57184653, 44984417, 80887472, 81661163, 133377077, 161324760],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 3125662, 3125662, 4126317, 6600722, 6600722, 6600722, 3407451, 6600722, 6600722, 6600722, 3407451, 7070584, 9040751, 4937423, 4891406, 2919962, 2382518]⟩,
⟨49350,90494298784,17337989123,0,0,0,0,[116369066, 116369066, 116369066, 116369066, 116369066, 116369066, 94698049, 94698049, 129133695, 129133695, 99179996, 63084956, 63084956, 63084956, 118771106, 63084956, 63084956, 63084956, 118771106, 59021198, 50085360, 82326396, 82326401, 133992482, 161745780],[3370564, 3370564, 3370564, 3370564, 3370564, 3370564, 4185324, 4185324, 3013150, 3013150, 3995850, 6391134, 6391134, 6391134, 3303306, 6391134, 6391134, 6391134, 3303306, 6842930, 8096217, 4851839, 4851839, 2906447, 2375507]⟩,
⟨29424,110095383700,27603533375,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 198029387, 198029387, 152094728, 96742196, 96742196, 96742196, 170456466, 96742196, 96742196, 96742196, 180975124, 90510334, 57725615, 89944016, 93732466, 134914244, 162376389],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2656816, 2656816, 1897400, 1897400, 2536233, 4098908, 4098908, 4098908, 2230441, 4098908, 4098908, 4098908, 2103391, 4396847, 7000987, 4425452, 4234096, 2886204, 2365005]⟩,
⟨50208,89344073605,16119982059,0,0,0,0,[108194570, 108194570, 108194570, 108194570, 108194570, 108194570, 80404006, 80404006, 120959199, 120959199, 92901645, 59091513, 59091513, 59091513, 111252588, 59091513, 59091513, 59091513, 111252588, 55285002, 45410278, 80973063, 80973068, 133428455, 161278435],[3646707, 3646707, 3646707, 3646707, 3646707, 3646707, 4966179, 4966179, 3242039, 3242039, 4276061, 6834823, 6834823, 6834823, 3540375, 6834823, 6834823, 6834823, 3540375, 7315801, 8952839, 4932332, 4932332, 2918833, 2383290]⟩,
⟨47855,89801782072,16416163002,0,0,0,0,[104235518, 104235518, 104235518, 104235518, 104235518, 104235518, 88888501, 88888501, 122946928, 122946928, 94428303, 60062568, 60062568, 60062568, 113080808, 60062568, 60062568, 60062568, 113080808, 56193504, 44627181, 80633546, 81302147, 133333978, 161295274],[3784369, 3784369, 3784369, 3784369, 3784369, 3784369, 4478766, 4478766, 3186382, 3186382, 4198949, 6722865, 6722865, 6722865, 3476805, 6722865, 6722865, 6722865, 3476805, 7198100, 9114496, 4952526, 4912759, 2920908, 2383009]⟩,
⟨47901,92754414755,15497599036,0,0,0,0,[99866403, 99866403, 99866403, 99866403, 99866403, 99866403, 85162668, 85162668, 116782173, 116782173, 89693517, 57050933, 57050933, 57050933, 107410755, 57050933, 57050933, 57050933, 107410755, 53375871, 43762975, 80019262, 80281538, 133229716, 160586905],[3966832, 3966832, 3966832, 3966832, 3966832, 3966832, 4683144, 4683144, 3358996, 3358996, 4438104, 7087788, 7087788, 7087788, 3673961, 7087788, 7087788, 7087788, 3673961, 7588323, 9295899, 4992794, 4974651, 2923198, 2394806]⟩]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 91529096284303316 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 91529096284303316 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 91529096284303316 ≤ 93807548378013646 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6248317223,0,277215612],
![0,0,0,0],
![676750697120,116519610213,2472277105,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1211000076],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7802389001,193739150,270929787],
![0,0,0,0],
![389291882552,379667703999,62131697624,1678137975],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070308713581,68515052418,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817897849632,91664823928,15731019661,577410463]
  | some i => match i.val with
    | 1 => ![448875089306,136913349695,15731019661,401976795]
    | 3 => ![414177904920,126467643261,18094626969,437366620]
    | 4 => ![414177904920,136518770043,15820303357,437366620]
    | 5 => ![762962038830,95416042374,15731019661,620579057]
    | 7 => ![841405244640,98346962269,15865657861,560088779]
    | 9 => ![749697960660,93318647866,15731019661,632440875]
    | 10 => ![822464886676,88302666103,18085455883,573821593]
    | 12 => ![725478177840,93869079750,16332558211,655180361]
    | 13 => ![850029383080,115394021190,17186351161,554514620]
    | 15 => ![1071287445540,90631030217,17648213161,493556634]
    | 16 => ![1458678140880,115210589067,27113660761,332336399]
    | 17 => ![880383592200,88194076518,16364423461,534895956]
    | 18 => ![849522686730,88829020143,16630315173,554842122]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136912569692,15729941242,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 122169722, 122169722, 93831377, 54538404, 54538404, 54538404, 112365970, 54538404, 54538404, 54538404, 113561891, 54538404, 39196622, 84937980, 89476294, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3208144, 3208144, 4229100, 7422375, 7422375, 7422375, 3501661, 7422375, 7422375, 7422375, 3460077, 7422375, 10401654, 4696508, 4449076, 2830296, 2311258]⟩,
⟨67524,126466863258,18093548550,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 138032858, 138032858, 106014920, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92102524, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 2817716, 2817716, 3722497, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4726839, 4316425, 2832564, 2311258]⟩,
⟨67524,136517990040,15819224938,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 122768941, 122768941, 94291602, 52960399, 52960399, 52960399, 112917104, 52960399, 52960399, 52960399, 114113025, 52960399, 38340451, 84428028, 89575498, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3191365, 3191365, 4205854, 7647630, 7647630, 7647630, 3482497, 7647630, 7647630, 7647630, 3440913, 7647630, 10640934, 4726839, 4444066, 2832564, 2311258]⟩,
⟨52162,95415262371,15729997707,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 122169722, 122169722, 93831377, 59682867, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 55403301, 45131632, 88472993, 89476294, 138176053, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3208144, 3208144, 4229100, 6766643, 6766643, 6766643, 3501661, 6766643, 6766643, 6766643, 3460077, 7299764, 9010361, 4499753, 4449076, 2814571, 2311258]⟩,
⟨53724,98346182266,15864631729,0,0,0,0,[104965722, 104965722, 104965722, 104965722, 104965722, 104965722, 89511194, 89511194, 123073333, 123073333, 94525388, 60124303, 60124303, 60124303, 113197069, 60124303, 60124303, 60124303, 114392990, 56845557, 47067260, 89625892, 89625892, 138409577, 165753258],[3758979, 3758979, 3758979, 3758979, 3758979, 3758979, 4447314, 4447314, 3182842, 3182842, 4194045, 6715747, 6715747, 6715747, 3472762, 6715747, 6715747, 6715747, 3431178, 7114211, 8631983, 4441520, 4441520, 2809443, 2308767]⟩,
⟨51492,93317867863,15730000677,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 122169722, 122169722, 93831377, 59682867, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 56432557, 44804335, 88278048, 89476294, 138136566, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3208144, 3208144, 4229100, 6766643, 6766643, 6766643, 3501661, 6766643, 6766643, 6766643, 3460077, 7167345, 9077926, 4509600, 4449076, 2815438, 2311258]⟩,
⟨54930,88301886100,18084432465,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 83521512, 83521512, 137971307, 137971307, 105967646, 67402330, 67402330, 67402330, 126899527, 67402330, 67402330, 67402330, 128095448, 63654754, 46599897, 89347521, 92092334, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4780757, 4780757, 2819068, 2819068, 3724140, 5969793, 5969793, 5969793, 3075708, 5969793, 5969793, 5969793, 3042222, 6332634, 8720507, 4455581, 4316939, 2810681, 2299905]⟩,
⟨51440,93868299747,16331531879,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126206893, 126206893, 96932091, 61655124, 61655124, 61655124, 116079171, 61655124, 61655124, 61655124, 117275092, 58277767, 44206698, 87922083, 90144670, 138064464, 166087846],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3095102, 3095102, 4090880, 6539251, 6539251, 6539251, 3378681, 6539251, 6539251, 6539251, 3345195, 6929950, 9201298, 4527580, 4415317, 2817022, 2303195]⟩,
⟨59598,115393241187,17185289173,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 89752641, 91093329, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 2951586, 2951586, 3904829, 6250532, 6250532, 6250532, 3231110, 6250532, 6250532, 6250532, 3197624, 6626686, 8591675, 4435118, 4367400, 2808879, 2298970]⟩,
⟨49350,90630250214,17647203137,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 91606509, 91606509, 139093934, 166792142],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 3908677, 3908677, 2883513, 2883513, 3804183, 6099922, 6099922, 6099922, 3151281, 6099922, 6099922, 6099922, 3117795, 6470336, 7679131, 4341479, 4341479, 2794414, 2291466]⟩,
⟨29424,115209809064,27112736531,0,0,0,0,[181970822, 181970822, 170456466, 181970822, 181970822, 181970822, 155178522, 155178522, 170456466, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 98698098, 102123673, 140247191, 167581125],[2091364, 2091364, 2230441, 2091364, 2091364, 2091364, 2484876, 2484876, 2230441, 1890951, 2529404, 4087882, 4087882, 4087882, 2083412, 4087882, 4087882, 4087882, 2068967, 4354504, 6471848, 4016222, 3871406, 2769087, 2278326]⟩,
⟨50208,88193296515,16363406115,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 90180076, 90180076, 138525615, 166307442],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 4966179, 4966179, 3089114, 3089114, 4083936, 6527205, 6527205, 6527205, 3373173, 6527205, 6527205, 6527205, 3339687, 6917374, 8452214, 4413528, 4413528, 2806895, 2299538]⟩,
⟨47855,88828240140,16629307368,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 89745194, 90475511, 138433743, 166340483],[3723768, 3723768, 3723768, 3723768, 3723768, 3723768, 4403696, 4403696, 3039147, 3039147, 4025995, 6437702, 6437702, 6437702, 3327216, 6437702, 6437702, 6437702, 3293730, 6823337, 8594043, 4435494, 4398606, 2808912, 2298988]⟩,
⟨47901,91664043925,15729996292,0,0,0,0,[102033162, 102033162, 102033162, 102033162, 102033162, 102033162, 87010407, 87010407, 122169722, 122169722, 93831377, 59631716, 59682867, 59682867, 112365970, 59682867, 59682867, 59682867, 113561891, 56432557, 46487203, 89280398, 89476294, 138339596, 165603660],[3875233, 3875233, 3875233, 3875233, 3875233, 3875233, 4573629, 4573629, 3208144, 3208144, 4229100, 6772540, 6766643, 6766643, 3501661, 6766643, 6766643, 6766643, 3460077, 7167345, 8741853, 4458971, 4449076, 2810980, 2311258]⟩]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 94398397865795164 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 94398397865795164 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 94398397865795164 ≤ 96676849959505494 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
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
![0,422756643363,68410287679,1641551844],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,994488665637,61999981574,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633240785,530133154]
  | some i => match i.val with
    | 1 => ![448875101376,133085856821,16597087730,401976795]
    | 3 => ![414177910492,122924458122,18896362882,437366651]
    | 4 => ![414177910492,133085856821,16597087730,437366651]
    | 5 => ![1065610887856,96815867354,16816542830,566026211]
    | 7 => ![1158599395122,96822735319,16822394848,518972166]
    | 9 => ![1046187356944,94958577804,17789606630,577948744]
    | 10 => ![1158196345492,96815867354,16816542830,519175566]
    | 12 => ![1003426657944,96165497884,17355714830,604195839]
    | 13 => ![1179585761624,97199379795,21031832721,509166666]
    | 15 => ![1660534575157,96815867354,16816542830,519175566]
    | 16 => ![2302476159944,128646463826,32508270656,273903814]
    | 17 => ![1380147108964,96815867354,16816542830,519175566]
    | 18 => ![1346213296342,97715717603,17439641003,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009311,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 151373602, 151373602, 116261147, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101072092, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2548242, 2548242, 3373585, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 3915862, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 166804981, 166804981, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 103626842, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2291252, 2291252, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3807860, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009311,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 151373602, 151373602, 116261147, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101072092, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2548242, 2548242, 3373585, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3915862, 2736079, 2238701]⟩,
⟨52162,96815087351,16815520876,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 101315931, 142866985, 170204344],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 3953602, 3905554, 2711554, 2234640]⟩,
⟨53724,96821955316,16821368716,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 152885732, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69877170, 54354662, 101321279, 101322433, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2523060, 2523060, 3341066, 5362333, 5362333, 5362333, 2760964, 5362333, 5362333, 5362333, 2760964, 5745347, 7448604, 3905328, 3905279, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587646,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 99940837, 102397113, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2414954, 2414954, 3201467, 5142195, 5142195, 5142195, 2684399, 5142195, 5142195, 5142195, 2684399, 5509155, 7859814, 3963686, 3859847, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519412,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 101315931, 101315931, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7450023, 3905554, 3905554, 2705501, 2234640]⟩,
⟨51440,96164717881,17354688498,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 99415727, 101915011, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2463450, 2463450, 3264092, 5240606, 5240606, 5240606, 2749136, 5240606, 5240606, 5240606, 2749136, 5615111, 8026073, 3985885, 3880228, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770733,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 181136993, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 101578995, 105999586, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2101436, 2101436, 2793827, 4764088, 4764088, 4764088, 2516168, 4764088, 4764088, 4764088, 2516168, 4824292, 7374683, 3894433, 3723030, 2704102, 2224400]⟩,
⟨49350,96815087351,16815532806,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66740172, 101315931, 101315931, 144638066, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6029898, 3905554, 3905554, 2672659, 2234640]⟩,
⟨29424,128645683823,32507346426,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166424662, 166424662, 202924353, 202924353, 198277555, 126117487, 126117487, 126117487, 202924353, 126117487, 126117487, 126117487, 202924353, 117993354, 82580408, 115368295, 118751184, 146549118, 173243587],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2297586, 2297586, 1838276, 1838276, 1894403, 3097605, 3097605, 3097605, 1838276, 3097605, 3097605, 3097605, 1838276, 3325083, 4836731, 3398585, 3303864, 2630690, 2196777]⟩,
⟨50208,96815087351,16815525484,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59821462, 101315931, 101315931, 143803356, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3841036, 3841036, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6750663, 3905554, 3905554, 2690990, 2234640]⟩,
⟨47855,97714937600,17438633198,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 157028323, 157028323, 120604206, 76712143, 76712143, 76712143, 144427259, 76712143, 76712143, 76712143, 144427259, 71770564, 58984132, 102008262, 102008262, 143702335, 170896675],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3939929, 3939929, 2454070, 2454070, 3251978, 5221571, 5221571, 5221571, 2677289, 5221571, 5221571, 5221571, 2677289, 5594616, 6847204, 3876285, 3876285, 2693209, 2225124]⟩,
⟨54277,104833708572,17632183942,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158327651, 158327651, 121602143, 77346897, 77346897, 77346897, 145622320, 77346897, 77346897, 77346897, 145622320, 72364428, 53809135, 101049788, 102223373, 143077996, 170868873],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2432431, 2432431, 3224036, 5177661, 5177661, 5177661, 2651044, 5177661, 5177661, 5177661, 2651044, 5547340, 7526476, 3916805, 3867192, 2706920, 2225460]⟩]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 101797826478199939 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 101797826478199939 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 101797826478199939 ≤ 104122289806834825 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,24708143805,0,293762400],
![0,0,0,0],
![932497502806,103221983480,6662630605,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798525979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,242454630],
![0,0,0,0],
![0,421513179882,67830383902,1661084231],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,994488665637,62806794989,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910472528,98390545952,15665136937,579224997]
  | some i => match i.val with
    | 1 => ![448875101376,137204511141,15665136937,401976795]
    | 3 => ![414177910492,126737177118,18033638027,437366651]
    | 4 => ![414177910492,137204511141,15665136937,437366651]
    | 5 => ![1065610887856,95944279397,16111501804,566026211]
    | 7 => ![1158599395122,96822735319,16822394855,518972166]
    | 9 => ![1046187356944,95330562957,17789606591,577948744]
    | 10 => ![1158196345492,96815504895,16816542676,519174949]
    | 12 => ![1003426657944,96537483037,17355714625,604195839]
    | 13 => ![1179585761624,115674324409,17127108325,509166666]
    | 15 => ![1378921101474,95944279397,16111501804,543690666]
    | 16 => ![1974588584704,122485350204,28034550737,332336399]
    | 17 => ![1128507186574,95944279397,16111501804,543690666]
    | 18 => ![1090899038884,95607705937,16719937151,553151270]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137203731138,15664058518,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149850719, 149850719, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 100175632, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2573604, 2573604, 3406889, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 3953760, 2733810, 2238701]⟩,
⟨67524,126736397115,18032559608,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165746699, 165746699, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102807300, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2308876, 2308876, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3842506, 2736079, 2238701]⟩,
⟨67524,137203731138,15664058518,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149850719, 149850719, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 100175632, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2573604, 2573604, 3406889, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3953760, 2736079, 2238701]⟩,
⟨52162,95943499394,16110479850,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 100671593, 142866985, 170456466],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 3953602, 3932793, 2711554, 2230441]⟩,
⟨53724,96821955316,16821368723,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 101321279, 101461474, 143143811, 170913899],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2444257, 2444257, 3239307, 5201658, 5201658, 5201658, 2665387, 5201658, 5201658, 5201658, 2665387, 5573177, 7448604, 3905328, 3899401, 2705474, 2224916]⟩,
⟨51492,95329782954,17788587607,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 99940837, 102536154, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2336152, 2336152, 3099708, 5078891, 5078891, 5078891, 2684399, 5078891, 5078891, 5078891, 2684399, 5339543, 7859814, 3963686, 3853969, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519258,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 101316329, 101454972, 143142611, 170913078],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2444911, 2444911, 3240152, 5202986, 5202986, 5202986, 2666180, 5202986, 5202986, 5202986, 2666180, 5574606, 7450023, 3905537, 3899676, 2705501, 2224926]⟩,
⟨51440,96536703034,17354688293,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 99415727, 102054052, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2384648, 2384648, 3162332, 5190364, 5190364, 5190364, 2749136, 5190364, 5190364, 5190364, 2749136, 5442941, 8026073, 3985885, 3874350, 2715619, 2228733]⟩,
⟨59598,115673544406,17126046337,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 101578995, 101800045, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2410199, 2410199, 3195327, 5132546, 5132546, 5132546, 2624080, 5132546, 5132546, 5132546, 2624080, 5498767, 7374683, 3894433, 3885088, 2704102, 2224400]⟩,
⟨49350,95943499394,16110491780,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 100671593, 100671593, 143799706, 170456466],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6754151, 3932793, 3932793, 2691070, 2230441]⟩,
⟨29424,122484570201,28033626507,0,0,0,0,[188151277, 170456466, 188151277, 188151277, 188151277, 188151277, 143821088, 143821088, 202924353, 232866919, 178851374, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 111341777, 113919425, 145573001, 172575791],[2016713, 2230441, 2016713, 2016713, 2016713, 2016713, 2690601, 2690601, 1838276, 1591688, 2129043, 3453148, 3453148, 3453148, 1838276, 3453148, 3453148, 3453148, 1838276, 3707960, 5378157, 3537273, 3447644, 2652127, 2204843]⟩,
⟨50208,95943499394,16110484458,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 100671593, 100671593, 143054227, 170456466],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7554599, 3932793, 3932793, 2707442, 2230441]⟩,
⟨47855,95606925934,16718929346,0,0,0,0,[106304716, 106304716, 106304716, 106304716, 106304716, 106304716, 82902190, 82902190, 156929915, 156929915, 120528624, 76664068, 76664068, 76664068, 144336747, 76664068, 76664068, 76664068, 144336747, 71725585, 52684120, 100489906, 101347632, 142942268, 170776016],[3712420, 3712420, 3712420, 3712420, 3712420, 3712420, 4817592, 4817592, 2455709, 2455709, 3254095, 5224897, 5224897, 5224897, 2679276, 5224897, 5224897, 5224897, 2679276, 5598197, 7687068, 3940474, 3904214, 2709900, 2226581]⟩,
⟨47901,98389765949,15664113568,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 149850719, 149850719, 115091509, 73205707, 73205707, 73205707, 137825635, 73205707, 73205707, 73205707, 137825635, 68490002, 51672706, 99986559, 100175632, 142820245, 169960505],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4988830, 4988830, 2573604, 2573604, 3406889, 5480367, 5480367, 5480367, 2822267, 5480367, 5480367, 5480367, 2822267, 5871063, 7845338, 3961753, 3953760, 2712580, 2238701]⟩]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 100543310391354201 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 100543310391354201 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 100543310391354201 ≤ 102821762485064531 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248299458750,32668639062,0,309301182],
![0,0,0,0],
![991296152218,103011770824,6409709001,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,791781758],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514215,0,241213789],
![0,0,0,0],
![0,420849908208,67500005180,1676291804],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,994826486727,63246240212,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![812602778328,90965713934,15808992151,581571432]
  | some i => match i.val with
    | 1 => ![448875101376,136568759103,15808992151,401976795]
    | 3 => ![414177910492,126148648999,18166807651,437366520]
    | 4 => ![414177910492,136077304045,15920196325,437366520]
    | 5 => ![762961993992,95054372512,15808992151,623822652]
    | 7 => ![839095252932,97597672963,16029210451,561581732]
    | 9 => ![749697950554,92956778824,15808992151,637268814]
    | 10 => ![822465020652,89971904140,17708746847,573821593]
    | 12 => ![725478111504,95091247182,16077336325,661821048]
    | 13 => ![850029486592,115394021190,17186351251,554514620]
    | 15 => ![1071287343592,90631028744,17648213251,493556634]
    | 16 => ![1562571221760,111288281078,25797917855,327506266]
    | 17 => ![880383630582,88193868704,16364423551,534896473]
    | 18 => ![850935408612,89025017665,16594052251,553928901]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136567979100,15807913732,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 149118744, 149118744, 114529311, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 99687360, 141853527, 169960505],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 7551015, 7551015, 2585794, 2585794, 3426438, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 3974401, 2733810, 2238701]⟩,
⟨67524,126147868996,18165729232,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 164943009, 164943009, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102307155, 141750234, 169960505],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2322261, 2322261, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3863650, 2736079, 2238701]⟩,
⟨67524,136076524042,15919117906,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 149865081, 149865081, 115102529, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 99810920, 141750234, 169960505],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2573365, 2573365, 3406506, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3969178, 2736079, 2238701]⟩,
⟨52162,95053592509,15807970197,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 149118744, 149118744, 114529311, 72848112, 72848112, 72848112, 137152385, 72848112, 72848112, 72848112, 137152385, 68155442, 49414143, 98862547, 99687360, 142547760, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5760019, 5760019, 2585794, 2585794, 3426438, 5508834, 5508834, 5508834, 2837052, 5508834, 5508834, 5508834, 2837052, 5901431, 8212422, 4009270, 3974401, 2718564, 2238701]⟩,
⟨53724,97596892960,16028184319,0,0,0,0,[104677539, 104677539, 104677539, 104677539, 104677539, 104677539, 74961713, 74961713, 150596718, 150596718, 115664456, 73570138, 73570138, 73570138, 138511756, 73570138, 73570138, 73570138, 138511756, 68830958, 51292768, 99797476, 99932047, 142774408, 170205192],[3768999, 3768999, 3768999, 3768999, 3768999, 3768999, 5342661, 5342661, 2561180, 2561180, 3390293, 5451355, 5451355, 5451355, 2807199, 5451355, 5451355, 5451355, 2807199, 5840113, 7905205, 3969746, 3964057, 2713587, 2234626]⟩,
⟨51492,92955998821,15807973167,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 149118744, 149118744, 114529311, 72848112, 72848112, 72848112, 137135912, 72848112, 72848112, 72848112, 137135912, 68155442, 49086846, 98699662, 99687360, 142508273, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5843020, 5843020, 2585794, 2585794, 3426438, 5508834, 5508834, 5508834, 2837414, 5508834, 5508834, 5508834, 2837414, 5901431, 8269086, 4016156, 3974401, 2719431, 2238701]⟩,
⟨54930,89971124137,17707723429,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 161868775, 161868775, 124321861, 77708037, 77708037, 77708037, 142152246, 77708037, 77708037, 77708037, 142152246, 73982911, 50882408, 99593254, 101798198, 142724900, 170627307],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5431840, 5431840, 2373458, 2373458, 3147883, 5152678, 5152678, 5152678, 2727250, 5152678, 5152678, 5152678, 2727250, 5418495, 7969865, 3978380, 3885166, 2714674, 2228377]⟩,
⟨51440,95090467179,16076309993,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 150919712, 150919712, 115912529, 73727929, 73727929, 73727929, 135466268, 73727929, 73727929, 73727929, 135466268, 68978584, 48489208, 98402238, 99985520, 142436171, 170258665],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5994577, 5994577, 2555801, 2555801, 3383347, 5438793, 5438793, 5438793, 2874081, 5438793, 5438793, 5438793, 2874081, 5826713, 8372552, 4028730, 3961797, 2721015, 2233735]⟩,
⟨59598,115393241187,17185289263,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 158362763, 158362763, 121629099, 77364043, 77364043, 77364043, 144052452, 77364043, 77364043, 77364043, 144052452, 72380469, 51562573, 99931749, 101217759, 142806958, 170683447],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5290518, 5290518, 2431847, 2431847, 3223281, 5176475, 5176475, 5176475, 2685520, 5176475, 5176475, 5176475, 2685520, 5546063, 7862692, 3964070, 3909704, 2712872, 2227699]⟩,
⟨49350,90630248741,17647203227,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 90968341, 90968341, 161462508, 161462508, 124009831, 78878344, 78878344, 78878344, 148505600, 78878344, 78878344, 78878344, 148505600, 73797224, 57022230, 101730939, 101730939, 143465641, 171134074],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4373713, 4373713, 2380224, 2380224, 3156620, 5071720, 5071720, 5071720, 2596005, 5071720, 5071720, 5071720, 2596005, 5433277, 7091481, 3888009, 3888009, 2698407, 2222256]⟩,
⟨29424,111287501075,25796993625,0,0,0,0,[173140333, 173140333, 173140333, 173140333, 173140333, 173140333, 124835975, 124835975, 202924353, 202924353, 166018619, 105598688, 105598688, 105598688, 193172949, 105598688, 105598688, 105598688, 193172949, 98796319, 69144914, 108681896, 110786166, 144928187, 172134652],[2198024, 2198024, 2198024, 2198024, 2198024, 2198024, 3133488, 3133488, 1838276, 1838276, 2304348, 3736970, 3736970, 3736970, 1956059, 3736970, 3736970, 3736970, 1956059, 4012070, 5811615, 3629762, 3556593, 2666288, 2210171]⟩,
⟨50208,88193088701,16363406205,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52311581, 100304506, 100304506, 142897323, 170577651],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5145762, 5145762, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7744670, 3948312, 3948312, 2710887, 2228977]⟩,
⟨47855,89024237662,16593044446,0,0,0,0,[106154610, 106154610, 106154610, 106154610, 106154610, 106154610, 75777941, 75777941, 154387602, 154387602, 118576011, 75422079, 75422079, 75422079, 141998433, 75422079, 75422079, 75422079, 141998433, 70563601, 51584931, 99942876, 100559649, 142809656, 170685292],[3717639, 3717639, 3717639, 3717639, 3717639, 3717639, 5286196, 5286196, 2498048, 2498048, 3308768, 5310814, 5310814, 5310814, 2730628, 5310814, 5310814, 5310814, 2730628, 5690701, 7859169, 3963599, 3937525, 2712813, 2227677]⟩,
⟨47901,90964933931,15807968782,0,0,0,0,[101372596, 101372596, 101372596, 101372596, 101372596, 101372596, 73135405, 73135405, 149118744, 149118744, 114529311, 72746862, 72848112, 72848112, 137152385, 72848112, 72848112, 72848112, 137152385, 68155442, 50639054, 99472145, 99687360, 142695540, 169960505],[3903158, 3903158, 3903158, 3903158, 3903158, 3903158, 5485963, 5485963, 2585794, 2585794, 3426438, 5516895, 5508834, 5508834, 2837052, 5508834, 5508834, 5508834, 2837052, 5901431, 8008211, 3983500, 3974401, 2715319, 2238701]⟩]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 98076290947128405 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 98076290947128405 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 98076290947128405 ≤ 100354743040838735 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11192360501,0,228520089],
![0,0,0,0],
![445671524068,85751880050,3078908710,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1046930282],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254628857],
![0,0,0,0],
![204728986164,443568300119,65820671808,1679100461],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,994674628766,66283555254,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316482200,106576877567,21592802732,458658599]
  | some i => match i.val with
    | 1 => ![448875101376,127850101015,17781810628,401976795]
    | 3 => ![414177908540,119713594523,19622903414,437366761]
    | 4 => ![414177908540,127850101015,17781810628,437366530]
    | 5 => ![1379631230592,105919416971,18188550340,537830517]
    | 7 => ![1510346136990,105721166681,18242680514,476911397]
    | 9 => ![1353569987976,105963032038,20647662554,550007517]
    | 10 => ![1509145258740,105702384831,18228175528,477318117]
    | 12 => ![1289118834180,106579636031,20338341366,584504517]
    | 13 => ![1519429815210,105865194875,19200292423,473839315]
    | 15 => ![2543720940316,105702384831,18228175528,477318117]
    | 16 => ![3200816907000,134886397661,47502290714,273903814]
    | 17 => ![2175876731920,105702384831,18228175528,477318117]
    | 18 => ![2116460797350,108232294538,19903342514,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127849321012,17780732209,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 96312565, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 3508407, 3508407, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4432940, 4117071, 2733810, 2238701]⟩,
⟨67524,119712814520,19621824995,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 58775380, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 98358224, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6871272, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4030591, 2736079, 2238701]⟩,
⟨67524,127849321012,17780732209,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 96312565, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4117071, 2736079, 2238701]⟩,
⟨52162,105918636968,18187528386,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 142734540, 142734540, 109626001, 69729300, 69729300, 69729300, 125830878, 69729300, 69729300, 69729300, 125830878, 65237536, 50092081, 95218072, 96764498, 143168014, 170412438],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2714462, 2714462, 3596934, 5758569, 5758569, 5758569, 3105630, 5758569, 5758569, 5758569, 3105630, 6170134, 8095053, 4163340, 4097965, 2704943, 2231174]⟩,
⟨53724,105720386678,18241654382,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 96823273, 96824643, 143557151, 170472582],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2706484, 2706484, 3587232, 5742990, 5742990, 5742990, 2958666, 5742990, 5742990, 5742990, 2958666, 6153087, 7596650, 4095480, 4095423, 2696397, 2230246]⟩,
⟨51492,105962252035,20646643570,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 94898035, 99496845, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2645980, 2645980, 3204444, 5146872, 5146872, 5146872, 3155935, 5146872, 5146872, 5146872, 3155935, 5514191, 8206386, 4176870, 3982455, 2706647, 2225357]⟩,
⟨54930,105701604828,18227152110,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 96808526, 96808526, 143553576, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 7600880, 4096104, 4096104, 2696476, 2230441]⟩,
⟨51440,106578856028,20337315034,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 94106563, 99153155, 142898560, 170278626],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2760718, 2760718, 3280342, 5217029, 5217029, 5217029, 3280342, 5217029, 5217029, 5217029, 3280342, 5589727, 8482084, 4215200, 3996985, 2710860, 2233403]⟩,
⟨59598,105864414872,19199230435,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 149524756, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 96934824, 97888656, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2579033, 2579033, 3415594, 5493042, 5493042, 5493042, 2874039, 5493042, 5493042, 5493042, 2874039, 5884584, 7564654, 4090765, 4050441, 2695803, 2221277]⟩,
⟨49350,105701604828,18227165504,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 78816597, 96808526, 96808526, 146633495, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3752340, 3752340, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 5075991, 4096104, 4096104, 2628837, 2230441]⟩,
⟨29424,134885617658,47501366484,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 200239588, 250671240, 202924353, 250671240, 165839924, 165839924, 165839924, 170456466, 165839924, 165839924, 165839924, 170456466, 155156984, 95030776, 117582566, 129335321, 148589662, 174639593],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1870704, 1445062, 1838276, 1445062, 2307324, 2307324, 2307324, 2230441, 2307324, 2307324, 2307324, 2230441, 2485235, 4171258, 3336585, 3008723, 2594605, 2179915]⟩,
⟨50208,105701604828,18227158182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 69739851, 96808526, 96808526, 145538427, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3752340, 3752340, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 5757611, 4096104, 4096104, 2652886, 2230441]⟩,
⟨47855,108231514535,19902334709,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 154243210, 154243210, 118465135, 75351569, 75351569, 75351569, 141865655, 75351569, 75351569, 75351569, 141865655, 70497633, 68273732, 98669823, 98669823, 145361547, 172317762],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2500453, 2500453, 3311873, 5315692, 5315692, 5315692, 2733544, 5315692, 5315692, 5315692, 2733544, 5695953, 5890694, 4017418, 4017418, 2656771, 2207959]⟩,
⟨60285,106576097564,21591714347,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 162936768, 162936768, 127173694, 80890784, 80890784, 80890784, 138562523, 80890784, 80890784, 80890784, 138562523, 75680028, 54649285, 97486041, 100547001, 143717820, 170456466],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 2355672, 2355672, 3068031, 4937226, 4937226, 4937226, 2806084, 4937226, 4937226, 4937226, 2806084, 5292970, 7406547, 4067462, 3938060, 2692869, 2230441]⟩]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 106354156272105772 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 106354156272105772 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 106354156272105772 ≤ 108745846132702412 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11252940090,0,228520089],
![0,0,0,0],
![61453573246,60736633911,802259875,124991918],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1140078524],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11604341709,0,284157297],
![0,0,0,0],
![495913627716,465760255055,66197890830,1511730091],
![5665026215859,0,0,0],
![40489543374509,0,0,0],
![0,993221210819,68182985067,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592802674,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,127850101015,17781810827,401976962]
    | 3 => ![414177926291,119653014934,19636611048,437366533]
    | 4 => ![414177926291,127850101015,17781810827,437366533]
    | 5 => ![1379631216054,105702384831,18228175727,538405387]
    | 7 => ![1510346136990,105721166681,18242680311,476911397]
    | 9 => ![1353570000539,105902390150,20647662827,552953887]
    | 10 => ![1509145258740,105702384831,18228175727,477317887]
    | 12 => ![1289118852635,106518724927,20338341469,588934087]
    | 13 => ![1519429815210,105865194875,19200292727,473839315]
    | 15 => ![2543720940316,105702384831,18228175727,477317887]
    | 16 => ![3458865342520,133507131833,44234263869,332336399]
    | 17 => ![2175876731920,105702384831,18228175727,477317887]
    | 18 => ![2116460797350,108232294538,19903342127,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127849321012,17780732408,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 87931957, 94202088, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4527081, 4210375, 2733810, 2238701]⟩,
⟨67524,119652234931,19635532629,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 96262977, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4548603, 4119167, 2736079, 2238701]⟩,
⟨67524,127849321012,17780732408,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 94202088, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4548603, 4210375, 2736079, 2238701]⟩,
⟨52162,105701604828,18227153773,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93354265, 94698049, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4253199, 4185324, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654179,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 94714165, 94714165, 143557151, 170472582],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 4038560, 6457107, 6457107, 6457107, 3641124, 6457107, 6457107, 6457107, 3641124, 6912245, 7947887, 4184643, 4184643, 2696397, 2230246]⟩,
⟨51492,105901610147,20646643843,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93034229, 97386368, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5709492, 5709492, 5709492, 4064865, 5709492, 5709492, 5709492, 4064865, 6115489, 8615674, 4269364, 4071676, 2706647, 2225357]⟩,
⟨54930,105701604828,18227152309,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 94698049, 94698049, 143553576, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 4041720, 6461990, 6461990, 6461990, 3644002, 6461990, 6461990, 6461990, 3644002, 6917374, 7952556, 4185324, 4185324, 2696476, 2230441]⟩,
⟨51440,106517944924,20337315137,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 92242757, 97042677, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5796322, 5796322, 5796322, 4265820, 5796322, 5796322, 5796322, 4265820, 6210084, 8921313, 4309342, 4086205, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230739,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95071017, 95778179, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3829884, 6135021, 6135021, 6135021, 3619350, 6135021, 6135021, 6135021, 3619350, 6573569, 7912568, 4169557, 4139662, 2695803, 2221277]⟩,
⟨49350,105701604828,18227165703,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 76520952, 94698049, 94698049, 146633495, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 5234797, 4185324, 4185324, 2628837, 2230441]⟩,
⟨29424,133506351830,44233339639,0,0,0,0,[170456466, 170456466, 202924353, 205309544, 202924353, 202924353, 197090776, 129133695, 250671240, 170456466, 202924353, 146945235, 147660677, 147660677, 202924353, 147660677, 147660677, 147660677, 242680181, 138148790, 99102608, 118887642, 123593702, 149357868, 175165150],[2230441, 2230441, 1838276, 1818633, 1838276, 1838276, 1908737, 3013150, 1445062, 2230441, 1838276, 2621991, 2610077, 2610077, 1838276, 2610077, 2610077, 2610077, 1510872, 2815170, 3999122, 3300043, 3168272, 2581812, 2173567]⟩,
⟨50208,105701604828,18227158381,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 67444206, 94698049, 94698049, 145538427, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 5965992, 4185324, 4185324, 2652886, 2230441]⟩,
⟨47855,108231514535,19902334322,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 96559345, 96559345, 145361547, 172317762],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2797274, 2797274, 3697638, 5925784, 5925784, 5925784, 3050151, 5925784, 5925784, 5925784, 3050151, 6347079, 6099074, 4106638, 4106638, 2656771, 2207959]⟩,
⟨60285,106576097564,21591714289,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 95622234, 98436523, 143717820, 171306598],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 2954800, 2954800, 3511754, 5462799, 5462799, 5462799, 3511754, 5462799, 5462799, 5462799, 3511754, 5852322, 7738043, 4146254, 4027280, 2692869, 2220173]⟩]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 105121147220520792 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 105121147220520792 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 105121147220520792 ≤ 107512837081117432 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12271337674,0,228520089],
![0,0,0,0],
![445671524068,85648693623,3822268816,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1026115999],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,259938605],
![0,0,0,0],
![204728986164,443671486545,65140474748,1702545984],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,994571442340,66963752314,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164880912,107172860640,17038450668,538649429]
  | some i => match i.val with
    | 1 => ![448875101376,131135300441,17038450668,401976795]
    | 3 => ![414177908540,121118789867,19304941368,437366530]
    | 4 => ![414177908540,131135300441,17038450668,437366624]
    | 5 => ![1379631230592,104840650115,17464020168,529889529]
    | 7 => ![1510346136990,105721166681,18242680368,476911397]
    | 9 => ![1353569987976,104884054866,20647662527,542066529]
    | 10 => ![1509145258740,105702129349,18228175444,477317571]
    | 12 => ![1289118834180,105500260606,20338341456,576563529]
    | 13 => ![1519429815210,105865194875,19200292419,473839315]
    | 15 => ![1740316220004,104726594085,17484815568,498132129]
    | 16 => ![2395458033520,129032968155,34174375068,332336399]
    | 17 => ![1447600892352,104726594085,17484815568,498132129]
    | 18 => ![1398077624970,104809421046,17986616250,521271129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372249,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 95556791, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 3508407, 3508407, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4432940, 4149021, 2733810, 2238701]⟩,
⟨67524,121118009864,19303862949,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 98075114, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4042559, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372249,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 59367283, 92999873, 61354200, 38340451, 89369676, 95556791, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6803028, 4271099, 6573946, 10640934, 4454462, 4149021, 2736079, 2238701]⟩,
⟨52162,104839870112,17462998214,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 142860913, 142860913, 109723061, 69791037, 69791037, 69791037, 125830878, 69791037, 69791037, 69791037, 125830878, 65295295, 50092081, 95218072, 96029646, 143168014, 170433360],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2711687, 2711687, 3593559, 5752965, 5752965, 5752965, 3105630, 5752965, 5752965, 5752965, 3105630, 6164204, 8095053, 4163340, 4129031, 2704943, 2230826]⟩,
⟨53724,105720386678,18241654236,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 148086823, 148086823, 113736775, 72344022, 72344022, 72344022, 134841962, 72344022, 72344022, 72344022, 134841962, 67683824, 53317536, 96823273, 96894824, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2602980, 2602980, 3453996, 5548964, 5548964, 5548964, 2887791, 5548964, 5548964, 5548964, 2887791, 5944241, 7596650, 4095480, 4092456, 2696397, 2221500]⟩,
⟨51492,104883274863,20646643543,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 124034295, 80229210, 80229210, 80229210, 124034295, 80229210, 80229210, 80229210, 124034295, 75061070, 49449007, 94898035, 99567026, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2645980, 2645980, 3155935, 4978270, 4978270, 4978270, 3155935, 4978270, 4978270, 4978270, 3155935, 5335788, 8206386, 4176870, 3979489, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 147989475, 147989475, 113662008, 72296465, 72296465, 72296465, 134759176, 72296465, 72296465, 72296465, 134759176, 67639331, 53287903, 96808526, 96878707, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2604601, 2604601, 3456595, 5552750, 5552750, 5552750, 2889609, 5552750, 5552750, 5552750, 2889609, 5948280, 7600880, 4096104, 4093137, 2696476, 2221530]⟩,
⟨51440,105499480603,20337315124,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 78897140, 78897140, 78897140, 119591226, 78897140, 78897140, 78897140, 119591226, 74112233, 47858641, 94106563, 99223336, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2760718, 2760718, 3280342, 5070419, 5070419, 5070419, 3280342, 5070419, 5070419, 5070419, 3280342, 5408199, 8482084, 4215200, 3994018, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230431,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 154513750, 154513750, 118672920, 75483734, 75483734, 75483734, 135468169, 75483734, 75483734, 75483734, 135468169, 70621285, 53541682, 96934824, 97958837, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2495947, 2495947, 3306055, 5306549, 5306549, 5306549, 2874039, 5306549, 5306549, 5306549, 2874039, 5686109, 7564654, 4090765, 4047475, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805544,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 106308224, 106308224, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 58992170, 96052752, 96052752, 144241769, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3712298, 3712298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 6846277, 4128054, 4128054, 2681362, 2230441]⟩,
⟨29424,129032188152,34173450838,0,0,0,0,[170456466, 194184326, 170456466, 194184326, 194184326, 194184326, 165135657, 165135657, 202924353, 202924353, 195858911, 124579086, 124579086, 124579086, 195858911, 124579086, 124579086, 124579086, 170456466, 116554053, 75158129, 107692611, 114596707, 146192118, 172999351],[2230441, 1943843, 2230441, 1943843, 1943843, 1943843, 2319052, 2319052, 1838276, 1838276, 1923616, 3140681, 3140681, 3140681, 1923616, 3140681, 3140681, 3140681, 2230441, 3365384, 5329073, 3664161, 3424094, 2638530, 2199727]⟩,
⟨50208,104725814082,17483798222,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 130516502, 69859219, 69859219, 69859219, 130516502, 65359085, 51769268, 96052752, 96052752, 143370359, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3969925, 3969925, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2982783, 5746776, 5746776, 5746776, 2982783, 6157655, 7830123, 4128054, 4128054, 2700499, 2230441]⟩,
⟨47855,104808641043,17985608445,0,0,0,0,[113333136, 113333136, 113333136, 113333136, 113333136, 113333136, 96379261, 96379261, 146368272, 146368272, 112416857, 71504468, 71504468, 71504468, 127102515, 71504468, 71504468, 71504468, 127102515, 66898352, 50547255, 95444597, 96610308, 143222929, 170968026],[3468031, 3468031, 3468031, 3468031, 3468031, 3468031, 4114251, 4114251, 2634662, 2634662, 3499891, 5615800, 5615800, 5615800, 3070024, 5615800, 5615800, 5615800, 3070024, 6015540, 8022675, 4153764, 4104483, 2703737, 2224262]⟩,
⟨47901,107172080637,17037427299,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 129133695, 140004744, 107529405, 68395728, 68395728, 68395728, 124626799, 68395728, 68395728, 68395728, 124626799, 63989868, 49661089, 95003582, 95556791, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4225455, 4225455, 3013150, 2774411, 3669836, 5879620, 5879620, 5879620, 3139345, 5879620, 5879620, 5879620, 3139345, 6298229, 8169669, 4172408, 4149021, 2706085, 2238701]⟩]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 102454504252064632 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 102454504252064632 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 102454504252064632 ≤ 104732956345774962 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12228730836,0,228520089],
![0,0,0,0],
![61453573246,60736633911,1545619981,124991918],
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
![495913627716,465390686303,66197890830,1511730091],
![5702311223674,0,0,0],
![40452258366694,0,0,0],
![0,993590779571,68182985067,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244219388,105021936321,17709998321,491826744]
  | some i => match i.val with
    | 1 => ![448875089306,131135300441,17038450721,401976945]
    | 3 => ![414177944020,121118789867,19304941421,437366533]
    | 4 => ![414177944020,131135300441,17038450721,437366533]
    | 5 => ![1379631216054,104726594085,17484815621,538405370]
    | 7 => ![1510346136990,105721166681,18242680421,476911397]
    | 9 => ![1353570018268,104926599404,20647662498,552953870]
    | 10 => ![1509145258740,105702129349,18228175507,477317571]
    | 12 => ![1289118834180,105542930065,20338341318,588934070]
    | 13 => ![1519429815210,105865194875,19200292511,473839315]
    | 15 => ![1955314142071,104726594085,17484815621,498132170]
    | 16 => ![2589745996788,132459048250,37840174463,273903814]
    | 17 => ![1514112196988,104726594085,17484815621,498132170]
    | 18 => ![1571218888706,105631767939,18174577222,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372302,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88389824, 94202088, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4503954, 4210375, 2733810, 2238701]⟩,
⟨67524,121118009864,19303863002,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87963737, 96720411, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4525476, 4099829, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372302,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87963737, 94202088, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4525476, 4210375, 2736079, 2238701]⟩,
⟨52162,104725814082,17483793667,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93812132, 94698049, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4230072, 4185324, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 95417334, 95540121, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 3876573, 6206881, 6206881, 6206881, 3641124, 6206881, 6206881, 6206881, 3641124, 6649343, 7947887, 4154916, 4149726, 2696397, 2221500]⟩,
⟨51492,104925819401,20646643514,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 93492096, 98212323, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5515466, 5515466, 5515466, 4064865, 5515466, 5515466, 5515466, 4064865, 5908506, 8615674, 4246237, 4036758, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152089,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 95402587, 95524004, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 3879733, 6211763, 6211763, 6211763, 3644002, 6211763, 6211763, 6211763, 3644002, 6654473, 7952556, 4155540, 4150407, 2696476, 2221530]⟩,
⟨51440,105542150062,20337314986,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 92700623, 97868633, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5596203, 5596203, 5596203, 4265820, 5596203, 5596203, 5596203, 4265820, 5994634, 8921313, 4286215, 4051288, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230523,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 95528884, 96604134, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3690413, 5913787, 5913787, 5913787, 3619350, 5913787, 5913787, 5913787, 3619350, 6334384, 7912568, 4150201, 4104745, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805597,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 94698049, 94698049, 144881815, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 6502349, 4185324, 4185324, 2667306, 2230441]⟩,
⟨29424,132458268247,37839250233,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 178529297, 178529297, 202924353, 202924353, 182765721, 129133695, 129133695, 129133695, 182765721, 129133695, 129133695, 129133695, 182765721, 120815265, 77656644, 108672565, 117315114, 146770511, 173395049],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2132933, 2132933, 1838276, 1838276, 2081763, 3013150, 3013150, 3013150, 2081763, 3013150, 3013150, 3013150, 2081763, 3246069, 5156233, 3630086, 3344074, 2625828, 2194947]⟩,
⟨50208,104725814082,17483798275,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 104378338, 104378338, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 108614762, 62394813, 62394813, 62394813, 108614762, 58375513, 51114824, 94698049, 94698049, 143568362, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3779403, 3779403, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3632096, 6461990, 6461990, 6461990, 3632096, 6917374, 7933244, 4185324, 4185324, 2696151, 2230441]⟩,
⟨47855,105630987936,18173569417,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 95464450, 95464450, 143738368, 171222868],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3642516, 3642516, 2942512, 2942512, 3891413, 6229805, 6229805, 6229805, 3495208, 6229805, 6229805, 6229805, 3495208, 6673429, 7711206, 4152925, 4152925, 2692417, 2221184]⟩,
⟨54277,105021156318,17708941478,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 94875756, 94948252, 143425860, 170706669],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 3915593, 3915593, 3161358, 3161358, 3992650, 6386190, 6386190, 6386190, 3746838, 6386190, 6386190, 6386190, 3746838, 6837735, 8122481, 4177812, 4174747, 2699280, 2227419]⟩]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 102519766679518212 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 102519766679518212 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 102519766679518212 ≤ 104844230008153098 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12174459635,0,228520089],
![0,0,0,0],
![61453573246,60214982810,1816432466,124991918],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1091460565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11430999528,0,289192049],
![0,0,0,0],
![495913627716,466044323915,65927078345,1534499015],
![5706483509463,0,0,0],
![40448086080905,0,0,0],
![0,993632135241,68201172682,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164846080,107227131841,17020262982,545826770]
  | some i => match i.val with
    | 1 => ![448875106199,131215678636,17020262907,401976795]
    | 3 => ![414177909986,121193197536,19288105121,437366533]
    | 4 => ![414177909986,131215678636,17020262907,437366533]
    | 5 => ![1379631235415,104780865286,17466627807,536076170]
    | 7 => ![1510346136990,105721166681,18242680421,476911397]
    | 9 => ![1353569987976,104980870605,20647662563,550624670]
    | 10 => ![1509145258740,105702129349,18228175460,477317571]
    | 12 => ![1289118834527,105597200442,20338341323,586604870]
    | 13 => ![1519429815210,105865194875,19200292486,473839315]
    | 15 => ![1666840895520,104726636246,17484815621,498132170]
    | 16 => ![2131587759520,120648002922,37516131821,328129384]
    | 17 => ![1447600897175,104726636246,17484815621,498132170]
    | 18 => ![1418644466520,104728864917,17978080421,516737309]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131214898633,17019184488,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88441061, 94181879, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4501366, 4211396, 2733810, 2238701]⟩,
⟨67524,121192417533,19287026702,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88014973, 96701704, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4522888, 4100620, 2736079, 2238701]⟩,
⟨67524,131214898633,17019184488,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88014973, 94181879, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4522888, 4211396, 2736079, 2238701]⟩,
⟨52162,104780085283,17465605853,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 99344049, 63223091, 63223091, 63223091, 99344049, 63223091, 63223091, 63223091, 99344049, 59150436, 47796436, 93863369, 94677840, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 3988915, 6376952, 6376952, 6376952, 3988915, 6376952, 6376952, 6376952, 3988915, 6828029, 8493867, 4227484, 4186345, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 103397413, 65767526, 65767526, 65767526, 108355132, 65767526, 65767526, 65767526, 108355132, 61530965, 51021891, 95468570, 95540121, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 3817559, 6118187, 6118187, 6118187, 3641124, 6118187, 6118187, 6118187, 3641124, 6553566, 7947887, 4152750, 4149726, 2696397, 2221500]⟩,
⟨51492,104980090602,20646643579,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 73652714, 73652714, 73652714, 97547466, 73652714, 73652714, 73652714, 97547466, 68908211, 47153362, 93543332, 98212323, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5444781, 5444781, 5444781, 4064865, 5444781, 5444781, 5444781, 4064865, 5833101, 8615674, 4243649, 4036758, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152042,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 103322645, 65719969, 65719969, 65719969, 108272346, 65719969, 65719969, 65719969, 108272346, 61486472, 50992258, 95453823, 95524004, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 3820720, 6122504, 6122504, 6122504, 3644002, 6122504, 6122504, 6122504, 3644002, 6558696, 7952556, 4153374, 4150407, 2696476, 2221530]⟩,
⟨51440,105596420439,20337314991,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 72638546, 72638546, 72638546, 93104397, 72638546, 72638546, 72638546, 93104397, 67959373, 45562996, 92751860, 97868633, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5525518, 5525518, 5525518, 4265820, 5525518, 5525518, 5525518, 4265820, 5919229, 8921313, 4283627, 4051288, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230498,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 108333558, 68907238, 68907238, 68907238, 108981339, 68907238, 68907238, 68907238, 108981339, 64468426, 51246037, 95580121, 96604134, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3641874, 5833189, 5833189, 5833189, 3619350, 5833189, 5833189, 5833189, 3619350, 6249097, 7912568, 4148035, 4104745, 2695803, 2221277]⟩,
⟨49350,104725856243,17483805597,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105227039, 105227039, 129538492, 129538492, 99490892, 63282723, 63282723, 63282723, 119143414, 63282723, 63282723, 63282723, 119143414, 59206226, 54883481, 94698049, 94698049, 144023034, 170476674],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3749892, 3749892, 3004261, 3004261, 3982707, 6370830, 6370830, 6370830, 3292881, 6370830, 6370830, 6370830, 3292881, 6821597, 7373117, 4185324, 4185324, 2686166, 2230197]⟩,
⟨29424,120647222919,37515207591,0,0,0,0,[172794065, 172794065, 172794065, 172794065, 172794065, 172794065, 146945235, 146945235, 170456466, 170456466, 151181659, 128959169, 128959169, 128959169, 146945235, 128959169, 128959169, 128959169, 146945235, 120651981, 66351349, 103097532, 116955067, 145406579, 172461937],[2202206, 2202206, 2202206, 2202206, 2202206, 2202206, 2621991, 2621991, 2230441, 2230441, 2551439, 3018037, 3018037, 3018037, 2621991, 3018037, 3018037, 3018037, 2621991, 3250641, 6065193, 3830237, 3354155, 2655782, 2206218]⟩,
⟨50208,104725856243,17483798275,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 122329315, 122329315, 99490892, 63282723, 63282723, 63282723, 104029672, 63282723, 63282723, 63282723, 104029672, 59206226, 49473623, 94698049, 94698049, 143370359, 170476674],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3969925, 3969925, 3203675, 3203675, 3982707, 6370830, 6370830, 6370830, 3791527, 6370830, 6370830, 6370830, 3791527, 6821597, 8202124, 4185324, 4185324, 2700499, 2230197]⟩,
⟨47855,104728084914,17977072616,0,0,0,0,[115000349, 113333136, 115000349, 115000349, 115000349, 115000349, 97797070, 97797070, 119981994, 119981994, 102033495, 64899985, 64899985, 64899985, 102033495, 64899985, 64899985, 64899985, 102033495, 60719309, 48759105, 94342457, 95246121, 143284156, 171009914],[3410059, 3468031, 3410059, 3410059, 3410059, 3410059, 4054313, 4054313, 3269401, 3269401, 3875219, 6204789, 6204789, 6204789, 3875219, 6204789, 6204789, 6204789, 3875219, 6647146, 8325826, 4203285, 4162154, 2702392, 2223756]⟩,
⟨47901,107226351838,17019239613,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 115403567, 115403567, 97096292, 61759600, 61759600, 61759600, 98139970, 61759600, 61759600, 61759600, 98139970, 57781219, 47365444, 93648878, 94181879, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4225455, 4225455, 3397598, 3397598, 4083939, 6527205, 6527205, 6527205, 4039817, 6527205, 6527205, 6527205, 4039817, 6993833, 8575503, 4238318, 4211396, 2706085, 2238701]⟩]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 101222478143075421 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 101222478143075421 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 101222478143075421 ≤ 103500930236785751 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![1383323116826,118199250473,7038439817,0],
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
![0,457530967041,79132813712,1327864533],
![8489993979304,0,0,0],
![38558561787600,0,0,0],
![0,913953998622,54581379056,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998501,491827455]
  | some i => match i.val with
    | 1 => ![448875083390,129162639614,17484815361,401976818]
    | 3 => ![414177904920,120910976897,19351968401,437366520]
    | 4 => ![414177904920,129162639614,17484815361,437366520]
    | 5 => ![1379631211824,104726449059,17484815464,524484564]
    | 7 => ![1510346136990,105721166681,18242680601,476911755]
    | 9 => ![1353569983128,103690563980,20647662435,535429955]
    | 10 => ![1509145258740,105702129349,18228175715,477317655]
    | 12 => ![1289118836008,104936760482,20338341459,562498636]
    | 13 => ![1519429815210,105865194875,19200292539,473839315]
    | 15 => ![1955314142071,104726449059,17484815464,498132100]
    | 16 => ![2858963651370,144830184791,34430697101,273903814]
    | 17 => ![1644122407595,104726449059,17484815464,498132100]
    | 18 => ![1612226968170,105631767939,18174577115,478818855]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161859611,17483736942,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 111504922, 115173298, 147760845, 175818840],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 3531601, 3404045, 2608408, 2165671]⟩,
⟨67524,120910196894,19350889982,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 177116747, 177116747, 136032936, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 117247913, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2149994, 2149994, 2861636, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3543747, 3345956, 2610129, 2165671]⟩,
⟨67524,129161859611,17483736942,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 111155610, 115173298, 147657552, 175818840],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 3543747, 3404045, 2610129, 2165671]⟩,
⟨52162,104725669056,17483793510,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 129133695, 75224606, 74701164, 115173298, 115173298, 149075332, 175818840],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 3013150, 5324475, 5361315, 3404045, 3404045, 2586517, 2165671]⟩,
⟨53724,105720386678,18241654469,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 116015371, 116015371, 149464469, 176660912],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2243508, 2243508, 2987209, 4818388, 4818388, 4818388, 2470260, 4818388, 4818388, 4818388, 2470260, 5163656, 5137557, 3380467, 3380467, 2580037, 2155500]⟩,
⟨51492,103689783977,20646643451,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 115173298, 115173298, 148997748, 176735714],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2044960, 2044960, 2714962, 4394984, 4394984, 4394984, 2294223, 4394984, 4394984, 4394984, 2294223, 4697186, 5412510, 3404045, 3404045, 2587809, 2154597]⟩,
⟨54930,105701349346,18227152297,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 115999254, 115999254, 149460894, 176644796],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2245129, 2245129, 2988851, 4821217, 4821217, 4821217, 2471751, 4821217, 4821217, 4821217, 2471751, 5166734, 5139607, 3380918, 3380918, 2580096, 2155695]⟩,
⟨51440,104935980479,20337315127,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 170456466, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 115038970, 117548145, 148805878, 176604449],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2070035, 2230441, 2749978, 4493199, 4493199, 4493199, 2353814, 4493199, 4493199, 4493199, 2353814, 4753620, 5539116, 3408716, 3337549, 2591005, 2156182]⟩,
⟨59598,105864414872,19199230551,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 117079384, 117079384, 149491511, 177073514],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2162290, 2162290, 2878806, 4631645, 4631645, 4631645, 2371816, 4631645, 4631645, 4631645, 2371816, 4961254, 5122051, 3350674, 3350674, 2579586, 2150517]⟩,
⟨49350,104725669056,17483805440,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 115173298, 115173298, 150789133, 175818840],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4477860, 3404045, 3404045, 2557976, 2165671]⟩,
⟨29424,144829404788,34429772871,0,0,0,0,[202924353, 202924353, 231078418, 202924353, 202924353, 231078418, 173403768, 173403768, 250671240, 202924353, 202924353, 135964272, 135964272, 135964272, 202924353, 135964272, 135964272, 135964272, 146945235, 127205838, 111204456, 130843307, 134002056, 153479287, 179801689],[1838276, 1838276, 1606417, 1838276, 1838276, 1606417, 2194842, 2194842, 1445062, 1838276, 1838276, 2863144, 2863144, 2863144, 1838276, 2863144, 2863144, 2863144, 2621991, 3067131, 3542048, 2975606, 2906236, 2513175, 2117564]⟩,
⟨50208,104725669056,17483798118,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 115173298, 115173298, 149862719, 175818840],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3724491, 3724491, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4917192, 3404045, 3404045, 2573404, 2165671]⟩,
⟨47855,105630987936,18173569310,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 115939700, 115939700, 149767767, 176585242],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2251119, 2251119, 2994918, 4831669, 4831669, 4831669, 2477261, 4831669, 4831669, 4831669, 2477261, 5178107, 4964003, 3382586, 3382586, 2574986, 2156414]⟩,
⟨54277,105021156318,17708941658,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 115423502, 115423502, 149333178, 176069043],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2303046, 2303046, 3056957, 4922266, 4922266, 4922266, 2525020, 4922266, 4922266, 4922266, 2525020, 5276691, 5212838, 3397040, 3397040, 2582223, 2162649]⟩]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 109685975224258436 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 109685975224258436 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 109685975224258436 ≤ 112010438552893322 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![640844028636,91213786186,4680954631,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,904699731],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8355222918,0,225324021],
![0,0,0,0],
![0,490390831006,74821395148,1454406200],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,908880870579,61721772411,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401639150,116976068959,20479613827,421757557]
  | some i => match i.val with
    | 1 => ![448875072656,131246336823,17013325771,401976915]
    | 3 => ![414177910152,131246345707,17013325771,437366520]
    | 4 => ![414177910152,131246345707,17013325771,437366520]
    | 5 => ![1841742245650,117873629167,18226608451,532300320]
    | 7 => ![2031583368676,116447683673,20105350033,429976695]
    | 9 => ![1844381717380,117461178261,24190030305,488700566]
    | 10 => ![2028971149360,116411194261,20079497255,430545266]
    | 12 => ![1706045917540,117941535682,24478384123,532283966]
    | 13 => ![2016829210360,116241795882,19959336265,434370266]
    | 15 => ![2903449850410,115290858773,19285882410,447973766]
    | 16 => ![4000026819360,139675832935,47308294340,273903814]
    | 17 => ![2496031333553,115290858773,19285882410,447973766]
    | 18 => ![2477244329360,116364409008,20046367951,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247352,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 102526396, 107239528, 147760845, 175818840],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 3854381, 3679915, 2608408, 2165671]⟩,
⟨67524,131245565704,17012247352,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107239528, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 3869149, 3679915, 2610129, 2165671]⟩,
⟨67524,131245565704,17012247352,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107239528, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 3869149, 3679915, 2610129, 2165671]⟩,
⟨52162,117872849164,18225586497,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153741931, 153741931, 118080127, 75106676, 75106676, 75106676, 139308715, 75106676, 75106676, 75106676, 139308715, 70268515, 61916512, 108436597, 108587620, 149508516, 177085148],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2508801, 2508801, 3322653, 5332633, 5332633, 5332633, 2789697, 5332633, 5332633, 5332633, 2789697, 5714192, 6511096, 3638291, 3633040, 2579303, 2150376]⟩,
⟨53724,116446903670,20104323901,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166350935, 166350935, 127764362, 81266484, 81266484, 81266484, 149848420, 81266484, 81266484, 81266484, 149848420, 76031527, 66600940, 110347813, 110675110, 150073671, 177471790],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2298813, 2298813, 3051492, 4914880, 4914880, 4914880, 2573642, 4914880, 4914880, 4914880, 2573642, 5268654, 6042537, 3571835, 3560454, 2569891, 2145706]⟩,
⟨51492,117460398258,24189011321,0,0,0,0,[122501437, 122501437, 122501437, 122501437, 122501437, 122501437, 103876526, 103876526, 166835017, 166835017, 139455253, 94658879, 94658879, 94658879, 139455253, 94658879, 94658879, 94658879, 139455253, 88561221, 61981641, 108463169, 115213644, 149516374, 177090524],[3198855, 3198855, 3198855, 3198855, 3198855, 3198855, 3797305, 3797305, 2290752, 2290752, 2786479, 4187303, 4187303, 4187303, 2786479, 4187303, 4187303, 4187303, 2786479, 4495297, 6504409, 3637367, 3402916, 2579172, 2150311]⟩,
⟨54930,116410414258,20078473837,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 166177427, 166177427, 127631101, 81181721, 81181721, 81181721, 149703387, 81181721, 81181721, 81181721, 149703387, 75952224, 66536480, 110321514, 110646385, 150065894, 177466470],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2301703, 2301703, 3055224, 4919922, 4919922, 4919922, 2576058, 4919922, 4919922, 4919922, 2576058, 5274140, 6048388, 3572750, 3561453, 2570021, 2145770]⟩,
⟨51440,117940755679,24477357791,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 107070480, 115534037, 149104550, 176808781],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2443768, 2443768, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 6895166, 3685793, 3393945, 2586031, 2153714]⟩,
⟨59598,116241015879,19958274277,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165370977, 165370977, 127011714, 80787751, 80787751, 80787751, 149029285, 80787751, 80787751, 80787751, 146945235, 75583632, 66236872, 110199276, 110512873, 150029748, 177441741],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2315133, 2315133, 3072567, 4943354, 4943354, 4943354, 2587284, 4943354, 4943354, 4943354, 2621991, 5299638, 6075584, 3577000, 3566096, 2570623, 2146069]⟩,
⟨49350,115290078770,19284872386,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 88114693, 109764591, 109764591, 152669207, 178343903],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2390406, 2390406, 3169767, 5092379, 5092379, 5092379, 2605369, 5092379, 5092379, 5092379, 2605369, 5455520, 4517851, 3592115, 3592115, 2526666, 2135172]⟩,
⟨29424,139675052932,47307370110,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 208239999, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 130165022, 140900604, 155933703, 181480840],[1838276, 1838276, 1838276, 1838276, 1794500, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 3404045, 2990502, 2754737, 2472300, 2097283]⟩,
⟨50208,115290078770,19284865064,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 146945235, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 78061434, 109764591, 109764591, 151456327, 178343903],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2390406, 2621991, 3169767, 5092379, 5092379, 5092379, 2605369, 5092379, 5092379, 5092379, 2605369, 5455520, 5128231, 3592115, 3592115, 2546865, 2135172]⟩,
⟨47855,116363629005,20045360146,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 165955082, 165955082, 127460331, 81073100, 81073100, 81073100, 152637681, 81073100, 81073100, 81073100, 152637681, 75850600, 77597854, 110609575, 110609575, 151400398, 178379450],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2305406, 2305406, 3060005, 4926382, 4926382, 4926382, 2527191, 4926382, 4926382, 4926382, 2527191, 5281170, 5160300, 3562733, 3562733, 2547796, 2134743]⟩,
⟨60285,116975288956,20478525442,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 168862773, 168862773, 129693558, 82493579, 82493579, 82493579, 151948033, 82493579, 82493579, 82493579, 151948033, 77179575, 67534125, 110728547, 111090959, 150186255, 177548813],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2256982, 2256982, 3000855, 4841896, 4841896, 4841896, 2538676, 4841896, 4841896, 4841896, 2538676, 5189235, 5957830, 3558596, 3545995, 2568016, 2144776]⟩]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 115030847837709938 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 115030847837709938 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 115030847837709938 ≤ 117422537698306578 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14613531970,0,200503988],
![0,0,0,0],
![640844028636,93131517443,4640743949,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907481390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8376883030,0,238013957],
![0,0,0,0],
![0,488310758665,74636236647,1446771046],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,910166821536,61906930912,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1822677004552,116342518649,18084808592,531860911]
  | some i => match i.val with
    | 1 => ![448875072656,131068630072,17053536453,401976915]
    | 3 => ![414177910152,131068638956,17053536453,437366520]
    | 4 => ![414177910152,131068638956,17053536453,437366520]
    | 5 => ![1841742215462,115876411861,18226608634,521250684]
    | 7 => ![2031583368676,116447778311,20105349941,429976695]
    | 9 => ![1842841570030,117539367751,24212539485,481349225]
    | 10 => ![2028971149360,116411194261,20079497277,430544534]
    | 12 => ![1706448001810,116768533652,24523533705,524320625]
    | 13 => ![2016829210360,116241546571,19959336334,433183324]
    | 15 => ![2331051484480,115435123306,18407529692,508735009]
    | 16 => ![3274269968980,137459158970,40665117934,273903814]
    | 17 => ![1948778664370,115291009126,19285882534,447973625]
    | 18 => ![1883953934958,115645729756,19881970972,468396425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131067850069,17052458034,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 102526396, 107033796, 147760845, 175818840],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 3854381, 3687069, 2608408, 2165671]⟩,
⟨67524,131067858953,17052458034,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 115173298, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107033796, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3404045, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 3869149, 3687069, 2610129, 2165671]⟩,
⟨67524,131067858953,17052458034,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 102177084, 107033796, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 3869149, 3687069, 2610129, 2165671]⟩,
⟨52162,115875631858,18225586680,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153472061, 153472061, 117872856, 74974837, 74974837, 74974837, 139308715, 74974837, 74974837, 74974837, 139308715, 70145170, 61916512, 108337210, 108337210, 149508516, 177085148],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2513295, 2513295, 3328457, 5341753, 5341753, 5341753, 2789697, 5341753, 5341753, 5341753, 2789697, 5724012, 6511096, 3641747, 3641747, 2579303, 2150376]⟩,
⟨53724,116446998308,20104323809,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166081065, 166081065, 127557091, 81134646, 81134646, 81134646, 149848420, 81134646, 81134646, 81134646, 149848420, 75908181, 66600940, 110347813, 110424700, 150073671, 176872358],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2303308, 2303308, 3057296, 4922722, 4922722, 4922722, 2573642, 4922722, 4922722, 4922722, 2573642, 5277187, 6042537, 3571835, 3569162, 2569891, 2152946]⟩,
⟨51492,117538587748,24211520501,0,0,0,0,[122399145, 122399145, 122399145, 122399145, 122399145, 122399145, 103791022, 103791022, 166732726, 166732726, 139369749, 94600841, 94600841, 94600841, 139369749, 94600841, 94600841, 94600841, 139369749, 88506922, 61943639, 108447664, 114988244, 149511789, 177087387],[3201720, 3201720, 3201720, 3201720, 3201720, 3201720, 3800919, 3800919, 2292455, 2292455, 2788357, 4190234, 4190234, 4190234, 2788357, 4190234, 4190234, 4190234, 2788357, 4498040, 6508311, 3637906, 3410480, 2579249, 2150349]⟩,
⟨54930,116410414258,20078473859,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165907557, 165907557, 127423830, 81049883, 81049883, 81049883, 149703387, 81049883, 81049883, 81049883, 149703387, 75828878, 66536480, 110321514, 110395975, 150065894, 177466470],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2306197, 2306197, 3061027, 4927763, 4927763, 4927763, 2576058, 4927763, 4927763, 4927763, 2576058, 5282673, 6048388, 3572750, 3570160, 2570021, 2145770]⟩,
⟨51440,116767753649,24522507373,0,0,0,0,[113340054, 113340054, 113340054, 113340054, 113340054, 113340054, 96218644, 96218644, 157673635, 157673635, 131797371, 89460892, 89460892, 89460892, 131797371, 89460892, 89460892, 89460892, 131797371, 89460892, 58578054, 107074527, 115333793, 149105747, 176809600],[3467790, 3467790, 3467790, 3467790, 3467790, 3467790, 4121041, 4121041, 2443323, 2443323, 2954653, 4449854, 4449854, 4449854, 2954653, 4449854, 4449854, 4449854, 2954653, 4449854, 6894022, 3685652, 3399551, 2586011, 2153704]⟩,
⟨59598,116240766568,19958274346,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165101107, 165101107, 126804443, 80655912, 80655912, 80655912, 149029285, 80655912, 80655912, 80655912, 149029285, 75460286, 66236872, 110199276, 110262463, 150029748, 177441741],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2319628, 2319628, 3078370, 4951196, 4951196, 4951196, 2587284, 4951196, 4951196, 4951196, 2587284, 5308171, 6075584, 3577000, 3574803, 2570623, 2146069]⟩,
⟨49350,115434343303,18406519668,0,0,0,0,[123540363, 123540363, 123540363, 123540363, 123540363, 123540363, 113626612, 113626612, 154686295, 154686295, 118805438, 75568021, 75568021, 75568021, 142273179, 75568021, 75568021, 75568021, 142273179, 70700142, 73990470, 108538233, 108538233, 150965184, 177323277],[3169765, 3169765, 3169765, 3169765, 3169765, 3169765, 3457826, 3457826, 2493074, 2493074, 3302344, 5300718, 5300718, 5300718, 2724594, 5300718, 5300718, 5300718, 2724594, 5679831, 5417893, 3634757, 3634757, 2555044, 2147500]⟩,
⟨29424,137458378967,40664193704,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 183261834, 202924353, 202924353, 170456466, 148543721, 148543721, 148543721, 170456466, 148543721, 148543721, 148543721, 202924353, 138974953, 97264871, 122858499, 133268887, 153773134, 175818840],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2075771, 1838276, 1838276, 2230441, 2595371, 2595371, 2595371, 2230441, 2595371, 2595371, 2595371, 1838276, 2797027, 4076812, 3188858, 2922338, 2508281, 2165671]⟩,
⟨50208,115290229123,19284865188,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 160581283, 160581283, 123333031, 78447867, 78447867, 78447867, 145251222, 78447867, 78447867, 78447867, 145251222, 73394477, 64557691, 109514181, 109514181, 149827162, 177303145],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3595317, 3595317, 2394900, 2394900, 3175571, 5101499, 5101499, 5101499, 2659194, 5101499, 5101499, 5101499, 2659194, 5465339, 6239932, 3600822, 3600822, 2573996, 2147743]⟩,
⟨47855,115644949753,19880963167,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 164581877, 164581877, 126405653, 80402256, 80402256, 80402256, 141652248, 80402256, 80402256, 80402256, 141652248, 75222969, 62958108, 108861561, 110176501, 149634180, 177171119],[3125261, 3125261, 3125261, 3125261, 3125261, 3125261, 3720459, 3720459, 2328275, 2328275, 3089536, 4966300, 4966300, 4966300, 2738231, 4966300, 4966300, 4966300, 2738231, 5324588, 6404157, 3623514, 3577792, 2577210, 2149338]⟩,
⟨47901,116341738646,18083785223,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 152520384, 152520384, 117141929, 74509920, 74509920, 74509920, 138250243, 74509920, 74509920, 74509920, 138250243, 69710201, 61446068, 108179654, 108179654, 147657552, 176964698],[3239221, 3239221, 3239221, 3239221, 3239221, 3239221, 3848246, 3848246, 2529144, 2529144, 3348923, 5376540, 5376540, 5376540, 2812942, 5376540, 5376540, 5376540, 2812942, 5760303, 6563354, 3647225, 3647225, 2610129, 2151831]⟩]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 111690480099903488 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 111690480099903488 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 111690480099903488 ≤ 113968932193613818 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![0,43923613352,2100368719,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,917347038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10688270181,0,266287775],
![0,0,0,0],
![214124667382,1451215173261,136918276471,1488023497],
![7910908257936,0,0,0],
![39395938108172,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479613805,421757557]
  | some i => match i.val with
    | 1 => ![448875103442,131246336825,17013325710,401977138]
    | 3 => ![414177942482,131246345707,17013325710,437366520]
    | 4 => ![414177942482,131246345707,17013325710,437366520]
    | 5 => ![1841742208670,116794181642,18226608390,543241853]
    | 7 => ![2031583378324,116447683673,20105350240,429976695]
    | 9 => ![1828321053360,118276574617,24424765625,494265474]
    | 10 => ![2028971149360,116411194261,20079497181,430544534]
    | 12 => ![1706045917540,117536328727,24668519935,541101474]
    | 13 => ![2016829210360,116241546571,19959336265,433183324]
    | 15 => ![2935173606780,116793922520,18226608510,543241853]
    | 16 => ![3893031642582,165593920107,49888870670,332336399]
    | 17 => ![2351189961972,115290780347,19285882427,447973092]
    | 18 => ![2435744637928,116364409008,20046367840,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556822,17012247291,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 94698049, 170456466, 145283841, 173368310],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 4185324, 2230441, 2658477, 2195270]⟩,
⟨67524,131245565704,17012247291,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4202968, 2195265, 2660746, 2195270]⟩,
⟨67524,131245565704,17012247291,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4202968, 2195265, 2660746, 2195270]⟩,
⟨52162,116793401639,18225586436,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 100608249, 174716837, 147031512, 174634618],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6038467, 6038467, 6038467, 3803500, 6038467, 6038467, 6038467, 3803500, 6466320, 7890358, 3935471, 2178982, 2620554, 2179975]⟩,
⟨53724,116446903670,20104324108,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 102519466, 176804328, 147596667, 175021260],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5512220, 5512220, 5512220, 3435465, 5512220, 5512220, 5512220, 3435465, 5905044, 7213807, 3854674, 2153768, 2611143, 2175305]⟩,
⟨51492,118275794614,24423746641,0,0,0,0,[121434697, 121434697, 121434697, 121434697, 121434697, 121434697, 102984852, 102984852, 123204248, 123204248, 102984852, 86967597, 86967597, 86967597, 102984852, 86967597, 86967597, 86967597, 102984852, 81365387, 51055811, 100473130, 181603678, 146991557, 174607284],[3228724, 3228724, 3228724, 3228724, 3228724, 3228724, 3835000, 3835000, 3179177, 3179177, 3835000, 4575791, 4575791, 4575791, 3835000, 4575791, 4575791, 4575791, 3835000, 4908998, 7942542, 3941183, 2095799, 2621220, 2180305]⟩,
⟨54930,116410414258,20078473763,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 102493166, 176775602, 147588890, 175015940],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5518968, 5518968, 5518968, 3440508, 5518968, 5518968, 5518968, 3440508, 5912242, 7222100, 3855786, 2154115, 2611272, 2175369]⟩,
⟨51440,117535548724,24667493603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 99242133, 181874516, 146627546, 174358251],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4535424, 4535424, 4535424, 4121985, 4535424, 4535424, 4535424, 4121985, 4864526, 8450562, 3993223, 2092527, 2628968, 2183313]⟩,
⟨59598,116240766568,19958274277,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 102370928, 146945235, 147552744, 174991211],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5550332, 5550332, 5550332, 3463948, 5550332, 5550332, 5550332, 3463948, 5945700, 7260646, 3860954, 2621991, 2611874, 2175668]⟩,
⟨49350,116793142517,18225598486,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 111616317, 170456466, 150286644, 174716402],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 2853080, 2853080, 3765501, 6038467, 6038467, 6038467, 3115593, 6038467, 6038467, 6038467, 3115593, 6466320, 5107025, 3527727, 2230441, 2566344, 2178987]⟩,
⟨29424,165593140104,49887946440,0,0,0,0,[250671240, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 250671240, 217614588, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 217614588, 159476139, 102003618, 121259507, 146945235, 153138176, 178812397],[1445062, 2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1445062, 1717296, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1717296, 2413305, 3876482, 3233630, 2621991, 2518856, 2129513]⟩,
⟨50208,115290000344,19284865081,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 105737090, 175893808, 148548132, 175672190],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2696954, 2696954, 3575643, 5726111, 5726111, 5726111, 2949901, 5726111, 5726111, 5726111, 2949901, 6133218, 6301513, 3732157, 2164766, 2595297, 2167443]⟩,
⟨47855,116363629005,20045360035,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 106588340, 176738792, 148799850, 175844399],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2593838, 2593838, 3439337, 5527615, 5527615, 5527615, 2846808, 5527615, 5527615, 5527615, 2846808, 5921467, 6093063, 3702558, 2154560, 2591105, 2165363]⟩,
⟨60285,116975288956,20478525420,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 102900199, 177220176, 147709251, 175098283],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2791722, 2791722, 3370557, 5414533, 5414533, 5414533, 3370557, 5414533, 5414533, 5414533, 3370557, 5800833, 7093748, 3838579, 2148745, 2609268, 2174375]⟩]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 111621562738572084 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 111621562738572084 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 111621562738572084 ≤ 114013252599168724 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14600743913,0,200503988],
![0,0,0,0],
![229049439096,69737742711,3418788404,9137936],
![0,0,0,0],
![0,0,0,0],
![0,0,0,983893098],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7179812768,0,238247019],
![0,0,0,0],
![78108537556,514986302020,70279042825,1559182864],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,908076899900,67488973902,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705115280,115303850773,19295050921,447771616]
  | some i => match i.val with
    | 1 => ![448875089306,131081418129,17050642858,401977565]
    | 3 => ![414177904920,131081427013,17050642858,437366520]
    | 4 => ![414177904920,131081427013,17050642858,437366520]
    | 5 => ![1841742208670,117577540274,18226608501,544125639]
    | 7 => ![2031583378324,116447683673,20105349900,429976695]
    | 9 => ![1879291272360,115688900568,23679814701,474742201]
    | 10 => ![2028971149360,116411194261,20079497262,430544534]
    | 12 => ![1706045917540,116785114318,24668519904,541101901]
    | 13 => ![2016829210360,116241546571,19959336269,433183324]
    | 15 => ![2454400422952,115290784015,19285882769,447973501]
    | 16 => ![3309338637070,141121535908,44485380569,332336399]
    | 17 => ![2085572237102,115290784015,19285882450,447973501]
    | 18 => ![2056934174468,116364409008,20046368001,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131080638126,17049564439,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 96323350, 100831526, 147760845, 175818840],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3947781, 3947781, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4116615, 3926032, 2608408, 2165671]⟩,
⟨67524,131080647010,17049564439,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 95974038, 100831526, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4131382, 3926032, 2610129, 2165671]⟩,
⟨67524,131080647010,17049564439,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 95974038, 100831526, 147657552, 175818840],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4131382, 3926032, 2610129, 2165671]⟩,
⟨52162,117576760271,18225586547,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111574116, 70968441, 70968441, 70968441, 116446479, 70968441, 70968441, 70968441, 116446479, 66396854, 53682636, 102138155, 102138155, 149508516, 177085148],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2789694, 2789694, 3529195, 5658472, 5658472, 5658472, 3368396, 5658472, 5658472, 5658472, 3368396, 6061062, 7544533, 3870794, 3870794, 2579303, 2150376]⟩,
⟨53724,116446903670,20104323768,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121258351, 77128249, 77128249, 77128249, 126986184, 77128249, 77128249, 77128249, 126986184, 72159865, 58367065, 104144767, 104225645, 150073671, 177471790],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2539179, 2539179, 3233662, 5192786, 5192786, 5192786, 3073281, 5192786, 5192786, 5192786, 3073281, 5563625, 6918461, 3787525, 3784712, 2569891, 2145706]⟩,
⟨51492,115688120565,23678795717,0,0,0,0,[124820081, 124820081, 124820081, 124820081, 124820081, 124820081, 105814651, 105814651, 141802799, 141802799, 118531142, 88847805, 88847805, 88847805, 118531142, 88847805, 88847805, 88847805, 118531142, 83124480, 54609176, 102611573, 108197273, 149620299, 177161623],[3133933, 3133933, 3133933, 3133933, 3133933, 3133933, 3729460, 3729460, 2734924, 2734924, 3310025, 4480822, 4480822, 4480822, 3310025, 4480822, 4480822, 4480822, 3310025, 4804371, 7412273, 3850781, 3646613, 2577441, 2149452]⟩,
⟨54930,116410414258,20078473844,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121125090, 77043486, 77043486, 77043486, 126841151, 77043486, 77043486, 77043486, 126841151, 72080562, 58302604, 104118468, 104196920, 150065894, 177466470],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2542068, 2542068, 3237394, 5198650, 5198650, 5198650, 3077342, 5198650, 5198650, 5198650, 3077342, 5569938, 6926754, 3788439, 3785711, 2570021, 2145770]⟩,
⟨51440,116784334315,24667493572,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86157319, 50334258, 100867434, 109295834, 149104550, 176808781],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2987624, 2987624, 3621732, 4462095, 4462095, 4462095, 3621732, 4462095, 4462095, 4462095, 3621732, 4623985, 8056237, 3924514, 3608414, 2586031, 2153714]⟩,
⟨59598,116240766568,19958274281,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120505703, 76649516, 76649516, 76649516, 126167050, 76649516, 76649516, 76649516, 126167050, 71711970, 58002996, 103996230, 104063408, 150029748, 177441741],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2555499, 2555499, 3254737, 5225903, 5225903, 5225903, 3096217, 5225903, 5225903, 5225903, 3096217, 5599281, 6965300, 3792690, 3790354, 2570623, 2146069]⟩,
⟨49350,115290004012,19284872745,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 140152176, 74441470, 74441470, 74441470, 140152176, 69646161, 68800294, 103315126, 103315126, 151332392, 178302440],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3352542, 3352542, 2531478, 2531478, 3351937, 5381989, 5381989, 5381989, 2771174, 5381989, 5381989, 5381989, 2771174, 5766116, 5842897, 3821038, 3821038, 2548929, 2135673]⟩,
⟨29424,141120755905,44484456339,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 185208804, 185208804, 202924353, 202924353, 197925295, 157062776, 157062776, 157062776, 170456466, 157062776, 157062776, 157062776, 197925295, 146945235, 89896336, 117008507, 131314568, 153877533, 180074143],[2230441, 1838276, 1838276, 1838276, 2230441, 2230441, 2052254, 2052254, 1838276, 1838276, 1898657, 2453496, 2453496, 2453496, 2230441, 2453496, 2453496, 2453496, 1898657, 2621991, 4427860, 3352659, 2965256, 2506542, 2114273]⟩,
⟨50208,115290004012,19284865104,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 129983567, 74441470, 74441470, 74441470, 129983567, 69646161, 59699268, 103315126, 103315126, 150234395, 177581747],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3352542, 3352542, 2531478, 2531478, 3351937, 5381989, 5381989, 5381989, 2994486, 5381989, 5381989, 5381989, 2994486, 5766116, 6764752, 3821038, 3821038, 2567214, 2144378]⟩,
⟨47855,116363629005,20045360196,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120954320, 76934865, 76934865, 76934865, 128393623, 76934865, 76934865, 76934865, 128393623, 71978938, 58992609, 104160110, 104160110, 150149140, 177523421],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3389938, 3389938, 2511138, 2511138, 3242175, 5206164, 5206164, 5206164, 3033873, 5206164, 5206164, 5206164, 3033873, 5578028, 6846226, 3786991, 3786991, 2568634, 2145082]⟩,
⟨54277,115303070770,19293994078,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117081552, 74471531, 74471531, 74471531, 122440422, 74471531, 74471531, 74471531, 122440422, 69674285, 56346676, 103320462, 103325313, 149829920, 177305032],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2632217, 2632217, 3350614, 5379596, 5379596, 5379596, 3200564, 5379596, 5379596, 5379596, 3200564, 5763563, 7178394, 3820812, 3820607, 2573950, 2147720]⟩]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 111694249906631233 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 111694249906631233 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 111694249906631233 ≤ 114018713235266119 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14600743913,0,200503988],
![0,0,0,0],
![0,43790222570,2063051660,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920317796],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10711206211,0,266731682],
![0,0,0,0],
![214124667382,1452060394028,136918276471,1484608832],
![7910908257936,0,0,0],
![39395938108172,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705101444,115303924513,19295051016,447771616]
  | some i => match i.val with
    | 1 => ![448875103442,131081418129,17050642769,401977138]
    | 3 => ![414177942482,131081427013,17050642769,437366520]
    | 4 => ![414177942482,131081427013,17050642769,437366520]
    | 5 => ![1841742208670,116817073294,18226608699,543658340]
    | 7 => ![2031583378324,116447683673,20105349873,429976695]
    | 9 => ![1825767600640,115981883858,24462082684,495243774]
    | 10 => ![2028971149360,116411194261,20079497318,430544534]
    | 12 => ![1706045917540,116785066957,24668519806,541101474]
    | 13 => ![2016829210360,116241546571,19959336399,433183324]
    | 15 => ![2486124335980,116817073294,18226608394,543658340]
    | 16 => ![3445951554520,146526466643,42755262278,332336399]
    | 17 => ![2047859199880,115290780347,19285882599,447973064]
    | 18 => ![2026113058300,116364837068,20046368199,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131080638126,17049564350,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 94698049, 173368745, 145283841, 173368310],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 4185324, 2195265, 2658477, 2195270]⟩,
⟨67524,131080647010,17049564350,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4202968, 2195265, 2660746, 2195270]⟩,
⟨67524,131080647010,17049564350,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 94348737, 173368745, 145180548, 173368310],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4202968, 2195265, 2660746, 2195270]⟩,
⟨52162,116816293291,18225586745,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66523419, 66523419, 66523419, 103729988, 66523419, 66523419, 66523419, 103729988, 62238165, 51386991, 100608249, 174675374, 147031512, 174634618],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6049573, 6049573, 6049573, 3803500, 6049573, 6049573, 6049573, 3803500, 6478072, 7890358, 3935471, 2179483, 2620554, 2179975]⟩,
⟨53724,116446903670,20104323741,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72683227, 72683227, 72683227, 114269693, 72683227, 72683227, 72683227, 114269693, 68001176, 56071420, 102519466, 176762864, 147596667, 175021260],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5521961, 5521961, 5521961, 3435465, 5521961, 5521961, 5521961, 3435465, 5915434, 7213807, 3854674, 2154269, 2611143, 2175305]⟩,
⟨51492,115981103855,24461063700,0,0,0,0,[121265112, 121265112, 121265112, 121265112, 121265112, 121265112, 102843098, 102843098, 123034663, 123034663, 102843098, 86967597, 86967597, 86967597, 102843098, 86967597, 86967597, 86967597, 102843098, 81365387, 50992808, 100447425, 181603678, 146983956, 174602083],[3233473, 3233473, 3233473, 3233473, 3233473, 3233473, 3840993, 3840993, 3183925, 3183925, 3840993, 4575791, 4575791, 4575791, 3840993, 4575791, 4575791, 4575791, 3840993, 4908998, 7952470, 3942270, 2095799, 2621346, 2180368]⟩,
⟨54930,116410414258,20078473900,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72598464, 72598464, 72598464, 114124660, 72598464, 72598464, 72598464, 114124660, 67921874, 56006959, 102493166, 170456466, 147588890, 175015940],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5528708, 5528708, 5528708, 3440508, 5528708, 5528708, 5528708, 3440508, 5922633, 7222100, 3855786, 2230441, 2611272, 2175369]⟩,
⟨51440,116784286954,24667493474,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87644440, 87644440, 87644440, 96196324, 87644440, 87644440, 87644440, 96196324, 81998630, 48038613, 99242133, 181833053, 146627546, 174358251],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4541604, 4541604, 4541604, 4121985, 4541604, 4541604, 4541604, 4121985, 4871334, 8450562, 3993223, 2093028, 2628968, 2183313]⟩,
⟨59598,116240766568,19958274411,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72204494, 72204494, 72204494, 113450558, 72204494, 72204494, 72204494, 113450558, 67553281, 55707351, 102370928, 176600627, 147552744, 174991211],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5560072, 5560072, 5560072, 3463948, 5560072, 5560072, 5560072, 3463948, 5956091, 7260646, 3860954, 2156228, 2611874, 2175668]⟩,
⟨49350,116816293291,18225598370,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136172112, 136172112, 104585782, 66523419, 66523419, 66523419, 125244702, 66523419, 66523419, 66523419, 125244702, 62238165, 67287453, 107095535, 170456466, 148949830, 174674938],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 2858580, 2858580, 3772190, 6049573, 6049573, 6049573, 3122043, 6049573, 6049573, 6049573, 3122043, 6478072, 5980221, 3684922, 2230441, 2588607, 2179488]⟩,
⟨29424,146525686640,42754338048,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 192793347, 192793347, 202924353, 230645176, 170456466, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 192793347, 137479435, 90971683, 116758548, 170456466, 151807224, 177901847],[1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1960644, 1960644, 1838276, 1609985, 2230441, 2621991, 2621991, 2621991, 2230441, 2621991, 2621991, 2621991, 1960644, 2829870, 4373544, 3359658, 2230441, 2541021, 2140512]⟩,
⟨50208,115290000344,19284865253,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110045958, 69996448, 69996448, 69996448, 115173298, 69996448, 69996448, 69996448, 115173298, 65487472, 56473032, 102683321, 175852345, 147645120, 175054408],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2823144, 2823144, 3582331, 5735851, 5735851, 5735851, 3404045, 5735851, 5735851, 5735851, 3404045, 6144474, 7162138, 3847747, 2165267, 2610336, 2174904]⟩,
⟨47855,116364057065,20045360394,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113965986, 113965986, 136341348, 136341348, 113965986, 72489843, 72489843, 72489843, 113965986, 72489843, 72489843, 72489843, 113965986, 67820250, 55936435, 102464393, 176697329, 147580382, 174459541],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3446025, 3446025, 2854863, 2854863, 3446025, 5537356, 5537356, 5537356, 3446025, 5537356, 5537356, 5537356, 3446025, 5931857, 7231173, 3857003, 2155060, 2611414, 2182090]⟩,
⟨54277,115303144510,19293994173,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70026509, 70026509, 70026509, 109723931, 70026509, 70026509, 70026509, 109723931, 65515597, 54051031, 101695160, 175862532, 147352916, 174854502],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2966313, 2966313, 3593528, 5733458, 5733458, 5733458, 3593528, 5733458, 5733458, 5733458, 3593528, 6141586, 7491946, 3889522, 2165144, 2615202, 2177319]⟩]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 109566564914067091 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 109566564914067091 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 109566564914067091 ≤ 111891028242701977 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42823648696,0,221389680],
![0,0,0,0],
![375312354744,63007218961,4490541552,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1012203362],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254628856],
![0,0,0,0],
![78108537556,516284314569,69306303117,1531746458],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907557592973,67624060652,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116685556,108285571893,31508234361,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,132115998545,16816542614,401976795]
    | 3 => ![414177904920,122026641317,19099516818,437366589]
    | 4 => ![414177904920,132115998545,16816542614,437366589]
    | 5 => ![1065610887334,96815612698,16816542614,568552074]
    | 7 => ![1158599395696,96822735319,16822394824,518971750]
    | 9 => ![1046187356944,94958487596,17789606606,578942592]
    | 10 => ![1158196341290,96815612698,16816542614,519175150]
    | 12 => ![1003426532794,95651552515,17355714579,604864212]
    | 13 => ![1179585761460,97199379795,21031832961,510932950]
    | 15 => ![3804210874107,96815612698,16816542660,519175150]
    | 16 => ![3245192231944,128646479855,47202845246,332336399]
    | 17 => ![2974431058204,96815612698,16816542660,519175150]
    | 18 => ![2711644325200,128646463826,44014829074,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464195,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 143000495, 143000495, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 65359085, 39196622, 96323350, 100681430, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2708622, 2708622, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6157655, 10401654, 4116615, 3932377, 2608408, 2165671]⟩,
⟨67524,122025861314,19098438399,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 103218068, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2691062, 2691062, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4131382, 3825141, 2610129, 2165671]⟩,
⟨67524,132115218542,16815464195,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143000495, 143000495, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 65359085, 38340451, 95974038, 100681430, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2708622, 2708622, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6157655, 10640934, 4131382, 3932377, 2610129, 2165671]⟩,
⟨52162,96814832695,16815520660,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 99750621, 100681430, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2708622, 2708622, 3844761, 5746776, 5746776, 5746776, 3844761, 5746776, 5746776, 5746776, 3844761, 6157655, 8531657, 3971727, 3932377, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368692,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 100686778, 100687932, 149051129, 175825342],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2707759, 2707759, 3656374, 5745248, 5745248, 5745248, 3656374, 5745248, 5745248, 5745248, 3656374, 6155812, 8129785, 3932151, 3932102, 2586920, 2165593]⟩,
⟨51492,94957707593,17788587622,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 99555074, 101762612, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2578927, 2578927, 3890349, 5492795, 5492795, 5492795, 3890349, 5492795, 5492795, 5492795, 3890349, 5884321, 8622440, 3979994, 3886670, 2592493, 2156921]⟩,
⟨54930,96814832695,16815519196,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 100681430, 100681430, 149049929, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2708622, 2708622, 3657152, 5746776, 5746776, 5746776, 3657152, 5746776, 5746776, 5746776, 3657152, 6157655, 8131507, 3932377, 3932377, 2586940, 2165671]⟩,
⟨51440,95650772512,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 99124583, 101280510, 148589181, 176417920],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2629154, 2629154, 3990710, 5606046, 5606046, 5606046, 3990710, 5606046, 5606046, 5606046, 3990710, 6005134, 8822299, 3998193, 3907051, 2594613, 2158435]⟩,
⟨59598,97198599792,21030770973,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 100898057, 105365086, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2220361, 2220361, 3615860, 4771339, 4771339, 4771339, 3615860, 4771339, 4771339, 4771339, 3615860, 5112459, 8044410, 3923219, 3745092, 2585880, 2153639]⟩,
⟨49350,96814832695,16815532636,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 115173298, 100681430, 100681430, 156927082, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2708622, 2708622, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 3404045, 3932377, 3932377, 2455756, 2165671]⟩,
⟨29424,128645699852,47201921016,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 169486441, 169486441, 169486441, 202924353, 169486441, 169486441, 169486441, 202924353, 158568602, 101379221, 121693450, 134443988, 155262890, 181021914],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2246596, 2246596, 2246596, 1838276, 2246596, 2246596, 2246596, 1838276, 2428419, 3902878, 3221479, 2896531, 2483471, 2102826]⟩,
⟨50208,96814832695,16815525314,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2708622, 2708622, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 4185324, 3932377, 3932377, 2496895, 2165671]⟩,
⟨47855,128645683823,44013821269,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 173302558, 173302558, 202924353, 202924353, 194139353, 159033928, 159033928, 159033928, 194139353, 159033928, 159033928, 159033928, 194139353, 148789412, 88213654, 116321983, 130901748, 153674525, 179935258],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2196064, 2196064, 1838276, 1838276, 1944386, 2420669, 2420669, 2420669, 1944386, 2420669, 2420669, 2420669, 1944386, 2591279, 4512853, 3371882, 2974322, 2509923, 2115951]⟩,
⟨75098,108284791890,31507072691,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 59799114, 104729034, 117005532, 150246441, 177589988],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1838276, 1838276, 2989553, 3699955, 3699955, 3699955, 2989553, 3699955, 3699955, 3699955, 2989553, 3699955, 6753240, 3767209, 3352742, 2567014, 2144278]⟩]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 116864143250649055 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 116864143250649055 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 116864143250649055 ≤ 119382060585173187 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,56385770442,0,1200990129],
![0,0,0,0],
![448322231568,58921464256,3441988705,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7591211049,0,254628857],
![0,0,0,0],
![78108537556,514956070854,67555145816,1605776480],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907369422293,69818400949,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692930162,93720831043,27949942468,452834240]
  | some i => match i.val with
    | 1 => ![448875089306,129440632097,17421912430,401976795]
    | 3 => ![414177904920,119550002179,19659919809,437366520]
    | 4 => ![414177904920,128263027110,17688375639,437366520]
    | 5 => ![762962006540,88652661151,17421912430,620578836]
    | 7 => ![854263604892,89186854909,17865095830,551778440]
    | 9 => ![749697947088,88652661151,17421912430,632440875]
    | 10 => ![822465020652,86861919641,18410586053,573821593]
    | 12 => ![725478090730,88652661151,17421912430,655180361]
    | 13 => ![850029486592,87200597195,23145100509,554514620]
    | 15 => ![2496787253322,87339206795,17865095830,551778440]
    | 16 => ![3122784090672,124517695930,48547255809,332336399]
    | 17 => ![2072164571352,87339206795,17865095830,551778440]
    | 18 => ![1701831507592,118863272990,33766744809,296814203]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129439852094,17420834011,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 140026127, 140026127, 83853751, 68406160, 68406160, 68406160, 83853751, 68406160, 68406160, 68406160, 83853751, 63999628, 39196622, 96323350, 98243274, 147760845, 175818840],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 2773942, 2773942, 4760996, 5878673, 5878673, 5878673, 4760996, 5878673, 5878673, 5878673, 4760996, 6297227, 10401654, 4116615, 4035450, 2608408, 2165671]⟩,
⟨67524,119549222176,19658841390,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 155046309, 155046309, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 100729949, 147657552, 175818840],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2487078, 2487078, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4131382, 3930326, 2610129, 2165671]⟩,
⟨67524,128262247107,17687297220,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 141814471, 141814471, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64817000, 38340451, 95974038, 98539344, 147657552, 175818840],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2734668, 2734668, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6213309, 10640934, 4131382, 4022934, 2610129, 2165671]⟩,
⟨52162,88651881148,17420890476,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 140026127, 140026127, 96800668, 68406160, 68406160, 68406160, 96800668, 68406160, 68406160, 68406160, 96800668, 63999628, 44950949, 98243274, 98243274, 148455078, 175818840],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 2773942, 2773942, 4096436, 5878673, 5878673, 5878673, 4096436, 5878673, 5878673, 5878673, 4096436, 6297227, 9047660, 4035450, 4035450, 2596847, 2165671]⟩,
⟨53724,89186074906,17864069698,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 76979401, 76979401, 143000510, 143000510, 101869598, 69859219, 69859219, 69859219, 101869598, 69859219, 69859219, 69859219, 101869598, 65359085, 47203862, 98735700, 98735700, 148726882, 176311266],[3703202, 3703202, 3703202, 3703202, 3703202, 3703202, 5203083, 5203083, 2708621, 2708621, 3882147, 5746776, 5746776, 5746776, 3882147, 5746776, 5746776, 5746776, 3882147, 6157655, 8606108, 4014633, 4014633, 2592320, 2159723]⟩,
⟨51492,88651881148,17420893446,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 140026127, 140026127, 96064267, 68406160, 68406160, 68406160, 96064267, 68406160, 68406160, 68406160, 96064267, 63999628, 44623651, 98243274, 98243274, 148415591, 175818840],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 2773942, 2773942, 4127567, 5878673, 5878673, 5878673, 4127567, 5878673, 5878673, 5878673, 4127567, 6297227, 9115225, 4035450, 4035450, 2597504, 2165671]⟩,
⟨54930,86861139638,18409562635,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 146661520, 146661520, 100104182, 71647713, 71647713, 71647713, 100104182, 71647713, 71647713, 71647713, 100104182, 67032369, 46419213, 99270121, 99341800, 148632218, 176485642],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2628222, 2628222, 3956780, 5604396, 5604396, 5604396, 3956780, 5604396, 5604396, 5604396, 3956780, 6003375, 8754731, 3992040, 3989010, 2593897, 2157617]⟩,
⟨51440,88651881148,17420886098,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 140026127, 140026127, 94719616, 68406160, 68406160, 68406160, 94719616, 68406160, 68406160, 68406160, 94719616, 63999628, 44026014, 98243274, 98243274, 148343489, 175818840],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 2773942, 2773942, 4184412, 5878673, 5878673, 5878673, 4184412, 5878673, 5878673, 5878673, 4184412, 6297227, 9238597, 4035450, 4035450, 2598705, 2165671]⟩,
⟨59598,87199817192,23144038521,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 178436785, 178436785, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 81555419, 47099379, 99547624, 104602372, 148714276, 176541782],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2134050, 2134050, 3892086, 4796527, 4796527, 4796527, 3892086, 4796527, 4796527, 4796527, 3892086, 4897695, 8625899, 3980309, 3771613, 2592530, 2156939]⟩,
⟨49350,87338426792,17864085806,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 110278255, 110278255, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 87733981, 98735700, 98735700, 153616655, 176311266],[3703202, 3703202, 3703202, 3703202, 3703202, 3703202, 3574254, 3574254, 2708621, 2708621, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 4537081, 4014633, 4014633, 2510887, 2159723]⟩,
⟨29424,124516915927,48546331579,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103180778, 122428473, 132826989, 155480240, 181170610],[1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3826717, 3200898, 2932042, 2479851, 2101030]⟩,
⟨50208,87338426792,17864078484,0,0,0,0,[106569805, 106569805, 106569805, 106569805, 106569805, 106569805, 110278255, 110278255, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 77256199, 98735700, 98735700, 152352558, 176311266],[3703202, 3703202, 3703202, 3703202, 3703202, 3703202, 3574254, 3574254, 2708621, 2708621, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 5183935, 4014633, 4014633, 2531939, 2159723]⟩,
⟨47855,118862492987,33765737004,0,0,0,0,[190194277, 190194277, 190194277, 190194277, 190194277, 190194277, 124035135, 124035135, 202924353, 202924353, 148925332, 121995774, 121995774, 121995774, 148925332, 121995774, 121995774, 121995774, 148925332, 114137150, 68118038, 108123102, 116404199, 151250081, 178276613],[1992037, 1992037, 1992037, 1992037, 1992037, 1992037, 3155912, 3155912, 1838276, 1838276, 2589015, 3213014, 3213014, 3213014, 2589015, 3213014, 3213014, 3213014, 2589015, 3440074, 5904827, 3649192, 3369580, 2550299, 2135985]⟩,
⟨66114,93720051040,27948827964,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 101336244, 109941085, 149243179, 176903622],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4597183, 4597183, 1838276, 1838276, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 7875180, 3904695, 3585978, 2583722, 2152569]⟩]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 108002684613304919 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 108002684613304919 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 108002684613304919 ≤ 110420075455960809 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42449792856,0,390160769],
![0,0,0,0],
![0,36373258786,3179332857,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962452979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![360387583030,1453832620205,136036095464,1623244194],
![7477488931992,0,0,0],
![39829357434116,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116712450,108285571893,31508234209,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,132115998545,16816542657,401976930]
    | 3 => ![414177904920,122026641317,19099516818,437366675]
    | 4 => ![414177904920,132115998545,16816542633,437366675]
    | 5 => ![1065610860640,96815686438,16816542657,566026211]
    | 7 => ![1158599423970,96822735319,16822395109,518971729]
    | 9 => ![1046187356944,95389571432,17789606667,577948744]
    | 10 => ![1158196342830,96815686438,16816542657,519175091]
    | 12 => ![1003426502020,96025402716,17355714579,604195839]
    | 13 => ![1179585767040,97199379795,21031832809,510932929]
    | 15 => ![3067464355894,96815686438,16816542657,519175091]
    | 16 => ![3441877175340,145130307036,48809906532,273903814]
    | 17 => ![3441877175340,96815686438,16816542657,519175091]
    | 18 => ![2752207782244,130993176294,43484379409,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464238,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 65560191, 65560191, 65560191, 63016956, 65560191, 65560191, 65560191, 63016956, 53236692, 36900977, 90334620, 173368745, 145283841, 173368310],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 3562781, 3562781, 6398116, 6137008, 6137008, 6137008, 6398116, 6137008, 6137008, 6137008, 6398116, 7608190, 11063389, 4405722, 2195265, 2658477, 2195270]⟩,
⟨67524,122025861314,19098438399,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 89985308, 175905383, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6495411, 11330475, 4423366, 2164626, 2660746, 2195270]⟩,
⟨67524,132115218542,16815464214,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 61336986, 36044806, 89985308, 173368745, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6575931, 11330475, 4423366, 2195265, 2660746, 2195270]⟩,
⟨52162,96814906435,16815520703,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93761891, 173368745, 146297299, 173368310],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2901880, 2901880, 4876179, 6137008, 6137008, 6137008, 4876179, 6137008, 6137008, 6137008, 4876179, 6575931, 8975339, 4232610, 2195265, 2636221, 2195270]⟩,
⟨53724,96821955316,16821368977,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239712, 134239712, 87079766, 65579378, 65579378, 65579378, 87079766, 65579378, 65579378, 65579378, 87079766, 61354937, 47595822, 94698049, 173375248, 146574125, 173374812],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2901017, 2901017, 4570126, 6135266, 6135266, 6135266, 4570126, 6135266, 6135266, 6135266, 4570126, 6573861, 8531866, 4185324, 2195186, 2630141, 2195192]⟩,
⟨51492,95388791429,17788587683,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140731067, 140731067, 80838806, 68750564, 68750564, 68750564, 80838806, 68750564, 68750564, 68750564, 80838806, 64321845, 44821994, 93566345, 174449927, 146239475, 174092759],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2758461, 2758461, 4940318, 5847411, 5847411, 5847411, 4940318, 5847411, 5847411, 5847411, 4940318, 6264146, 9074280, 4242487, 2182206, 2637490, 2186520]⟩,
⟨54930,96814906435,16815519239,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134200436, 134200436, 87057389, 65560191, 65560191, 65560191, 87057389, 65560191, 65560191, 65560191, 87057389, 61336986, 47585877, 94693991, 173368745, 146572925, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2901880, 2901880, 4571256, 6137008, 6137008, 6137008, 4571256, 6137008, 6137008, 6137008, 4571256, 6575931, 8533750, 4185529, 2195265, 2630168, 2195270]⟩,
⟨51440,96024622713,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327967, 67327967, 67327967, 78464793, 67327967, 67327967, 67327967, 78464793, 62990887, 43766851, 93135853, 173967825, 146112177, 173967390],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2824533, 2824533, 5100328, 5976543, 5976543, 5976543, 5100328, 5976543, 5976543, 5976543, 5100328, 6400792, 9295030, 4264231, 2188029, 2640286, 2188034]⟩,
⟨59598,97198599792,21030770821,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380814, 79380814, 79380814, 88244898, 79380814, 79380814, 79380814, 88244898, 74267323, 48113672, 94909328, 178052401, 146636601, 174364446],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2489704, 2489704, 4511275, 5036960, 5036960, 5036960, 4511275, 5036960, 5036960, 5036960, 4511275, 5395853, 8437567, 4176392, 2138693, 2628769, 2183238]⟩,
⟨49350,96814906435,16815532633,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 113915453, 173368745, 152256793, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4185324, 3447783, 2195265, 2533534, 2195270]⟩,
⟨29424,145129527033,48808982302,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 117684838, 202924353, 153371415, 178971964],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3333722, 1838276, 2514971, 2127586]⟩,
⟨50208,96814906435,16815525311,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 103936881, 117684838, 173368745, 153371415, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 3794753, 3333722, 2195265, 2514971, 2195270]⟩,
⟨47855,130992396291,43483371604,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175554574, 175554574, 202924353, 202924353, 175554574, 152995721, 152995721, 152995721, 170456466, 152995721, 152995721, 152995721, 175554574, 143140166, 86918930, 110741623, 202999675, 151318278, 177567342],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2168863, 2168863, 1838276, 1838276, 2168863, 2521228, 2521228, 2521228, 2230441, 2521228, 2521228, 2521228, 2168863, 2705554, 4578686, 3558142, 1837656, 2549164, 2144552]⟩,
⟨75098,108284791890,31507072539,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113729671, 113729671, 113729671, 109371421, 113729671, 113729671, 113729671, 109371421, 106403524, 57503469, 98740305, 189692847, 147769437, 175139458],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1970586, 1970586, 3605786, 3454243, 3454243, 3454243, 3605786, 3454243, 3454243, 3454243, 3605786, 3708984, 7029567, 4014438, 1998093, 2608265, 2173877]⟩]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 114650560089382541 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 114650560089382541 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 114650560089382541 ≤ 117168477423906673 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42974352373,0,221389680],
![0,0,0,0],
![787106944284,83989980890,5985778322,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893170026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913169,0,237471635],
![0,0,0,0],
![0,489944172909,72978415916,1466276059],
![8261778643314,0,0,0],
![39450398775180,0,0,0],
![0,911740568006,62456711083,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116687644,108285571893,31508234001,378063906]
  | some i => match i.val with
    | 1 => ![448875076696,132115998545,16816542992,401976795]
    | 3 => ![414177910152,122026641315,19099517192,437366589]
    | 4 => ![414177910152,132115998545,16816542992,437366589]
    | 5 => ![1065610887334,96815612698,16816542992,568552074]
    | 7 => ![1158599397784,96822735319,16822394854,518971506]
    | 9 => ![1046187356944,94958473265,17789606792,578942592]
    | 10 => ![1158196348082,96815612698,16816542992,519175106]
    | 12 => ![1003426532794,95500844429,17355714579,604864212]
    | 13 => ![1179585768252,97199379795,21031832690,509437626]
    | 15 => ![2640744862508,96815612698,16816542992,519175106]
    | 16 => ![3326244547944,128646463826,46003470992,332336399]
    | 17 => ![2640744862508,96815612698,16816542992,519175106]
    | 18 => ![2861967046564,128646463826,40667148692,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464573,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 153035641, 153035641, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 106422930, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2520563, 2520563, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5739892, 8563181, 3854381, 3708309, 2608408, 2165671]⟩,
⟨67524,122025861312,19098438773,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 168357616, 168357616, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 108959568, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2265395, 2265395, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 3869149, 3620107, 2610129, 2165671]⟩,
⟨67524,132115218542,16815464573,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 153035641, 153035641, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 106422930, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2520563, 2520563, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5739892, 8725351, 3869149, 3708309, 2610129, 2165671]⟩,
⟨52162,96814832695,16815521038,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 105953667, 106422930, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3111641, 5356503, 5356503, 5356503, 3111641, 5739892, 7244764, 3724626, 3708309, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368722,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153074917, 153074917, 117567808, 74780807, 74780807, 74780807, 130778797, 74780807, 74780807, 74780807, 130778797, 69963639, 58125343, 106429432, 106429432, 149051129, 175825342],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2519909, 2519909, 3336998, 5355175, 5355175, 5355175, 2977022, 5355175, 5355175, 5355175, 2977022, 5738463, 6949560, 3708083, 3708083, 2586920, 2165593]⟩,
⟨51492,94957693262,17788587808,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159566272, 159566272, 122553436, 77951994, 77951994, 77951994, 124537837, 77951994, 77951994, 77951994, 124537837, 72930546, 55351515, 105758120, 107504112, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2411804, 2411804, 3197399, 5135802, 5135802, 5135802, 3141836, 5135802, 5135802, 5135802, 3141836, 5502272, 7306426, 3731426, 3670715, 2592493, 2156921]⟩,
⟨54930,96814832695,16815519574,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 130756420, 74761620, 74761620, 74761620, 130756420, 69945687, 58115398, 106422930, 106422930, 149049929, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2977514, 5356503, 5356503, 5356503, 2977514, 5739892, 6950839, 3708309, 3708309, 2586940, 2165671]⟩,
⟨51440,95500064426,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156654244, 156654244, 120316879, 76529396, 76529396, 76529396, 122163824, 76529396, 76529396, 76529396, 122163824, 71599589, 54296372, 105327629, 107022009, 148589181, 176417920],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2460300, 2460300, 3260024, 5234213, 5234213, 5234213, 3208309, 5234213, 5234213, 5234213, 3208309, 5608227, 7456924, 3746395, 3687479, 2594613, 2158435]⟩,
⟨59598,97198599792,21030770702,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181326178, 170456466, 131943929, 88582243, 88582243, 88582243, 131943929, 88582243, 88582243, 88582243, 131943929, 82876025, 58643193, 107101103, 111106585, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2099151, 2230441, 2951435, 4494235, 4494235, 4494235, 2951435, 4494235, 4494235, 4494235, 2951435, 4819149, 6886512, 3684728, 3545451, 2585880, 2153639]⟩,
⟨49350,96814832695,16815532968,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 106422930, 106422930, 153463458, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 3708309, 3708309, 2513438, 2165671]⟩,
⟨29424,128645683823,46002546762,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 128712487, 138852850, 155504182, 181186990],[1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3527839, 3024944, 2799708, 2479453, 2100832]⟩,
⟨50208,96814832695,16815525646,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 106422930, 106422930, 153463458, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 3708309, 3708309, 2513438, 2165671]⟩,
⟨47855,128645683823,40666140887,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 181648252, 202924353, 202924353, 202924353, 152960327, 152960327, 152960327, 202924353, 152960327, 152960327, 152960327, 202924353, 143107055, 100156819, 124038395, 132923603, 154122034, 180241414],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2095260, 1838276, 1838276, 1838276, 2521817, 2521817, 2521817, 1838276, 2521817, 2521817, 2521817, 1838276, 2706282, 3954555, 3155820, 2929920, 2502471, 2112253]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 110932080, 122747031, 150246441, 177589988],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1838276, 1838276, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 5912547, 3551519, 3191979, 2567014, 2144278]⟩]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 118140391135562954 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 118140391135562954 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 118140391135562954 ≤ 120658308470087086 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![546893098834,80750738699,4490541552,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,939830642],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254628856],
![0,0,0,0],
![204728986164,516284314569,69306303117,1531746458],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907557592973,67624060652,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116684722,108285571893,31508234361,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,132115998546,16816542579,401976795]
    | 3 => ![414177904920,122026641317,19099516818,437366651]
    | 4 => ![414177904920,132115998546,16816542579,437366651]
    | 5 => ![1065610887334,96815612698,16816542618,566026211]
    | 7 => ![1158599395358,96822735319,16822394824,518971750]
    | 9 => ![1046187356944,94958487596,17789606606,577948744]
    | 10 => ![1158196346148,96815612698,16816542618,519175150]
    | 12 => ![1003426532794,96165497884,17355714579,604195839]
    | 13 => ![1179585761624,97199379795,21031832961,510932950]
    | 15 => ![2974431058204,96815612698,16816542618,519175150]
    | 16 => ![3089423522752,129350531015,47498702871,332336399]
    | 17 => ![2974431058204,96815612698,16816542618,519175150]
    | 18 => ![2768982825136,128646463826,43053805161,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218543,16815464160,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 96323350, 100681430, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2887780, 2887780, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4116615, 3932377, 2608408, 2165671]⟩,
⟨67524,122025861314,19098438399,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 103218068, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4131382, 3825141, 2610129, 2165671]⟩,
⟨67524,132115218543,16815464160,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 100681430, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4131382, 3932377, 2610129, 2165671]⟩,
⟨52162,96814832695,16815520664,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 99750621, 100681430, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3300815, 5746776, 5746776, 5746776, 3300815, 6157655, 8531657, 3971727, 3932377, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368692,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 100686778, 100687932, 149051129, 175825342],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2707759, 2707759, 3588782, 5745248, 5745248, 5745248, 3121323, 5745248, 5745248, 5745248, 3121323, 6155812, 8129785, 3932151, 3932102, 2586920, 2165593]⟩,
⟨51492,94957707593,17788587622,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 99555074, 101762612, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2578927, 2578927, 3415424, 5492795, 5492795, 5492795, 3338307, 5492795, 5492795, 5492795, 3338307, 5884321, 8622440, 3979994, 3886670, 2592493, 2156921]⟩,
⟨54930,96814832695,16815519200,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 100681430, 100681430, 149049929, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3122101, 5746776, 5746776, 5746776, 3122101, 6157655, 8131507, 3932377, 3932377, 2586940, 2165671]⟩,
⟨51440,96164717881,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 99124583, 101280510, 148589181, 176417920],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2629154, 2629154, 3493193, 5606046, 5606046, 5606046, 3424910, 5606046, 5606046, 5606046, 3424910, 6005134, 8822299, 3998193, 3907051, 2594613, 2158435]⟩,
⟨59598,97198599792,21030770973,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 100898057, 105365086, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2220361, 2220361, 3080814, 4776191, 4776191, 4776191, 3080814, 4776191, 4776191, 4776191, 3080814, 5112459, 8044410, 3923219, 3745092, 2585880, 2153639]⟩,
⟨49350,96814832695,16815532594,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4185324, 3932377, 3932377, 2496895, 2165671]⟩,
⟨29424,129349751012,47497778641,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 97535551, 120125257, 134772719, 154799169, 180704666],[1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 4065369, 3265389, 2889312, 2491194, 2106658]⟩,
⟨50208,96814832695,16815525272,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 100681430, 100681430, 154456838, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4185324, 3932377, 3932377, 2496895, 2165671]⟩,
⟨47855,128645683823,43052797356,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 170456466, 202924353, 202924353, 170456466, 155883030, 155883030, 155883030, 202924353, 155883030, 155883030, 155883030, 202924353, 145841485, 89628511, 116899236, 129833944, 153845221, 180052037],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1890698, 2230441, 1838276, 1838276, 2230441, 2473143, 2473143, 2473143, 1838276, 2473143, 2473143, 2473143, 1838276, 2646231, 4441388, 3355719, 2997772, 2507081, 2114540]⟩,
⟨75098,108284791890,31507072691,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 170456466, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 104729034, 117005532, 150246441, 177589988],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1838276, 2230441, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 6753240, 3767209, 3352742, 2567014, 2144278]⟩]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 116187655265622664 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 116187655265622664 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 116187655265622664 ≤ 118705572600146796 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255621845262,32250817750,0,299627267],
![0,0,0,0],
![221473797424,53210976948,2561485937,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1072617712],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11554352123,0,280068436],
![0,0,0,0],
![495913627716,1450431640480,137210474000,1661648263],
![7405655127102,0,0,0],
![39901191239006,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692908996,93720831043,27949942493,452834128]
  | some i => match i.val with
    | 1 => ![448875089306,134575529709,16260010963,401976795]
    | 3 => ![414177909986,124303477499,18584324693,437366538]
    | 4 => ![414177909986,133581587925,16484915626,437366538]
    | 5 => ![762962038830,93009951894,16260011065,629632959]
    | 7 => ![833158159260,94099618845,16792754093,565419109]
    | 9 => ![749697960660,93009951894,16260011065,639519889]
    | 10 => ![822464911406,91179223069,17436353093,573821599]
    | 12 => ![725478177840,94216493624,16260011065,664072123]
    | 13 => ![850029383080,91028499369,22336125094,554514620]
    | 15 => ![2471991584700,90176768598,17434389577,499543858]
    | 16 => ![3061499442210,124517704598,44163729839,273903814]
    | 17 => ![2042741212496,90176768598,17434389577,499543858]
    | 18 => ![1636083596516,124517695930,35454318893,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134574749706,16258932544,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89611437, 173368745, 145283841, 173368310],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7551015, 7551015, 3137504, 3137504, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4442250, 2195265, 2658477, 2195270]⟩,
⟨67524,124302697496,18583246274,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89262125, 175951316, 145180548, 173368310],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4459894, 2164071, 2660746, 2195270]⟩,
⟨67524,133580807922,16483837207,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89262125, 173618639, 145180548, 173368310],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4459894, 2192247, 2660746, 2195270]⟩,
⟨52162,93009171891,16258989111,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126318716, 126318716, 85485842, 61709769, 61709769, 61709769, 85485842, 61709769, 61709769, 61709769, 85485842, 57734598, 42835987, 92032883, 173368745, 145999873, 173368310],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718206, 5718206, 3091971, 3091971, 4663923, 6532951, 6532951, 6532951, 4663923, 6532951, 6532951, 6532951, 4663923, 6999831, 9503716, 4319942, 2195265, 2642752, 2195270]⟩,
⟨53724,94098838842,16791727961,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 75057209, 75057209, 129894171, 129894171, 90324947, 63456467, 63456467, 63456467, 90324947, 63456467, 63456467, 63456467, 90324947, 59368778, 44568111, 92739579, 173960682, 146208846, 173960246],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 5336055, 5336055, 2996450, 2996450, 4406211, 6352992, 6352992, 6352992, 4406211, 6352992, 6352992, 6352992, 4406211, 6802856, 9126690, 4284247, 2188115, 2638163, 2188120]⟩,
⟨51492,93009171891,16258992081,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126318716, 126318716, 84571458, 61709769, 61709769, 61709769, 84571458, 61709769, 61709769, 61709769, 84571458, 57734598, 42508690, 91899348, 173368745, 145960386, 173368310],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5797200, 5797200, 3091971, 3091971, 4718308, 6532951, 6532951, 6532951, 4718308, 6532951, 6532951, 6532951, 4718308, 6999831, 9577091, 4326687, 2195265, 2643620, 2195270]⟩,
⟨54930,91178443066,17435329675,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 134213629, 134213629, 89587792, 65566628, 65566628, 65566628, 89587792, 65566628, 65566628, 65566628, 89587792, 61343009, 44304252, 92631926, 174675792, 146177012, 174050025],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5391655, 5391655, 2901590, 2901590, 4443445, 6136423, 6136423, 6136423, 4443445, 6136423, 6136423, 6136423, 4443445, 6575236, 9181159, 4289685, 2179478, 2638862, 2187036]⟩,
⟨51440,94215713621,16258984733,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126318716, 126318716, 82901814, 61709769, 61709769, 61709769, 82901814, 61709769, 61709769, 61709769, 82901814, 57734598, 41911053, 91655516, 173368745, 145888284, 173368310],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5948757, 5948757, 3091971, 3091971, 4817615, 6532951, 6532951, 6532951, 4817615, 6532951, 6532951, 6532951, 4817615, 6999831, 9716269, 4339003, 2195265, 2645203, 2195270]⟩,
⟨59598,91027719366,22335063106,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 92909429, 180119983, 146259071, 174106165],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5255598, 5255598, 2311994, 2311994, 4347465, 5113251, 5113251, 5113251, 4347465, 5113251, 5113251, 5113251, 4347465, 5349670, 9040751, 4275668, 2113720, 2637060, 2186358]⟩,
⟨49350,90175988595,17433379553,0,0,0,0,[117009271, 117009271, 117009271, 117009271, 117009271, 117009271, 107619598, 107619598, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85007176, 109238456, 174673610, 151087633, 174673175],[3352638, 3352638, 3352638, 3352638, 3352638, 3352638, 3666699, 3666699, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4692393, 3610409, 2179504, 2553005, 2179509]⟩,
⟨29424,124516924595,44162805609,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 153197372, 153197372, 153197372, 202924353, 153197372, 153197372, 153197372, 202924353, 143328827, 99553587, 115173298, 202924353, 152842591, 178610177],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2517870, 2517870, 2517870, 1838276, 2517870, 2517870, 2517870, 1838276, 2701411, 3980057, 3404045, 1838276, 2523778, 2131956]⟩,
⟨50208,90175988595,17433372231,0,0,0,0,[117009271, 117009271, 117009271, 117009271, 117009271, 117009271, 107619598, 107619598, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 74415201, 104916999, 174673610, 149809760, 174673175],[3352638, 3352638, 3352638, 3352638, 3352638, 3352638, 3666699, 3666699, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5384081, 3760673, 2179504, 2574286, 2179509]⟩,
⟨47855,124516915927,35453311088,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 130408479, 130408479, 202924353, 202924353, 145676217, 124641925, 124641925, 124641925, 145676217, 124641925, 124641925, 124641925, 145676217, 116612842, 64380714, 100822993, 194695754, 148599145, 175707090],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2985155, 2985155, 1838276, 1838276, 2649860, 3138921, 3138921, 3138921, 2649860, 3138921, 3138921, 3138921, 2649860, 3363738, 6258102, 3926393, 1937666, 2594447, 2167021]⟩,
⟨66114,93720051040,27948827989,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 170456466, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 94698049, 186357558, 146787973, 174468005],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4500013, 4500013, 2230441, 2021885, 3803263, 4485401, 4485401, 4485401, 3803263, 4485401, 4485401, 4485401, 3803263, 4699837, 8220348, 4185324, 2038379, 2625445, 2181987]⟩]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 105308612393452217 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 105308612393452217 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 105308612393452217 ≤ 107726003236108107 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12141991877,0,257050828],
![0,0,0,0],
![571796004532,97166454814,3317109456,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083057106],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7925699883,0,268587460],
![0,0,0,0],
![291506255276,512269247800,70479735213,1411272962],
![7979316136118,0,0,0],
![40066547334360,0,0,0],
![0,907557592973,67624060652,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116683410,108285571893,31508234361,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,132115998546,16816542579,401976795]
    | 3 => ![414177907160,122026641317,19099516818,437366593]
    | 4 => ![414177907160,132115998546,16816542579,437366593]
    | 5 => ![1065610887334,96815612698,16816542643,566026211]
    | 7 => ![1158599395584,96822735319,16822394810,518971750]
    | 9 => ![1046187356944,94958487596,17789606598,577948744]
    | 10 => ![1158196341290,96815612698,16816542643,519175150]
    | 12 => ![1003426532794,95402916661,17355714579,604195839]
    | 13 => ![1179585761460,97199379795,21031832961,510932950]
    | 15 => ![2974431058204,96815612698,16816542643,519175150]
    | 16 => ![3348843840874,128646467863,48672135261,332336399]
    | 17 => ![2661146616740,96815612698,16816542643,519175150]
    | 18 => ![2769748584944,130641890551,43034152761,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218543,16815464160,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 103781648, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 100681430, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 3090079, 3090079, 3801316, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4116615, 3932377, 2608408, 2165671]⟩,
⟨67524,122025861314,19098438399,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 103218068, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4131382, 3825141, 2610129, 2165671]⟩,
⟨67524,132115218543,16815464160,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 103781648, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 100681430, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3801316, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4131382, 3932377, 2610129, 2165671]⟩,
⟨52162,96814832695,16815520689,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 99750621, 100681430, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8531657, 3971727, 3932377, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368678,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 100686778, 100687932, 149051129, 175825342],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 2880710, 2880710, 3800040, 6094263, 6094263, 6094263, 3147995, 6094263, 6094263, 6094263, 3147995, 6525362, 8129785, 3932151, 3932102, 2586920, 2165593]⟩,
⟨51492,94957707593,17788587614,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 99555074, 101762612, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 2738154, 2738154, 3625744, 5806408, 5806408, 5806408, 2987794, 5806408, 5806408, 5806408, 2987794, 6220757, 8622440, 3979994, 3886670, 2592493, 2156921]⟩,
⟨54930,96814832695,16815519225,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 100681430, 100681430, 149049929, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8131507, 3932377, 3932377, 2586940, 2165671]⟩,
⟨51440,95402136658,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 99124583, 101280510, 148589181, 176417920],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 2802105, 2802105, 3703513, 5935540, 5935540, 5935540, 3055816, 5935540, 5935540, 5935540, 3055816, 6357403, 8822299, 3998193, 3907051, 2594613, 2158435]⟩,
⟨59598,97198599792,21030770973,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 100898057, 105365086, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2347697, 2347697, 3114616, 5018220, 5018220, 5018220, 2670895, 5018220, 5018220, 5018220, 2670895, 5362209, 8044410, 3923219, 3745092, 2585880, 2153639]⟩,
⟨49350,96814832695,16815532619,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 100681430, 100681430, 154456838, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 4185324, 3932377, 3932377, 2496895, 2165671]⟩,
⟨29424,128645687860,48671211031,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 198468541, 198468541, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 122736959, 136076533, 155571460, 181233017],[2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1892096, 1892096, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3192261, 2860679, 2478332, 2100276]⟩,
⟨50208,96814832695,16815525297,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 86967597, 100681430, 100681430, 153524194, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 4575791, 3932377, 3932377, 2512427, 2165671]⟩,
⟨47855,130641110548,43033144956,0,0,0,0,[207295603, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 202924353, 142181717, 89647404, 116906944, 129812108, 153847500, 180053597],[1802277, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2538289, 2538289, 2538289, 1838276, 2538289, 2538289, 2538289, 1838276, 2726603, 4440434, 3355503, 2998252, 2507043, 2114522]⟩,
⟨75098,108284791890,31507072691,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 170456466, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 104729034, 117005532, 150246441, 177589988],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 1838276, 1838276, 2161526, 4089785, 4089785, 4089785, 2230441, 4089785, 4089785, 4089785, 2161526, 4089785, 6753240, 3767209, 3352742, 2567014, 2144278]⟩]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 115723623557478997 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 115723623557478997 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 115723623557478997 ≤ 118241540892003129 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84366147618,14368018951,0,403794452],
![0,0,0,0],
![325819279472,69236660741,2605270352,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047484188],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12273892765,0,293183877],
![0,0,0,0],
![562823843312,1447708129123,137990128616,1569499161],
![7405655127102,0,0,0],
![39901191239006,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692908996,93917594890,27911060910,452834128]
  | some i => match i.val with
    | 1 => ![448875089306,138214629264,15436571932,401976795]
    | 3 => ![414177905662,127672263253,17822050955,437366729]
    | 4 => ![414177905662,138214629264,15436571932,437366642]
    | 5 => ![762962038830,96871037615,15436572032,637790145]
    | 7 => ![822275682990,98040154755,15932626777,573970429]
    | 9 => ![749697960660,97149938447,15436572032,637790145]
    | 10 => ![822464911406,95040308790,16565041434,573821593]
    | 12 => ![725478177840,98159645339,15436572032,655180615]
    | 13 => ![850029383080,94889585090,21520075294,554514620]
    | 15 => ![2438155286130,94499427265,16231425114,539520303]
    | 16 => ![3239136812006,140348678986,49383969037,273903814]
    | 17 => ![2001515402882,94499427265,16231425114,539520303]
    | 18 => ![1626641738070,124517695930,34036969862,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138213849261,15435493513,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 89611437, 173368745, 145283841, 173368310],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 8086696, 8086696, 3371225, 3371225, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 4442250, 2195265, 2658477, 2195270]⟩,
⟨67524,127671483250,17820972536,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 50701064, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89262125, 176019277, 145180548, 173368310],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7998440, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4459894, 2163250, 2660746, 2195270]⟩,
⟨67524,138213849261,15435493513,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89262125, 173368745, 145180548, 173368310],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4459894, 2195265, 2660746, 2195270]⟩,
⟨52162,96870257612,15435550078,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 96938308, 59153525, 59153525, 59153525, 96938308, 55343019, 42835987, 92032883, 173368745, 145999873, 173368310],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5734331, 5734331, 3238484, 3238484, 4271137, 6827673, 6827673, 6827673, 4090617, 6827673, 6827673, 6827673, 4090617, 7307519, 9503716, 4319942, 2195265, 2642752, 2195270]⟩,
⟨53724,98039374752,15931600645,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124415361, 124415361, 95556107, 60779934, 60779934, 60779934, 101839450, 60779934, 60779934, 60779934, 101839450, 56864659, 44299582, 92630020, 173919917, 146176449, 173919482],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5345776, 5345776, 3145265, 3145265, 4149050, 6640156, 6640156, 6640156, 3883422, 6640156, 6640156, 6640156, 3883422, 7111753, 9182123, 4289781, 2188608, 2638875, 2188613]⟩,
⟨51492,97149158444,15435553048,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 95842287, 59153525, 59153525, 59153525, 95842287, 55343019, 42508690, 91899348, 173368745, 145960386, 173368310],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5832074, 5832074, 3238484, 3238484, 4271137, 6827673, 6827673, 6827673, 4136952, 6827673, 6827673, 6827673, 4136952, 7307519, 9577091, 4326687, 2195265, 2643620, 2195270]⟩,
⟨54930,95039528787,16564018016,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 128659755, 128659755, 98815976, 62853424, 62853424, 62853424, 101855090, 62853424, 62853424, 62853424, 101855090, 58804582, 44304252, 92631926, 174622600, 146177012, 174050025],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5344694, 5344694, 3026421, 3026421, 4011239, 6414905, 6414905, 6414905, 3882761, 6414905, 6414905, 6414905, 3882761, 6867905, 9181159, 4289685, 2180120, 2638862, 2187036]⟩,
⟨51440,98158865336,15435545700,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 121086135, 121086135, 92999124, 59153525, 59153525, 59153525, 93840977, 59153525, 59153525, 59153525, 93840977, 54969319, 41911053, 91655516, 173368745, 145888284, 173368310],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6013737, 6013737, 3238484, 3238484, 4271137, 6827673, 6827673, 6827673, 4228615, 6827673, 6827673, 6827673, 4228615, 7360864, 9716269, 4339003, 2195265, 2645203, 2195270]⟩,
⟨59598,94888805087,21519013306,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 92909429, 180128193, 146259071, 174106165],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5187131, 5187131, 2451004, 2451004, 3787942, 5390751, 5390751, 5390751, 3787942, 5390751, 5390751, 5390751, 3787942, 5649104, 9040751, 4275668, 2113621, 2637060, 2186358]⟩,
⟨49350,94498647262,16230415090,0,0,0,0,[108935684, 108935684, 108935684, 108935684, 108935684, 108935684, 100193906, 100193906, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84172247, 108897811, 174251915, 150986903, 174251480],[3620937, 3620937, 3620937, 3620937, 3620937, 3620937, 3952987, 3952987, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 4742052, 3622254, 2184597, 2554682, 2184603]⟩,
⟨29424,140347898983,49383044807,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 116961654, 202924353, 153371415, 178971964],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1445062, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3794753, 3353971, 1838276, 2514971, 2127586]⟩,
⟨50208,94498647262,16230407768,0,0,0,0,[108935684, 108935684, 108935684, 108935684, 108935684, 108935684, 100193906, 100193906, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 73397933, 104501960, 174251915, 149687031, 174251480],[3620937, 3620937, 3620937, 3620937, 3620937, 3620937, 3952987, 3952987, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 5465064, 3775105, 2184597, 2576330, 2184603]⟩,
⟨47855,124516915927,34035962057,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 141382231, 141382231, 202924353, 202924353, 168304994, 120138435, 120138435, 120138435, 168304994, 120138435, 120138435, 120138435, 168304994, 112399454, 64147729, 100727936, 194035854, 148571037, 175687860],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2744160, 2744160, 1838276, 1838276, 2266271, 3265020, 3265020, 3265020, 2266271, 3265020, 3265020, 3265020, 2266271, 3500496, 6282022, 3930411, 1945636, 2594916, 2167253]⟩,
⟨66114,93916814887,27909946406,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 94698049, 187229288, 146787973, 174468005],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4327133, 4327133, 2122706, 2122706, 3302125, 4704087, 4704087, 4704087, 3302125, 4704087, 4704087, 4704087, 3302125, 4924321, 8220348, 4185324, 2027850, 2625445, 2181987]⟩]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 104913166098399274 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 104913166098399274 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 104913166098399274 ≤ 107330556941055164 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116255154],
![0,0,0,0],
![132046820668,85957549282,542103635,228221903],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1316689679],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13067613639,0,303154738],
![0,0,0,0],
![638222129870,1444651281836,138707776520,1283502603],
![7477488931992,0,0,0],
![39829357434116,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116712450,116460575152,29899689575,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,132268254694,16782090827,401976891]
    | 3 => ![414177907548,122167587815,19067624375,437366799]
    | 4 => ![414177907548,132268254694,16782090745,437366799]
    | 5 => ![1065610851830,96781294438,16782090829,566026211]
    | 7 => ![1158599423970,96822736894,16822394749,518971729]
    | 9 => ![1046187356944,94958420264,17789606579,605307210]
    | 10 => ![1158196342830,96815504895,16816542745,519174949]
    | 12 => ![1003426657944,95069809638,17355714745,604195890]
    | 13 => ![1179585767040,97199381018,21031832975,510932929]
    | 15 => ![3067464355894,96781294438,16782090829,520373102]
    | 16 => ![3067464355894,137995809396,51447135754,332336399]
    | 17 => ![3067464355894,96781294438,16782090829,520373102]
    | 18 => ![2589302853510,128296763452,44276210304,275412886]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132267474691,16781012408,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 89299922, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 46970332, 36900977, 90334620, 173368745, 145283841, 173368310],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 5191502, 5191502, 4780008, 4780008, 4457985, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8650342, 11063389, 4405722, 2195265, 2658477, 2195270]⟩,
⟨67524,122166807812,19066545956,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89985308, 175908227, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4423366, 2164592, 2660746, 2195270]⟩,
⟨67524,132267474691,16781012326,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89985308, 173368745, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4423366, 2195265, 2660746, 2195270]⟩,
⟨52162,96780514435,16781068875,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 45301282, 93761891, 173368745, 146297299, 173368310],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 3929798, 3929798, 3373346, 3373346, 4457985, 7119997, 7119997, 7119997, 3690351, 7119997, 7119997, 7119997, 3690351, 7621758, 8975339, 4232610, 2195265, 2636221, 2195270]⟩,
⟨53724,96821956891,16821368617,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116540187, 116540187, 89507674, 56932725, 56932725, 56932725, 107188202, 56932725, 56932725, 56932725, 107188202, 53265277, 47595822, 94698049, 173413527, 146574125, 173413092],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 3920848, 3920848, 3365772, 3365772, 4447491, 7102996, 7102996, 7102996, 3681700, 7102996, 7102996, 7102996, 3681700, 7604110, 8531866, 4185324, 2194724, 2630141, 2194729]⟩,
⟨51492,94957640261,17788587595,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94493302, 60103911, 60103911, 60103911, 113158646, 60103911, 60103911, 60103911, 113158646, 56232184, 39826286, 93566345, 174488207, 146239475, 174092759],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4454084, 4454084, 3416495, 3416495, 4195666, 6718098, 6718098, 6718098, 3474098, 6718098, 6718098, 6718098, 3474098, 7193124, 10236754, 4242487, 2181743, 2637490, 2186520]⟩,
⟨54930,96814724892,16815519327,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116500911, 116500911, 89477508, 56769006, 56913538, 56913538, 107152078, 56913538, 56913538, 56913538, 107152078, 53247326, 47585877, 94693991, 173407025, 146572925, 173406590],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3922403, 3922403, 3366872, 3366872, 4449015, 7124059, 7105464, 7105464, 3682956, 7105464, 7105464, 7105464, 3682956, 7606672, 8533750, 4185529, 2194802, 2630168, 2194808]⟩,
⟨51440,95069029635,17354688413,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 90308490, 89512966, 110648344, 110648344, 92256745, 58681314, 58681314, 58681314, 110480300, 58681314, 58681314, 58681314, 110480300, 54901227, 43766851, 93135853, 174006105, 146112177, 174005670],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4407042, 4447224, 3561385, 3561385, 4308635, 6882117, 6882117, 6882117, 3567228, 6882117, 6882117, 6882117, 3567228, 7370584, 9295030, 4264231, 2187566, 2640286, 2187572]⟩,
⟨59598,97198601015,21030770987,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 111205807, 70734161, 70734161, 70734161, 133172387, 70734161, 70734161, 70734161, 133172387, 66177663, 48113672, 94909328, 178090681, 146636601, 174364446],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 3839864, 3839864, 3050088, 3050088, 3542001, 5677123, 5677123, 5677123, 2924457, 5677123, 5677123, 5677123, 2924457, 6080958, 8437567, 4176392, 2138231, 2628769, 2183238]⟩,
⟨49350,96780514435,16781080805,0,0,0,0,[112631412, 112631412, 112631412, 112631412, 112631412, 112631412, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 94698049, 113915453, 173368745, 152256793, 173368310],[3492431, 3492431, 3492431, 3492431, 3492431, 3492431, 3929798, 3929798, 3373346, 3373346, 4457985, 7119997, 7119997, 7119997, 3690351, 7119997, 7119997, 7119997, 3690351, 7621758, 4185324, 3447783, 2195265, 2533534, 2195270]⟩,
⟨29424,137995029393,51446211524,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 203270751, 203270751, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 113915453, 202924353, 152256793, 178209412],[1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1835423, 1835423, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4185324, 3447783, 1838276, 2533534, 2136797]⟩,
⟨50208,96780514435,16781073483,0,0,0,0,[112631412, 112631412, 112631412, 112631412, 112631412, 112631412, 100742440, 100742440, 116269691, 116269691, 89299922, 56800581, 56800581, 56800581, 106939412, 56800581, 56800581, 56800581, 106939412, 53141645, 94698049, 113915453, 173368745, 152256793, 173368310],[3492431, 3492431, 3492431, 3492431, 3492431, 3492431, 3929798, 3929798, 3373346, 3373346, 4457985, 7119997, 7119997, 7119997, 3690351, 7119997, 7119997, 7119997, 3690351, 7621758, 4185324, 3447783, 2195265, 2533534, 2195270]⟩,
⟨47855,128295983449,44275202499,0,0,0,0,[202085843, 202085843, 202085843, 202085843, 202085843, 202085843, 183109872, 183109872, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 82899169, 109101587, 202924353, 150833312, 177235560],[1848404, 1848404, 1848404, 1848404, 1848404, 1848404, 2077606, 2077606, 1838276, 1838276, 1838276, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 2621991, 2230441, 2829870, 4817772, 3615168, 1838276, 2557240, 2148559]⟩,
⟨75098,116459795149,29898527905,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 157296907, 157296907, 164896072, 164896072, 156916409, 99809100, 99809100, 99809100, 180017393, 99809100, 99809100, 99809100, 180017393, 93379677, 57503469, 98740305, 187943855, 147769437, 175139458],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 2449597, 2449597, 2323042, 2323042, 2455934, 3969255, 3969255, 3969255, 2114959, 3969255, 3969255, 3969255, 2114959, 4251915, 7029567, 4014438, 2019219, 2608265, 2173877]⟩]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 113214050988782741 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 113214050988782741 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 113214050988782741 ≤ 115731968323306873 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11876029563,0,257050828],
![0,0,0,0],
![207445107226,68785120849,2315014714,3593796],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1180706622],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11539615345,0,282880372],
![0,0,0,0],
![562823843312,1451441287000,136900413607,1523592459],
![7477488931992,0,0,0],
![39829357434116,0,0,0],
![0,0,0,0],
![36356242486410,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116712450,108285571893,31508234209,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,132115998546,16816542579,401976795]
    | 3 => ![414177907160,122026641317,19099516818,437366631]
    | 4 => ![414177907160,132115998546,16816542579,437366631]
    | 5 => ![1065610853426,96815686438,16816542650,566026211]
    | 7 => ![1158599423970,96822735319,16822395109,518971729]
    | 9 => ![1046187356944,95224386903,17789606556,577948744]
    | 10 => ![1158196345130,96815686438,16816542653,519175036]
    | 12 => ![1003426499362,95668880262,17355714579,604195839]
    | 13 => ![1179585767040,97199379795,21031832809,510932929]
    | 15 => ![3441877175340,96815686438,16816542653,519175036]
    | 16 => ![3067464355894,143292208266,49674224675,332336399]
    | 17 => ![3449989594324,96815686438,16816542653,519175036]
    | 18 => ![2754179956944,128646463826,43433756315,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218543,16815464160,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 90334620, 173368745, 145283841, 173368310],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 4378103, 4378103, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 4405722, 2195265, 2658477, 2195270]⟩,
⟨67524,122025861314,19098438399,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89985308, 175905383, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4423366, 2164626, 2660746, 2195270]⟩,
⟨67524,132115218543,16815464160,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89122158, 173368745, 145180548, 173368310],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4466964, 2195265, 2660746, 2195270]⟩,
⟨52162,96814906435,16815520696,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 93761891, 173368745, 146297299, 173368310],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 3155346, 3155346, 4019684, 6427950, 6427950, 6427950, 3751047, 6427950, 6427950, 6427950, 3751047, 6881611, 8975339, 4232610, 2195265, 2636221, 2195270]⟩,
⟨53724,96821955316,16821368977,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 94698049, 173375248, 146574125, 173374812],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 3032604, 3032604, 4018409, 6425980, 6425980, 6425980, 3483871, 6425980, 6425980, 6425980, 3483871, 6879541, 8531866, 4185324, 2195186, 2630141, 2195192]⟩,
⟨51492,95223606900,17788587572,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 93566345, 174449927, 146239475, 174092759],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 3208344, 3208344, 3809466, 6104644, 6104644, 6104644, 3809466, 6104644, 6104644, 6104644, 3809466, 6537471, 9074280, 4242487, 2182206, 2637490, 2186520]⟩,
⟨54930,96814906435,16815519235,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 94693991, 173368745, 146572925, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3485029, 6427950, 6427950, 6427950, 3485029, 6881611, 8533750, 4185529, 2195265, 2630168, 2195270]⟩,
⟨51440,95668100259,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 93135853, 173967825, 146112177, 173967390],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 3325018, 3325018, 3958839, 6246457, 6246457, 6246457, 3958839, 6246457, 6246457, 6246457, 3958839, 6690924, 9295030, 4264231, 2188029, 2640286, 2188034]⟩,
⟨59598,97198599792,21030770821,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 94909328, 178052401, 146636601, 174364446],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2880766, 2880766, 3423573, 5232996, 5232996, 5232996, 3423573, 5232996, 5232996, 5232996, 3423573, 5606918, 8437567, 4176392, 2138693, 2628769, 2183238]⟩,
⟨49350,96814906435,16815532629,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 103936881, 117684838, 173368745, 153371415, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 3794753, 3333722, 2195265, 2514971, 2195270]⟩,
⟨29424,143291428263,49673300445,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 113915453, 202924353, 152256793, 178209412],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1445062, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 4185324, 3447783, 1838276, 2533534, 2136797]⟩,
⟨50208,96814906435,16815525307,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 104137059, 117766509, 173368745, 153395566, 173368310],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 3787793, 3331435, 2195265, 2514569, 2195270]⟩,
⟨47855,128645683823,43432748510,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 202924353, 202924353, 202924353, 149995914, 149995914, 149995914, 170456466, 149995914, 149995914, 149995914, 202924353, 140333598, 86967597, 110761479, 202943427, 151324149, 177571359],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1899269, 1899269, 1838276, 1838276, 1838276, 2571186, 2571186, 2571186, 2230441, 2571186, 2571186, 2571186, 1838276, 2767189, 4575791, 3557451, 1838119, 2549066, 2144503]⟩,
⟨75098,108284791890,31507072539,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 172243401, 170456466, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 98740305, 189692847, 147769437, 175139458],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 2208857, 2230441, 2641534, 3783646, 3783646, 3783646, 2641534, 3783646, 3783646, 3783646, 2641534, 3973676, 7029567, 4014438, 1998093, 2608265, 2173877]⟩]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 113615919935954130 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 113615919935954130 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 113615919935954130 ≤ 116133837270478262 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78364060470,0,0,540594727],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250822459512,36183665269,0,303894172],
![0,0,0,0],
![991296152218,100252474506,5167062749,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773028182],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8712275100,0,237471636],
![0,0,0,0],
![0,487927173995,70979323165,1534523768],
![8414589277490,0,0,0],
![39450398775180,0,0,0],
![0,911644996686,65059700529,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692949410,95081294518,27681045216,452834548]
  | some i => match i.val with
    | 1 => ![448875076696,131166629794,17031361458,401976795]
    | 3 => ![414177910492,121147792063,19298378876,437366569]
    | 4 => ![414177910492,129156463891,17486212730,437366569]
    | 5 => ![762961990224,89384492361,17031361547,626722712]
    | 7 => ![843002283606,90368959593,17607069857,559057048]
    | 9 => ![749697949190,89364276441,17031361547,640118168]
    | 10 => ![822465039900,87351507034,18300111216,573821612]
    | 12 => ![725478099386,90522761833,17031361547,664670402]
    | 13 => ![850029277126,87200780089,23145100403,554514620]
    | 15 => ![2523119019580,87438297109,17607069857,559057048]
    | 16 => ![3425394679800,124517695930,46822186222,273903814]
    | 17 => ![2095981140120,87438297109,17607069857,559057048]
    | 18 => ![1827068389620,110096163703,30109644163,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165849791,17030283039,140361184,2766584,103142248,3828346,[65773344, 65773344, 65773344, 65773344, 65773344, 65773344, 53637224, 53637224, 148982658, 148982658, 114424791, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 103530719, 147760845, 175818840],[6117659, 6117659, 6117659, 6117659, 6117659, 6117659, 7551015, 7551015, 2588061, 2588061, 3430072, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 3854381, 3811924, 2608408, 2165671]⟩,
⟨67524,121147012060,19297300457,129511539,3004853,95169554,4165391,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 164197540, 164197540, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106049627, 147657552, 175818840],[6563494, 6563494, 6563494, 6563494, 6563494, 6563494, 7912683, 7912683, 2334676, 2334676, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3721290, 2610129, 2165671]⟩,
⟨67524,129155683888,17485134311,129511539,3004853,95169554,4165391,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 146945235, 152035351, 116769385, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 104036109, 147657552, 175818840],[6563494, 6563494, 6563494, 6563494, 6563494, 6563494, 7912683, 7912683, 2621991, 2537222, 3359354, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 3869149, 3791303, 2610129, 2165671]⟩,
⟨52162,89383712358,17030339593,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69887249, 69887249, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 137027219, 72781631, 72781631, 72781631, 137027219, 68093243, 49476399, 103530719, 103530719, 148462589, 175818840],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5744544, 5744544, 2588061, 2588061, 3430072, 5514127, 5514127, 5514127, 2839801, 5514127, 5514127, 5514127, 2839801, 5907077, 8201644, 3811924, 3811924, 2596722, 2165671]⟩,
⟨53724,90368179590,17606043725,0,0,0,0,[105164952, 105164952, 105164952, 105164952, 105164952, 105164952, 75404985, 75404985, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 51451435, 104170395, 104170395, 148700868, 176458516],[3752051, 3752051, 3752051, 3752051, 3752051, 3752051, 5311997, 5311997, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7880204, 3786634, 3786634, 2592753, 2157945]⟩,
⟨51492,89363496438,17030342563,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68972866, 68972866, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 137027219, 72781631, 72781631, 72781631, 137027219, 68093243, 49149102, 103530719, 103530719, 148423102, 175818840],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5827232, 5827232, 2588061, 2588061, 3430072, 5514127, 5514127, 5514127, 2839801, 5514127, 5514127, 5514127, 2839801, 5907077, 8258307, 3811924, 3811924, 2597379, 2165671]⟩,
⟨54930,87350727031,18299087798,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73989200, 73989200, 157497755, 157497755, 120964737, 76941465, 76941465, 76941465, 142326174, 76941465, 76941465, 76941465, 142326174, 71985113, 50944664, 104940441, 104940441, 148639729, 176490781],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5417994, 5417994, 2446252, 2446252, 3241883, 5205707, 5205707, 5205707, 2723430, 5205707, 5205707, 5205707, 2723430, 5577536, 7960056, 3759858, 3759858, 2593772, 2157555]⟩,
⟨51440,90521981830,17030335215,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67303221, 67303221, 148982658, 148982658, 114424791, 72781631, 72781631, 72781631, 135640196, 72781631, 72781631, 72781631, 135640196, 68093243, 48551465, 103530719, 103530719, 148351000, 175818840],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5978789, 5978789, 2588061, 2588061, 3430072, 5514127, 5514127, 5514127, 2870261, 5514127, 5514127, 5514127, 2870261, 5907077, 8361774, 3811924, 3811924, 2598580, 2165671]⟩,
⟨59598,87200000086,23144038415,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75889405, 75889405, 190014463, 190014463, 144226380, 78841870, 78841870, 78841870, 144226380, 78841870, 78841870, 78841870, 144226380, 78841870, 51624829, 105776070, 110323762, 148721787, 176546920],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5278486, 5278486, 1994209, 1994209, 2681700, 5074243, 5074243, 5074243, 2681700, 5074243, 5074243, 5074243, 2681700, 5074243, 7852882, 3730802, 3572671, 2592405, 2156877]⟩,
⟨49350,87437517106,17606059833,0,0,0,0,[106946805, 106946805, 106946805, 106946805, 106946805, 106946805, 108685524, 108685524, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 92909184, 104170395, 104170395, 153702555, 176458516],[3690093, 3690093, 3690093, 3690093, 3690093, 3690093, 3629635, 3629635, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4275680, 3786634, 3786634, 2509457, 2157945]⟩,
⟨29424,124516915927,46821261992,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 131703436, 136631635, 156388619, 181792063],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3404045, 2956716, 2848488, 2464723, 2093523]⟩,
⟨50208,87437517106,17606052511,0,0,0,0,[106946805, 106946805, 106946805, 106946805, 106946805, 106946805, 108685524, 108685524, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82369334, 104170395, 104170395, 152430971, 176458516],[3690093, 3690093, 3690093, 3690093, 3690093, 3690093, 3629635, 3629635, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4849285, 3786634, 3786634, 2530633, 2157945]⟩,
⟨47855,110095383700,30108636358,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 143243533, 143243533, 202924353, 202924353, 181838619, 115661246, 115661246, 115661246, 202924353, 115661246, 115661246, 115661246, 211580507, 108210675, 75733771, 115612363, 118062144, 151630421, 178536816],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2703284, 2703284, 1838276, 1838276, 2092961, 3390383, 3390383, 3390383, 1838276, 3390383, 3390383, 3390383, 1766989, 3646147, 5289252, 3391751, 3323157, 2543965, 2132842]⟩,
⟨66114,95080514515,27679930712,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88137000, 88137000, 170456466, 170456466, 156473974, 85537061, 85537061, 85537061, 156473974, 85537061, 85537061, 85537061, 156473974, 85537061, 56008771, 107564690, 115363701, 149250690, 176908760],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4516725, 4516725, 2230441, 2230441, 2463302, 4660876, 4660876, 4660876, 2463302, 4660876, 4660876, 4660876, 2463302, 4660876, 7221867, 3668609, 3398714, 2583597, 2152507]⟩]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 108663798328063912 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 108663798328063912 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 108663798328063912 ≤ 111081189170719802 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43214931930,0,221389680],
![0,0,0,0],
![1450728595874,112380910918,7706489012,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774092754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403838,0,221094291],
![0,0,0,0],
![0,339113747515,65125677349,1844128089],
![4226344390714,0,0,0],
![39362061586350,0,0,0],
![0,1070705027434,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,108285576857,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875083390,132115998545,16816542706,401976795]
    | 3 => ![414177904920,122026641315,19099516889,437366589]
    | 4 => ![414177904920,132115998545,16816542706,437366589]
    | 5 => ![1065610860640,96814377070,16816766269,568552074]
    | 7 => ![1158599406970,96822735319,16822394739,518971992]
    | 9 => ![1046187356944,95260306265,17789606590,578942592]
    | 10 => ![1158196341172,96815536310,16816542706,519219492]
    | 12 => ![1003426502020,95260306265,17355714579,604864212]
    | 13 => ![1179585771134,97199404331,21031832684,509437626]
    | 15 => ![1977123337774,96814377070,16816766269,519209592]
    | 16 => ![3789340092388,129040560887,44282766879,332336399]
    | 17 => ![1977123337774,96814377070,16816766269,519209592]
    | 18 => ![3003003278564,128646463826,37047120579,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464287,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164584035, 164584035, 126407285, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75223921, 63805705, 99609600, 99609600, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2328239, 2328239, 3089491, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324522, 6317137, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,122025861312,19098438470,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179906010, 179906010, 138175194, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102146238, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2116304, 2116304, 2814590, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3977689, 3870453, 2832564, 2311258]⟩,
⟨67524,132115218542,16815464287,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164584035, 164584035, 126407285, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75223921, 62949534, 99609600, 99609600, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2328239, 2328239, 3089491, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324522, 6405038, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,96813597067,16815744315,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 99609848, 99609848, 138473479, 165603908],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5559951, 3977678, 3977678, 2808040, 2311254]⟩,
⟨53724,96821955316,16821368607,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164623311, 164623311, 126437451, 80422460, 80422460, 80422460, 151412750, 80422460, 80422460, 80422460, 151412750, 75241872, 74500551, 99616102, 99616102, 138750305, 165610162],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2327585, 2327585, 3088646, 4965081, 4965081, 4965081, 2547590, 4965081, 4965081, 4965081, 2547590, 5323280, 5377286, 3977414, 3977414, 2801960, 2311150]⟩,
⟨51492,95259526262,17788587606,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171114665, 170456466, 131423079, 83593646, 83593646, 83593646, 157383194, 83593646, 83593646, 83593646, 157383194, 78208779, 71726722, 99609600, 99609600, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2222491, 2230441, 2962873, 4776466, 4776466, 4776466, 2448160, 4776466, 4776466, 4776466, 2448160, 5118038, 5598107, 3977689, 3977689, 2809309, 2299194]⟩,
⟨54930,96814756307,16815519288,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164584035, 164584035, 126407285, 80403273, 80403273, 80403273, 151376626, 80403273, 80403273, 80403273, 151376626, 75223921, 74490605, 99609600, 99609600, 138749105, 165603660],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2328239, 2328239, 3089491, 4966229, 4966229, 4966229, 2548192, 4966229, 4966229, 4966229, 2548192, 5324522, 5378078, 3977689, 3977689, 2801986, 2311258]⟩,
⟨51440,95259526262,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168202638, 168202638, 129186522, 82171049, 82171049, 82171049, 154704847, 82171049, 82171049, 82171049, 154704847, 76877822, 70671579, 99609600, 99609600, 138288357, 166202740],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2267976, 2267976, 3011990, 4861079, 4861079, 4861079, 2492765, 4861079, 4861079, 4861079, 2492765, 5210110, 5682105, 3977689, 3977689, 2812105, 2301281]⟩,
⟨59598,97198624328,21030770696,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192874572, 192874572, 148135585, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154258, 75018400, 104022041, 104022041, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 1959663, 1959663, 2602167, 4335678, 4335678, 4335678, 2258240, 4335678, 4335678, 4335678, 2258240, 4515853, 5338739, 3791792, 3791792, 2800588, 2294669]⟩,
⟨49350,96813597067,16815756245,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 99609848, 99609848, 141187041, 165603908],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4185324, 3977678, 3977678, 2748447, 2311254]⟩,
⟨29424,129039780884,44281842649,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 233134657, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 130127627, 130127627, 146581988, 171914978],[1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1589483, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2230441, 1838276, 2413305, 2787353, 2991323, 2991323, 2629969, 2212824]⟩,
⟨50208,96813597067,16815748923,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 99609848, 99609848, 141187041, 165603908],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4185324, 3977678, 3977678, 2748447, 2311254]⟩,
⟨47855,128645683823,37046112774,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478382, 189478382, 250671240, 202924353, 202924353, 146733035, 146733035, 146733035, 202924353, 146733035, 146733035, 146733035, 250671240, 137280907, 120012170, 122088020, 122088020, 144241073, 170313477],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2000684, 2000684, 1445062, 1838276, 1838276, 2626651, 2626651, 2626651, 1838276, 2626651, 2626651, 2626651, 1445062, 2834230, 3268556, 3210431, 3210431, 2681377, 2232822]⟩,
⟨75098,108284796854,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 112390814, 115603332, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1838276, 1838276, 1995425, 3825829, 3825829, 3825829, 1995425, 3825829, 3825829, 3825829, 1995425, 3825829, 4728019, 3500797, 3392004, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 116015055638330398 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 116015055638330398 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 116015055638330398 ≤ 118532972972854530 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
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
  | none => ![1027692891024,96362425942,27427829366,452833891]
  | some i => match i.val with
    | 1 => ![448875083390,129326713667,17447689766,401976795]
    | 3 => ![414177905408,119444545658,19683782066,437366609]
    | 4 => ![414177905408,126799288658,18019583966,437366609]
    | 5 => ![762962098234,87453509767,17447689766,620578836]
    | 7 => ![833158200024,86648593210,18419139478,565419224]
    | 9 => ![749698020064,87453509767,17447689766,632440875]
    | 10 => ![822464898368,86378967553,18519546566,573821624]
    | 12 => ![725478237244,88529118202,17447689766,655180361]
    | 13 => ![850029451024,87200597195,23145100356,554514824]
    | 15 => ![1474788643324,85938398567,17777678878,592537124]
    | 16 => ![3452307608824,124517696199,43811180966,273903814]
    | 17 => ![1812170936854,85938398567,17777678878,592537124]
    | 18 => ![1851062596654,110096163703,29076982678,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129325933664,17446611347,140361184,2766584,103142248,3828346,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161357879, 161357879, 123929454, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73749383, 63805705, 95541006, 95541011, 132401847, 160586905],[5744431, 5744431, 5744431, 5744431, 5744431, 5744431, 6849576, 6849576, 2381967, 2381967, 3158871, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5437085, 6317137, 4149688, 4149688, 2941379, 2394806]⟩,
⟨67524,119443765655,19682703647,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176365211, 170456466, 135455703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98025558, 132298554, 160586905],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2159072, 2230441, 2874313, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 4149688, 4044654, 2943647, 2394806]⟩,
⟨67524,126798508655,18018505547,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 165196096, 165196096, 126877362, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75503660, 62949534, 95541006, 96176449, 132298554, 160586905],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2318046, 2318046, 3076328, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5305170, 6405038, 4149688, 4122825, 2943647, 2394806]⟩,
⟨52162,87452729764,17446667812,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68808279, 95541006, 95541011, 133005385, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718129, 5718129, 2381967, 2381967, 3158871, 5075257, 5075257, 5075257, 2597608, 5075257, 5075257, 5075257, 2597608, 5437085, 5842172, 4149688, 4149688, 2928124, 2394806]⟩,
⟨53724,86647813207,18418113346,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 74116251, 74116251, 167877677, 167877677, 128936927, 82012290, 82012290, 82012290, 154405949, 82012290, 82012290, 82012290, 154405949, 76729290, 70540403, 96620395, 96620399, 133214357, 161213438],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 5407880, 5407880, 2273387, 2273387, 3018660, 4870522, 4870522, 4870522, 2497742, 4870522, 4870522, 4870522, 2497742, 5220385, 5692548, 4104057, 4104057, 2923535, 2384372]⟩,
⟨51492,87452729764,17446670782,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68480982, 95541006, 95541011, 132965898, 160586905],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5780956, 5780956, 2381967, 2381967, 3158871, 5075257, 5075257, 5075257, 2597608, 5075257, 5075257, 5075257, 2597608, 5437085, 5871881, 4149688, 4149688, 2928991, 2394806]⟩,
⟨54930,86378187550,18518523148,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 168551550, 168551550, 129454489, 82341494, 82341494, 82341494, 155025747, 82341494, 82341494, 82341494, 155025747, 77037287, 70276544, 96399547, 96731963, 133182524, 161191659],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5455141, 5455141, 2262165, 2262165, 3006106, 4850941, 4850941, 4850941, 2487420, 4850941, 4850941, 4850941, 2487420, 5199079, 5713553, 4113393, 4099341, 2924234, 2384735]⟩,
⟨51440,88528338199,17446663434,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 67883344, 95541006, 95541011, 132893796, 160586905],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5903013, 5903013, 2381967, 2381967, 3158871, 5075257, 5075257, 5075257, 2597608, 5075257, 5075257, 5075257, 2597608, 5437085, 5926130, 4149688, 4149688, 2930575, 2394806]⟩,
⟨59598,87199817192,23144038368,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199595537, 199595537, 153297551, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 96906993, 101871467, 133264583, 161247799],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5336352, 5336352, 1878483, 1878483, 2516201, 4588418, 4588418, 4588418, 2410432, 4588418, 4588418, 4588418, 2410432, 4588418, 5659406, 4091941, 3882068, 2922432, 2383800]⟩,
⟨49350,85937618564,17776668854,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 86372969, 95907661, 95907665, 135124484, 160953560],[3943300, 3943300, 3943300, 3943300, 3943300, 3943300, 3593017, 3593017, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4611159, 4134188, 4134188, 2881587, 2388700]⟩,
⟨29424,124516916196,43810256736,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 165264885, 165264885, 165264885, 202924353, 165264885, 165264885, 165264885, 202924353, 154618988, 135169271, 124833774, 124833779, 141011534, 166547754],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2316900, 2316900, 2316900, 1838276, 2316900, 2316900, 2316900, 1838276, 2494194, 2880603, 3133549, 3133549, 2752301, 2295536]⟩,
⟨50208,85937618564,17776661532,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 95907661, 95907665, 136128867, 160953560],[3943300, 3943300, 3943300, 3943300, 3943300, 3943300, 3593017, 3593017, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4185324, 4134188, 4134188, 2859530, 2388700]⟩,
⟨47855,110095383700,29075974873,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 130628824, 130628824, 202924353, 202924353, 183874262, 116956038, 116956038, 116956038, 202924353, 116956038, 116956038, 116956038, 202924353, 109422060, 95657722, 108462443, 108462447, 136244647, 163286563],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2980316, 2980316, 1838276, 1838276, 2068373, 3354128, 3354128, 3354128, 1838276, 3354128, 3354128, 3354128, 1838276, 3604025, 4144754, 3637392, 3637392, 2856987, 2349847]⟩,
⟨66114,96361645939,27426714862,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 104348709, 106630055, 133793485, 161609639],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4697783, 4697783, 1838276, 1838276, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 5316447, 3780433, 3701107, 2910817, 2377774]⟩]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 105203462352541429 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 105203462352541429 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 105203462352541429 ≤ 107620853195197319 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111352593664,0,0,477048273],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501823891604,57441017758,0,929765919],
![0,0,0,0],
![1523738472698,109427654824,6399952746,0],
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
![0,337359938666,65974167254,1804203819],
![4226344390714,0,0,0],
![39362061586350,0,0,0],
![0,1068704910667,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692891024,100368348426,26636057801,452833891]
  | some i => match i.val with
    | 1 => ![448875083390,130091712294,17274588992,401976795]
    | 3 => ![414177905408,120152719873,19523539540,437366609]
    | 4 => ![414177905408,129124159171,17493522940,437366609]
    | 5 => ![762962098234,89358064946,17274588992,650910333]
    | 7 => ![822275742394,86377327351,18478359640,573970678]
    | 9 => ![749698020064,89242856166,17295609798,649948513]
    | 10 => ![822464898368,86379011966,18519546480,573822178]
    | 12 => ![725478237244,89358064946,17274588992,655180361]
    | 13 => ![850029451024,87200630234,23145100353,554514620]
    | 15 => ![1812170936854,86135775954,17972368880,595361237]
    | 16 => ![3523956264464,124517695930,44665161478,273903814]
    | 17 => ![1812170936854,86135775954,17972368880,595361237]
    | 18 => ![1808103512024,120465351079,28876375540,290322869]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130090932291,17273510573,140361184,2766584,103142248,3828346,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 143559294, 77621338, 77621338, 77621338, 143559294, 72621191, 63805705, 99609600, 99609600, 137460021, 165603660],[5744431, 5744431, 5744431, 5744431, 5744431, 5744431, 6849576, 6849576, 2423075, 2423075, 3211954, 5158676, 5158676, 5158676, 2696350, 5158676, 5158676, 5158676, 2696350, 5526899, 6317137, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,120151939870,19522461121,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 173983113, 173983113, 133626154, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102108434, 137356728, 165603660],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2187844, 2187844, 2914492, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3977689, 3872051, 2832564, 2311258]⟩,
⟨67524,129123379168,17492444521,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160358839, 160358839, 123162150, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 73292766, 62949534, 99609600, 99852860, 137356728, 165603660],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2398604, 2398604, 3180355, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5473436, 6405038, 3977689, 3967405, 2832564, 2311258]⟩,
⟨52162,89357284943,17273567038,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 146139034, 77621338, 77621338, 77621338, 146139034, 72621191, 68808279, 99609600, 99609600, 138063559, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718129, 5718129, 2423075, 2423075, 3211954, 5158676, 5158676, 5158676, 2639696, 5158676, 5158676, 5158676, 2639696, 5526899, 5842172, 3977689, 3977689, 2817042, 2311258]⟩,
⟨53724,86376547348,18477333508,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 166968484, 146945235, 128238629, 81568127, 81568127, 81568127, 153569716, 81568127, 81568127, 81568127, 153569716, 76313739, 70271873, 100947123, 100947123, 138240135, 166208029],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5455977, 5455977, 2288529, 2621991, 3038213, 4896939, 4896939, 4896939, 2511669, 4896939, 4896939, 4896939, 2511669, 5249132, 5713925, 3921145, 3921145, 2813164, 2301193]⟩,
⟨51492,89242076163,17294590814,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 159030565, 159030565, 122141980, 77690259, 77690259, 77690259, 146268792, 77690259, 77690259, 77321941, 146268792, 72685672, 68480982, 99632956, 99632956, 138024072, 165627016],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5780956, 5780956, 2420725, 2420725, 3208920, 5153908, 5153908, 5153908, 2636847, 5153908, 5153908, 5179387, 2636847, 5521766, 5871881, 3976701, 3976701, 2817909, 2310869]⟩,
⟨54930,86378231963,18518523062,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 167244906, 167244906, 128450932, 81703166, 81703166, 81703166, 153823956, 81703166, 81703166, 81703166, 153823956, 76440079, 70276544, 100951032, 100951032, 138240698, 166208414],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5455141, 5455141, 2283926, 2283926, 3032268, 4888908, 4888908, 4888908, 2507435, 4888908, 4888908, 4888908, 2507435, 5240392, 5713553, 3920980, 3920980, 2813152, 2301187]⟩,
⟨51440,89357284943,17273562660,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 158889487, 158889487, 122033626, 77621338, 77621338, 77621338, 146139034, 77621338, 77621338, 77621338, 146139034, 72621191, 67883344, 99609600, 99609600, 137951970, 165603660],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5903013, 5903013, 2423075, 2423075, 3211954, 5158676, 5158676, 5158676, 2639696, 5158676, 5158676, 5158676, 2639696, 5526899, 5926130, 3977689, 3977689, 2819492, 2311258]⟩,
⟨59598,87199850231,23144038365,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 198288892, 198288892, 152293994, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 102863510, 102863510, 138322757, 166264554],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5336352, 5336352, 1894266, 1894266, 2532914, 4588418, 4588418, 4588418, 2410432, 4588418, 4588418, 4588418, 2410432, 4588418, 5659406, 3840130, 3840130, 2811350, 2300252]⟩,
⟨49350,86134995951,17971358856,0,0,0,0,[101399615, 101399615, 101399615, 101399615, 101399615, 101399615, 110940436, 110940436, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 100384911, 100384911, 141187041, 166378971],[3902016, 3902016, 3902016, 3902016, 3902016, 3902016, 3551229, 3551229, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4185324, 3944912, 3944912, 2748447, 2298347]⟩,
⟨29424,124516915927,44664237248,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 167426494, 167426494, 167426494, 202924353, 167426494, 167426494, 167426494, 202924353, 156641352, 136937240, 130043569, 130043569, 146283005, 171710433],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1445062, 2230441, 2280901, 2280901, 2280901, 1838276, 2280901, 2280901, 2280901, 1838276, 2460515, 2841777, 2993169, 2993169, 2636535, 2215295]⟩,
⟨50208,86134995951,17971351534,0,0,0,0,[101399615, 101399615, 101399615, 101399615, 101399615, 101399615, 110940436, 110940436, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 100384911, 100384911, 141187041, 166378971],[3902016, 3902016, 3902016, 3902016, 3902016, 3902016, 3551229, 3551229, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4185324, 3944912, 3944912, 2748447, 2298347]⟩,
⟨47855,120464571076,28875367735,0,0,0,0,[193801122, 193801122, 193801122, 193801122, 193801122, 193801122, 128243799, 128243799, 236753825, 236753825, 181836649, 115659982, 115659982, 115659982, 202924353, 115659982, 115659982, 115659982, 202924353, 108209493, 94597685, 112500474, 112500474, 141174932, 168215825],[1948471, 1948471, 1948471, 1948471, 1948471, 1948471, 3038068, 3038068, 1559678, 1559678, 2092985, 3390418, 3390418, 3390418, 1838276, 3390418, 3390418, 3390418, 1838276, 3646188, 4190393, 3496984, 3496984, 2748713, 2267756]⟩,
⟨66114,100367568423,26634943297,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 106989999, 110011232, 138851659, 166626394],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4697783, 4697783, 1838276, 1838276, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 5316447, 3688592, 3583539, 2799734, 2294226]⟩]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 107146536955040665 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 107146536955040665 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 107146536955040665 ≤ 109563927797696555 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80

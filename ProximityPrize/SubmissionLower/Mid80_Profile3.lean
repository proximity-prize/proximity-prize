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

section Prof_p_30_8_8_0_0
def p_30_8_8_0_0 : Profile := ⟨HS248, ML500, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = 1748843818 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
theorem p_30_8_8_0_0_valid : p_30_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_8_8_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_8_8_0_0
section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile := ⟨HS64, ML140, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = 1743250733 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
theorem p_31_0_0_0_0_valid : p_31_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_0_0_0_0
section Prof_p_31_11_0_0_0
def p_31_11_0_0_0 : Profile := ⟨HS249, ML501, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_11_0_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 0) i k = p_31_11_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = 1588761127 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
theorem p_31_11_0_0_0_valid : p_31_11_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_0_0_0
section Prof_p_31_11_1_0_0
def p_31_11_1_0_0 : Profile := ⟨HS65, ML143, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = 1562795807 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
theorem p_31_11_1_0_0_valid : p_31_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_1_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_1_0_0
section Prof_p_31_11_8_0_0
def p_31_11_8_0_0 : Profile := ⟨HS250, ML502, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = 1563998964 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
theorem p_31_11_8_0_0_valid : p_31_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_8_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_8_0_0
section Prof_p_31_11_9_0_0
def p_31_11_9_0_0 : Profile := ⟨HS66, ML146, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = 1538033644 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
theorem p_31_11_9_0_0_valid : p_31_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_9_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_9_0_0
section Prof_p_31_13_9_0_0
def p_31_13_9_0_0 : Profile := ⟨HS251, ML503, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = 1654490426 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
theorem p_31_13_9_0_0_valid : p_31_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_13_9_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_13_9_0_0
section Prof_p_31_15_11_0_0
def p_31_15_11_0_0 : Profile := ⟨HS67, ML149, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = 1404303506 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ML151.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
theorem p_31_15_11_0_0_valid : p_31_15_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_11_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_11_0_0
section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile := ⟨HS252, ML504, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ML505.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = 1390448966 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
theorem p_31_15_15_0_0_valid : p_31_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_15_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_15_0_0
section Prof_p_31_15_7_0_0
def p_31_15_7_0_0 : Profile := ⟨HS68, ML152, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = 1419983293 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
theorem p_31_15_7_0_0_valid : p_31_15_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_7_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_7_0_0
section Prof_p_31_16_0_0_0
def p_31_16_0_0_0 : Profile := ⟨HS253, ML507, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = 1732783806 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
theorem p_31_16_0_0_0_valid : p_31_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_0_0_0
section Prof_p_31_17_0_0_0
def p_31_17_0_0_0 : Profile := ⟨HS69, ML155, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = 1711506246 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
theorem p_31_17_0_0_0_valid : p_31_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_0_0_0
section Prof_p_31_17_17_0_0
def p_31_17_17_0_0 : Profile := ⟨HS254, ML508, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = 1681116459 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
theorem p_31_17_17_0_0_valid : p_31_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_17_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_17_0_0
section Prof_p_31_19_0_0_0
def p_31_19_0_0_0 : Profile := ⟨HS70, ML158, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = 1590790768 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
theorem p_31_19_0_0_0_valid : p_31_19_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_0_0_0
section Prof_p_31_19_16_0_0
def p_31_19_16_0_0 : Profile := ⟨HS255, ML509, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = 1586366301 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ML163.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
theorem p_31_19_16_0_0_valid : p_31_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_16_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_16_0_0
section Prof_p_31_19_17_0_0
def p_31_19_17_0_0 : Profile := ⟨HS71, ML161, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = 1560400981 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ML163.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
theorem p_31_19_17_0_0_valid : p_31_19_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_17_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_17_0_0
section Prof_p_31_19_1_0_0
def p_31_19_1_0_0 : Profile := ⟨HS256, ML510, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = 1564825448 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
theorem p_31_19_1_0_0_valid : p_31_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_1_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_1_0_0
section Prof_p_31_19_3_0_0
def p_31_19_3_0_0 : Profile := ⟨HS72, ML164, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = 1449427066 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ML166.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
theorem p_31_19_3_0_0_valid : p_31_19_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_3_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_3_0_0
section Prof_p_31_1_0_0_0
def p_31_1_0_0_0 : Profile := ⟨HS257, ML511, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = 1721973173 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
theorem p_31_1_0_0_0_valid : p_31_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_0_0_0
section Prof_p_31_1_1_0_0
def p_31_1_1_0_0 : Profile := ⟨HS73, ML167, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = 1696007853 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
theorem p_31_1_1_0_0_valid : p_31_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_1_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_1_0_0
section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS258, ML512, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = 1726764930 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
theorem p_31_20_0_0_0_valid : p_31_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_20_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0
section Prof_p_31_21_0_0_0
def p_31_21_0_0_0 : Profile := ⟨HS74, ML168, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = 1705487370 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
theorem p_31_21_0_0_0_valid : p_31_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_21_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_21_0_0_0
section Prof_p_31_24_0_0_0
def p_31_24_0_0_0 : Profile := ⟨HS259, ML513, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ML255.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = 1719748634 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
theorem p_31_24_0_0_0_valid : p_31_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_0_0_0
section Prof_p_31_24_8_0_0
def p_31_24_8_0_0 : Profile := ⟨HS75, ML169, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = 1704349000 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
theorem p_31_24_8_0_0_valid : p_31_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_8_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_8_0_0
section Prof_p_31_25_0_0_0
def p_31_25_0_0_0 : Profile := ⟨HS260, ML514, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_25_0_0_0_seedTab (i : ℕ) : Mass := ML255.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 0) i k = p_31_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = 1698471074 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
theorem p_31_25_0_0_0_valid : p_31_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_0_0_0
section Prof_p_31_25_25_0_0
def p_31_25_25_0_0 : Profile := ⟨HS76, ML170, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = 1652682241 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ML172.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
theorem p_31_25_25_0_0_valid : p_31_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_25_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_25_0_0
section Prof_p_31_25_8_0_0
def p_31_25_8_0_0 : Profile := ⟨HS261, ML515, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = 1683071440 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
theorem p_31_25_8_0_0_valid : p_31_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_8_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_8_0_0
section Prof_p_31_27_24_0_0
def p_31_27_24_0_0 : Profile := ⟨HS77, ML173, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = 1556067727 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
theorem p_31_27_24_0_0_valid : p_31_27_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_24_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_24_0_0
section Prof_p_31_27_3_0_0
def p_31_27_3_0_0 : Profile := ⟨HS262, ML516, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = 1436391894 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ML263.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
theorem p_31_27_3_0_0_valid : p_31_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_3_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_3_0_0
section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS78, ML176, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = 1566094180 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
theorem p_31_31_0_0_0_valid : p_31_31_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0
section Prof_p_31_31_11_0_0
def p_31_31_11_0_0 : Profile := ⟨HS263, ML517, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ML518.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = 1400796148 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ML519.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
theorem p_31_31_11_0_0_valid : p_31_31_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_11_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_11_0_0
section Prof_p_31_31_15_0_0
def p_31_31_15_0_0 : Profile := ⟨HS79, ML179, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = 1386941608 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
theorem p_31_31_15_0_0_valid : p_31_31_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_15_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_15_0_0
section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS264, ML520, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = 1560877845 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
theorem p_31_31_16_0_0_valid : p_31_31_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_16_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0
section Prof_p_31_31_17_0_0
def p_31_31_17_0_0 : Profile := ⟨HS80, ML182, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = 1534912525 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
theorem p_31_31_17_0_0_valid : p_31_31_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_17_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_17_0_0
section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile := ⟨HS265, ML521, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = 1403761427 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ML523.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
theorem p_31_31_23_0_0_valid : p_31_31_23_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_23_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_23_0_0
section Prof_p_31_31_27_0_0
def p_31_31_27_0_0 : Profile := ⟨HS81, ML185, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = 1396372269 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
theorem p_31_31_27_0_0_valid : p_31_31_27_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_27_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_27_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_27_0_0
section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS266, ML524, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = 1408483049 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0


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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![442130108072,67124425878,253948307,441017534]
private def vx3:Vec:=![643487892871,80859221157,694637776,393372705]
private def vx4:Vec:=![247967995399,46540120715,176260917,450245449]
private def vx5:Vec:=![404182467252,53261469574,2406452918,276570525]
private def vx6:Vec:=![23136688578751,0,0,0]
private def vx7:Vec:=![324814427259,31120599831,3131697744,194125389]
private def vx8:Vec:=![22909134300221,0,0,0]
private def vx9:Vec:=![0,0,0,866302414]
private def vx10:Vec:=![22461283544191,0,0,0]
private def vx11:Vec:=![163780746368,25744240805,2484131640,257139819]
private def vx12:Vec:=![22856032845581,0,0,0]
private def vx13:Vec:=![597245532740,84294032014,253951401,441017534]
private def vx14:Vec:=![1347123775873,103893738186,15386824305,567558638]
private def vx15:Vec:=![1614577631855,113785360458,15386828015,562667868]
private def vx16:Vec:=![1614577605483,113674024731,15386827398,567558638]
private def vx17:Vec:=![0,144324450651,0,0]
private def vx18:Vec:=![767009209252,58285707578,12759172952,270022592]
private def vx19:Vec:=![0,0,0,1008296372]
private def vx20:Vec:=![245743830275,66933793905,689230440,499090443]
private def vx21:Vec:=![0,0,0,1010982620]
private def vx22:Vec:=![0,0,839303013,0]
private def vx23:Vec:=![339162335895,51041107850,8669967009,546763034]
private def vx24:Vec:=![603370988662,54961492473,11187855209,351848656]
private def vx25:Vec:=![1614577631855,113686544529,15386828014,568760112]
private def vx26:Vec:=![0,0,0,810200337]
private def vx27:Vec:=![738601137006,59411246451,13243075954,259539130]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(129133709,2067441)
private def rt4:Nat×Nat:=(86442744,3161050)
private def rt5:Nat×Nat:=(250671290,991514)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(103936890,2603729)
private def rt8:Nat×Nat:=(94698056,2871715)
private def rt9:Nat×Nat:=(66755472,4136398)
private def rt10:Nat×Nat:=(81751163,3352513)
private def rt11:Nat×Nat:=(83063166,3298970)
private def rt12:Nat×Nat:=(50134267,5549324)
private def rt13:Nat×Nat:=(327800896,720331)
private def rt14:Nat×Nat:=(86967603,3139630)
private def rt15:Nat×Nat:=(73117973,3765088)
private def rt16:Nat×Nat:=(74063528,3713439)
private def rt17:Nat×Nat:=(70519449,3907026)
private def rt18:Nat×Nat:=(82759739,3311353)
private def rt19:Nat×Nat:=(73759730,3730033)
private def rt20:Nat×Nat:=(100714904,2697188)
private def rt21:Nat×Nat:=(90120330,3030366)
private def rt22:Nat×Nat:=(52610033,5281656)
private def rt23:Nat×Nat:=(49697842,5601166)
private def rt24:Nat×Nat:=(67906497,4064709)
private def rt25:Nat×Nat:=(138659566,1923902)
private def rt26:Nat×Nat:=(109822942,2463299)
private def rt27:Nat×Nat:=(59981979,4619198)
private def rt28:Nat×Nat:=(134636701,1984520)
private def rt29:Nat×Nat:=(75789804,3626504)
private def rt30:Nat×Nat:=(94169884,2890020)
private def rt31:Nat×Nat:=(79697742,3441014)
private def rt32:Nat×Nat:=(97410592,2793034)
private def rt33:Nat×Nat:=(79212777,3464032)
private def rt34:Nat×Nat:=(77626703,3539316)
private def rt35:Nat×Nat:=(128948447,2071000)
private def rt36:Nat×Nat:=(135339636,1973928)
private def rt37:Nat×Nat:=(65995342,4183740)
private def rt38:Nat×Nat:=(82017762,3341633)
private def rt39:Nat×Nat:=(85360625,3205211)
private def rt40:Nat×Nat:=(105072099,2576645)
private def rt41:Nat×Nat:=(73451080,3746892)
private def rt42:Nat×Nat:=(75516487,3639477)
private def rt43:Nat×Nat:=(75637108,3633752)
private def rt44:Nat×Nat:=(86172450,3172080)
private def rt45:Nat×Nat:=(67802623,4071179)
private def rt46:Nat×Nat:=(63399054,4363082)
private def rt47:Nat×Nat:=(65768133,4197891)
private def rt48:Nat×Nat:=(92639413,2943062)
private def rt49:Nat×Nat:=(90806630,3006581)
private def rt50:Nat×Nat:=(78830843,3482161)
private def rt51:Nat×Nat:=(176966768,1476439)
private def rt52:Nat×Nat:=(150242275,1761377)
private def rt53:Nat×Nat:=(83403941,3285063)
private def rt54:Nat×Nat:=(81940271,3344796)
private def rt55:Nat×Nat:=(87384205,3125192)
private def rt56:Nat×Nat:=(85856232,3184985)
private def rt57:Nat×Nat:=(54508736,5095690)
private def rt58:Nat×Nat:=(78455768,3499964)
private def rt59:Nat×Nat:=(75661076,3632614)
private def rt60:Nat×Nat:=(83138184,3295909)
private def rt61:Nat×Nat:=(133744260,1997968)
private def rt62:Nat×Nat:=(138157166,1931473)
private def rt63:Nat×Nat:=(139033799,1918263)
private def rt64:Nat×Nat:=(157307355,1680645)
private def rt65:Nat×Nat:=(79772689,3437456)
private def rt66:Nat×Nat:=(142330730,1868584)
private def rt67:Nat×Nat:=(143119346,1856701)
private def rt68:Nat×Nat:=(103762544,2608786)
private def rt69:Nat×Nat:=(90812843,3006365)
private def rt70:Nat×Nat:=(132755461,2012867)
private def rt71:Nat×Nat:=(118038752,2280598)
private def rt72:Nat×Nat:=(138524951,1925931)
private def rt73:Nat×Nat:=(68293373,4040614)
private def rt74:Nat×Nat:=(73497255,3744370)
private def rt75:Nat×Nat:=(74272433,3702028)
private def rt76:Nat×Nat:=(100049887,2716478)
private def rt77:Nat×Nat:=(87193699,3131794)
private def rt78:Nat×Nat:=(84090248,3257055)
private def rt79:Nat×Nat:=(78904127,3478683)
private def rt80:Nat×Nat:=(112971090,2388190)
private def rt81:Nat×Nat:=(166454024,1576128)
private def rt82:Nat×Nat:=(134439934,1987485)
private def rt83:Nat×Nat:=(77323276,3553718)
private def rt84:Nat×Nat:=(78008423,3521197)
private def rt85:Nat×Nat:=(167462783,1564601)
private def rt86:Nat×Nat:=(137372545,1943296)
private def rt87:Nat×Nat:=(134187230,1991293)
private def rt88:Nat×Nat:=(157256942,1681221)
private def rt89:Nat×Nat:=(140985747,1888851)
private def rt90:Nat×Nat:=(73040721,3769307)
private def rt91:Nat×Nat:=(90246791,3025983)
private def rt92:Nat×Nat:=(98097379,2773113)
private def rt93:Nat×Nat:=(134233490,1990596)
private def rt94:Nat×Nat:=(93976156,2896734)
private def rt95:Nat×Nat:=(98564769,2759556)
private def rt96:Nat×Nat:=(78518360,3496993)
private def rt97:Nat×Nat:=(79068428,3470884)
private def rt98:Nat×Nat:=(69691280,3953549)
private def rt99:Nat×Nat:=(91084913,2996936)
private def rt100:Nat×Nat:=(50105167,5552780)
private def rt101:Nat×Nat:=(65287711,4230037)
private def rt102:Nat×Nat:=(65390488,4222797)
private def rt103:Nat×Nat:=(90926529,3002425)
private def rt104:Nat×Nat:=(97175202,2799862)
private def rt105:Nat×Nat:=(60315086,4592846)
private def rt106:Nat×Nat:=(75377932,3646054)
private def rt107:Nat×Nat:=(174171536,1499604)
private def rt108:Nat×Nat:=(131725357,2028389)
private def rt109:Nat×Nat:=(136775965,1952285)
private def rt110:Nat×Nat:=(143780979,1846731)
private def rt111:Nat×Nat:=(81142838,3377339)
private def rt112:Nat×Nat:=(74763103,3675237)
private def rt113:Nat×Nat:=(74448482,3692412)
private def rt114:Nat×Nat:=(69263860,3980170)
private def rt115:Nat×Nat:=(73497262,3744370)
private def rt116:Nat×Nat:=(74763102,3675237)
private def rt117:Nat×Nat:=(74272439,3702028)
private def rt118:Nat×Nat:=(65362358,4224779)
private def rt119:Nat×Nat:=(61096420,4531036)
private def rt120:Nat×Nat:=(68181920,4047555)
private def rt121:Nat×Nat:=(70225390,3923088)
private def rt122:Nat×Nat:=(71770666,3838681)
private def rt123:Nat×Nat:=(56692851,4894820)
private def rt124:Nat×Nat:=(63778351,4336363)
private def rt125:Nat×Nat:=(65821821,4194548)
private def rt126:Nat×Nat:=(69610023,3958610)
private def rt127:Nat×Nat:=(66328449,4162994)
private def rt128:Nat×Nat:=(49505743,5623985)
private def rt129:Nat×Nat:=(81182734,3375711)
private def rt130:Nat×Nat:=(141832325,1876094)
private def rt131:Nat×Nat:=(142133963,1871549)
private def rt132:Nat×Nat:=(119446293,2253556)
private def rt133:Nat×Nat:=(133409830,2003007)
private def rt134:Nat×Nat:=(137928371,1934920)
private def rt135:Nat×Nat:=(115625340,2326965)
private def rt136:Nat×Nat:=(79074942,3470575)
private def rt137:Nat×Nat:=(127263974,2103362)
private def rt138:Nat×Nat:=(78512660,3497264)
private def rt139:Nat×Nat:=(109289762,2476020)
private def rt140:Nat×Nat:=(98097381,2773113)
private def rt141:Nat×Nat:=(161159753,1636625)
private def rt142:Nat×Nat:=(161415772,1633699)
private def rt143:Nat×Nat:=(67042661,4118511)
private def rt144:Nat×Nat:=(61088545,4531659)
private def rt145:Nat×Nat:=(142984731,1858729)
private def rt146:Nat×Nat:=(92908625,2933732)
private def rt147:Nat×Nat:=(88182378,3097530)
private def rt148:Nat×Nat:=(89311458,3058399)
private def rt149:Nat×Nat:=(75338257,3647937)
private def rt150:Nat×Nat:=(75765607,3627653)
private def rt151:Nat×Nat:=(119797726,2246804)
private def rt152:Nat×Nat:=(117508703,2290781)
private def rt153:Nat×Nat:=(82727394,3312673)
private def rt154:Nat×Nat:=(55293268,5018850)
private def rt155:Nat×Nat:=(66434366,4156397)
private def rt156:Nat×Nat:=(84686461,3232724)
private def rt157:Nat×Nat:=(181861524,1435873)
private def rt158:Nat×Nat:=(109834992,2463011)
private def rt159:Nat×Nat:=(80830979,3390066)
private def rt160:Nat×Nat:=(56224555,4936159)
private def rt161:Nat×Nat:=(64645855,4275252)
private def rt162:Nat×Nat:=(61335923,4512089)
private def rt163:Nat×Nat:=(66539250,4149865)
private def rt164:Nat×Nat:=(67988344,4059612)
private def rt165:Nat×Nat:=(67534021,4087908)
private def rt166:Nat×Nat:=(69648418,3956218)
private def rt167:Nat×Nat:=(69618045,3958110)
private def rt168:Nat×Nat:=(85071157,3217024)
private def rt169:Nat×Nat:=(97494410,2790603)
private def rt170:Nat×Nat:=(83800078,3268897)
private def rt171:Nat×Nat:=(85235339,3210324)
private def rt172:Nat×Nat:=(81667550,3355925)
private def rt173:Nat×Nat:=(86166133,3172338)
private def rt174:Nat×Nat:=(84141488,3254964)
private def rt175:Nat×Nat:=(65082986,4244459)
private def rt176:Nat×Nat:=(73509636,3743694)
private def rt177:Nat×Nat:=(81947745,3344491)
private def rt178:Nat×Nat:=(80065622,3423552)
private def rt179:Nat×Nat:=(81982513,3343072)
private def rt180:Nat×Nat:=(82560537,3319483)
private def rt181:Nat×Nat:=(83178417,3294267)
private def rt182:Nat×Nat:=(85955665,3180927)
private def rt183:Nat×Nat:=(83643481,3275288)
private def rt184:Nat×Nat:=(77733846,3534230)
private def rt185:Nat×Nat:=(76153978,3609219)
private def rt186:Nat×Nat:=(120025119,2242436)
private def rt187:Nat×Nat:=(168336106,1554622)
private def rt188:Nat×Nat:=(117056486,2299469)
private def rt189:Nat×Nat:=(47364169,5884156)
private def rt190:Nat×Nat:=(77670841,3537221)
private def rt191:Nat×Nat:=(59178207,4682783)
private def rt192:Nat×Nat:=(84644836,3234422)
private def rt193:Nat×Nat:=(83060767,3299068)
private def rt194:Nat×Nat:=(90404994,3020500)
private def rt195:Nat×Nat:=(77551828,3542870)
private def rt196:Nat×Nat:=(73387100,3750387)
private def rt197:Nat×Nat:=(114311831,2356202)
private def rt198:Nat×Nat:=(89025845,3068298)
private def rt199:Nat×Nat:=(75050014,3661619)
private def rt200:Nat×Nat:=(71781496,3838089)
private def rt201:Nat×Nat:=(82344243,3328310)
private def rt202:Nat×Nat:=(89569641,3049451)
private def rt203:Nat×Nat:=(78337271,3505588)
private def rt204:Nat×Nat:=(77197275,3559699)
private def rt205:Nat×Nat:=(73020183,3770429)
private def rt206:Nat×Nat:=(78281478,3508237)
private def rt207:Nat×Nat:=(75913564,3620630)
private def rt208:Nat×Nat:=(120342089,2236346)
private def rt209:Nat×Nat:=(66749026,4136799)
private def rt210:Nat×Nat:=(67367097,4098304)
private def rt211:Nat×Nat:=(87923244,3106511)
private def rt212:Nat×Nat:=(85555330,3197265)
private def rt213:Nat×Nat:=(165706567,1584669)
private def rt214:Nat×Nat:=(70200645,3924440)
private def rt215:Nat×Nat:=(78653785,3490565)
private def rt216:Nat×Nat:=(74079527,3712565)
private def rt217:Nat×Nat:=(70885792,3887015)
private def rt218:Nat×Nat:=(78387705,3503195)
private def rt219:Nat×Nat:=(80431176,3406382)
private def rt220:Nat×Nat:=(95313699,2853858)
private def rt221:Nat×Nat:=(79162883,3466401)
private def rt222:Nat×Nat:=(82444549,3324216)
private def rt223:Nat×Nat:=(79338932,3458045)
private def rt224:Nat×Nat:=(89873930,3038905)
private def rt225:Nat×Nat:=(77549751,3542968)
private def rt226:Nat×Nat:=(73353290,3752234)
private def rt227:Nat×Nat:=(78614585,3492426)
private def rt228:Nat×Nat:=(60958789,4541924)
private def rt229:Nat×Nat:=(111832397,2415357)
private def rt230:Nat×Nat:=(99236670,2740066)
private def rt231:Nat×Nat:=(94271945,2886483)
private def rt232:Nat×Nat:=(81656912,3356360)
private def rt233:Nat×Nat:=(89088134,3066139)
private def rt234:Nat×Nat:=(112827763,2391610)
private def rt235:Nat×Nat:=(134224847,1990726)
private def rt236:Nat×Nat:=(98557303,2759772)
private def rt237:Nat×Nat:=(140449490,1896931)
private def rt238:Nat×Nat:=(95806641,2839559)
private def rt239:Nat×Nat:=(202101425,1268133)
private def rt240:Nat×Nat:=(90821068,3006080)
private def rt241:Nat×Nat:=(86912517,3141878)
private def rt242:Nat×Nat:=(182917418,1427122)
private def rt243:Nat×Nat:=(84836776,3226589)
private def rt244:Nat×Nat:=(122245371,2199780)
private def rt245:Nat×Nat:=(90140497,3029667)
private def rt246:Nat×Nat:=(120025088,2242436)
private def rt247:Nat×Nat:=(159428572,1656407)
private def rt248:Nat×Nat:=(97175181,2799863)
private def rt249:Nat×Nat:=(131915894,2025518)
private def rt250:Nat×Nat:=(91615183,2978559)
private def rt251:Nat×Nat:=(97718119,2784114)
private def rt252:Nat×Nat:=(88329557,3092429)
private def rt253:Nat×Nat:=(89916943,3037415)
private def rt254:Nat×Nat:=(133542007,2001015)
private def rt255:Nat×Nat:=(137910648,1935187)
private def rt256:Nat×Nat:=(116819156,2304029)
private def rt257:Nat×Nat:=(134841190,1981439)
private def rt258:Nat×Nat:=(138799464,1921794)
private def rt259:Nat×Nat:=(167150669,1568168)
private def rt260:Nat×Nat:=(161196553,1636204)
private def rt261:Nat×Nat:=(177126594,1475114)
private def rt262:Nat×Nat:=(128588155,2077922)
private def rt263:Nat×Nat:=(93066219,2928270)
private def rt264:Nat×Nat:=(97705948,2784467)
private def rt265:Nat×Nat:=(90908757,3003041)
private def rt266:Nat×Nat:=(91215251,2992419)
private def rt267:Nat×Nat:=(88522918,3085728)
private def rt268:Nat×Nat:=(98097389,2773113)
private def rt269:Nat×Nat:=(93020958,2929839)
private def rt270:Nat×Nat:=(98191164,2770393)
private def rt271:Nat×Nat:=(90447334,3019033)
private def rt272:Nat×Nat:=(91839565,2970782)
private def rt273:Nat×Nat:=(98097370,2773113)
private def rt274:Nat×Nat:=(134275305,1989966)
private def rt275:Nat×Nat:=(92887467,2934465)
private def rt276:Nat×Nat:=(98570741,2759382)
private def rt277:Nat×Nat:=(81661031,3356191)
private def rt278:Nat×Nat:=(131836241,2026718)
private def rt279:Nat×Nat:=(97659879,2785803)
private def rt280:Nat×Nat:=(104507097,2590125)
private def rt281:Nat×Nat:=(89937547,3036701)
private def rt282:Nat×Nat:=(162034662,1626627)
private def rt283:Nat×Nat:=(141887898,1875257)
private def rt284:Nat×Nat:=(128282213,2083800)
private def rt285:Nat×Nat:=(94591906,2875394)
private def rt286:Nat×Nat:=(81636706,3357184)
private def rt287:Nat×Nat:=(67725881,4075958)
private def rt288:Nat×Nat:=(186541969,1397083)
private def rt289:Nat×Nat:=(179871697,1452364)
private def rt290:Nat×Nat:=(155422405,1702184)
private def rt291:Nat×Nat:=(159307787,1657787)
private def rt292:Nat×Nat:=(116378380,2312497)
private def rt293:Nat×Nat:=(162773832,1618181)
private def rt294:Nat×Nat:=(143934065,1844425)
private def rt295:Nat×Nat:=(63553244,4352221)
private def rt296:Nat×Nat:=(73885389,3723169)
private def rt297:Nat×Nat:=(83469658,3282381)
private def rt298:Nat×Nat:=(135210784,1975870)
private def rt299:Nat×Nat:=(133606597,2000042)
private def rt300:Nat×Nat:=(138062986,1932892)
private def rt301:Nat×Nat:=(116068403,2318453)
private def rt302:Nat×Nat:=(142681042,1863305)
private def rt303:Nat×Nat:=(121181161,2220226)
private def rt304:Nat×Nat:=(89355776,3056863)
private def rt305:Nat×Nat:=(122094569,2202677)
private def rt306:Nat×Nat:=(64475597,4287246)
private def rt307:Nat×Nat:=(110314467,2451572)
private def rt308:Nat×Nat:=(79900667,3431382)
private def rt309:Nat×Nat:=(84349284,3246484)
private def rt310:Nat×Nat:=(139102917,1917222)
private def rt311:Nat×Nat:=(129145214,2067267)
private def rt312:Nat×Nat:=(135474251,1971900)
private def rt313:Nat×Nat:=(128035088,2088548)
private def rt314:Nat×Nat:=(134714776,1983344)
private def rt315:Nat×Nat:=(127755701,2093915)
private def rt316:Nat×Nat:=(118927711,2263519)
private def rt317:Nat×Nat:=(74551587,3686780)
private def rt318:Nat×Nat:=(64813272,4263459)
private def rt319:Nat×Nat:=(80783278,3392013)
private def rt320:Nat×Nat:=(129282877,2065193)
private def rt321:Nat×Nat:=(135568431,1970480)
private def rt322:Nat×Nat:=(100123730,2714336)
private def rt323:Nat×Nat:=(121647559,2211265)
private def rt324:Nat×Nat:=(113241645,2381735)
private def rt325:Nat×Nat:=(119028952,2261574)
private def rt326:Nat×Nat:=(112727871,2393993)
private def rt327:Nat×Nat:=(178843364,1460886)
private def rt328:Nat×Nat:=(237649808,1065093)
private def rt329:Nat×Nat:=(155422436,1702184)
private def rt330:Nat×Nat:=(69940493,3938650)
private def rt331:Nat×Nat:=(184802707,1411498)
private def rt332:Nat×Nat:=(136268633,1959930)
private def rt333:Nat×Nat:=(198713126,1296214)
private def rt334:Nat×Nat:=(98129909,2772169)
private def rt335:Nat×Nat:=(237649746,1065093)
private def rt336:Nat×Nat:=(88203298,3096805)
private def rt337:Nat×Nat:=(201508551,1273047)
private def rt338:Nat×Nat:=(110986906,2435529)
private def rt339:Nat×Nat:=(113341149,2379361)
private def rt340:Nat×Nat:=(98051232,2774451)
private def rt341:Nat×Nat:=(92097116,2961856)
private def rt342:Nat×Nat:=(195062518,1326469)
private def rt343:Nat×Nat:=(106218613,2549292)
private def rt344:Nat×Nat:=(106962738,2531538)
private def rt345:Nat×Nat:=(127184540,2104888)
private def rt346:Nat×Nat:=(106283905,2547734)
private def rt347:Nat×Nat:=(99227077,2740344)
private def rt348:Nat×Nat:=(110320655,2451424)
private def rt349:Nat×Nat:=(113410146,2377715)
private def rt350:Nat×Nat:=(112932355,2389114)
private def rt351:Nat×Nat:=(116949452,2301526)
private def rt352:Nat×Nat:=(116884695,2302770)
private def rt353:Nat×Nat:=(107007885,2530461)
private def rt354:Nat×Nat:=(121370086,2216596)
private def rt355:Nat×Nat:=(138844982,1921108)
private def rt356:Nat×Nat:=(139432723,1912252)
private def rt357:Nat×Nat:=(139652221,1908945)
private def rt358:Nat×Nat:=(143293598,1854075)
private def rt359:Nat×Nat:=(154116511,1717107)
private def rt360:Nat×Nat:=(128592742,2077834)
private def rt361:Nat×Nat:=(160706974,1641799)
private def rt362:Nat×Nat:=(102725322,2638873)
private def rt363:Nat×Nat:=(125631775,2134720)
private def rt364:Nat×Nat:=(119346527,2255473)
private def rt365:Nat×Nat:=(81573750,3359753)
private def rt366:Nat×Nat:=(142837846,1860943)
private def rt367:Nat×Nat:=(77137618,3562530)
private def rt368:Nat×Nat:=(92680137,2941651)
private def rt369:Nat×Nat:=(115463726,2330070)
private def rt370:Nat×Nat:=(91223770,2992124)
private def rt371:Nat×Nat:=(119580770,2250973)
private def rt372:Nat×Nat:=(117817969,2284840)
private def rt373:Nat×Nat:=(87968412,3104945)
private def rt374:Nat×Nat:=(91592962,2979329)
private def rt375:Nat×Nat:=(141629557,1879150)
private def rt376:Nat×Nat:=(80282924,3413238)
private def rt377:Nat×Nat:=(83186882,3293921)
private def rt378:Nat×Nat:=(81607025,3358395)
private def rt379:Nat×Nat:=(80285455,3413118)
private def rt380:Nat×Nat:=(87030879,3137437)
private def rt381:Nat×Nat:=(102525592,2644666)
private def rt382:Nat×Nat:=(79156133,3466721)
private def rt383:Nat×Nat:=(75955692,3618630)
private def rt384:Nat×Nat:=(76569673,3589488)
private def rt385:Nat×Nat:=(85435051,3202174)
private def rt386:Nat×Nat:=(134033703,1993606)
private def rt387:Nat×Nat:=(214942524,1193403)
private def rt388:Nat×Nat:=(165580346,1586112)
private def rt389:Nat×Nat:=(132365758,2018739)
private def rt390:Nat×Nat:=(137214085,1945683)
private def rt391:Nat×Nat:=(137660088,1938963)
private def rt392:Nat×Nat:=(133199236,2006180)
private def rt393:Nat×Nat:=(137784297,1937091)
private def rt394:Nat×Nat:=(133171159,2006603)
private def rt395:Nat×Nat:=(137765088,1937381)
private def rt396:Nat×Nat:=(133142315,2007038)
private def rt397:Nat×Nat:=(137745354,1937678)
private def rt398:Nat×Nat:=(69794057,3947148)
private def rt399:Nat×Nat:=(133407226,2003046)
private def rt400:Nat×Nat:=(137926590,1934947)
private def rt401:Nat×Nat:=(133403421,2003103)
private def rt402:Nat×Nat:=(137923986,1934986)
private def rt403:Nat×Nat:=(135990678,1964118)
private def rt404:Nat×Nat:=(67884384,4066086)
private def rt405:Nat×Nat:=(87713335,3113785)
private def rt406:Nat×Nat:=(194331602,1332526)
private def rt407:Nat×Nat:=(143294990,1854054)
private def rt408:Nat×Nat:=(73762507,3729881)
private def rt409:Nat×Nat:=(67790902,4071909)
private def rt410:Nat×Nat:=(67876382,4066585)
private def rt411:Nat×Nat:=(73776562,3729114)
private def rt412:Nat×Nat:=(82373364,3327121)
private def rt413:Nat×Nat:=(69073434,3992030)
private def rt414:Nat×Nat:=(71214114,3869081)
private def rt415:Nat×Nat:=(70986468,3881516)
private def rt416:Nat×Nat:=(67372194,4097987)
private def rt417:Nat×Nat:=(134029156,1993675)
private def rt418:Nat×Nat:=(138243923,1930165)
private def rt419:Nat×Nat:=(84599473,3236274)
private def rt420:Nat×Nat:=(135284748,1974755)
private def rt421:Nat×Nat:=(219745677,1166262)
private def rt422:Nat×Nat:=(84682299,3232894)
private def rt423:Nat×Nat:=(78946099,3476690)
private def rt424:Nat×Nat:=(84220797,3251727)
private def rt425:Nat×Nat:=(89874009,3038903)
private def rt426:Nat×Nat:=(106675153,2538399)
private def rt427:Nat×Nat:=(86288510,3167344)
private def rt428:Nat×Nat:=(194919124,1327657)
private def rt429:Nat×Nat:=(96843551,2809482)
private def rt430:Nat×Nat:=(82602766,3317759)
private def rt431:Nat×Nat:=(77018586,3568180)
private def rt432:Nat×Nat:=(82408714,3325678)
private def rt433:Nat×Nat:=(82663393,3315285)
private def rt434:Nat×Nat:=(87950943,3105551)
private def rt435:Nat×Nat:=(101046925,2687557)
private def rt436:Nat×Nat:=(84536642,3238838)
private def rt437:Nat×Nat:=(87128462,3134055)
private def rt438:Nat×Nat:=(82504465,3321771)
private def rt439:Nat×Nat:=(82556830,3319634)
private def rt440:Nat×Nat:=(88480472,3087199)
private def rt441:Nat×Nat:=(101931260,2661906)
private def rt442:Nat×Nat:=(84435828,3242952)
private def rt443:Nat×Nat:=(86993463,3138734)
private def rt444:Nat×Nat:=(82513132,3321417)
private def rt445:Nat×Nat:=(77554639,3542736)
private def rt446:Nat×Nat:=(74789508,3673984)
private def rt447:Nat×Nat:=(79136390,3467658)
private def rt448:Nat×Nat:=(80346969,3410198)
private def rt449:Nat×Nat:=(80183702,3417947)
private def rt450:Nat×Nat:=(79967426,3428213)
private def rt451:Nat×Nat:=(80255577,3414536)
private def rt452:Nat×Nat:=(81733803,3353222)
private def rt453:Nat×Nat:=(85182442,3212483)
private def rt454:Nat×Nat:=(95038245,2861848)
private def rt455:Nat×Nat:=(80936670,3385753)
private def rt456:Nat×Nat:=(84038893,3259151)
private def rt457:Nat×Nat:=(83396845,3285353)
private def rt458:Nat×Nat:=(80060235,3423808)
private def rt459:Nat×Nat:=(81708429,3354257)
private def rt460:Nat×Nat:=(84596783,3236383)
private def rt461:Nat×Nat:=(90555453,3015286)
private def rt462:Nat×Nat:=(107243966,2524829)
private def rt463:Nat×Nat:=(86615154,3154014)
private def rt464:Nat×Nat:=(92533525,2946732)
private def rt465:Nat×Nat:=(76426648,3596276)
private def rt466:Nat×Nat:=(79115865,3468632)
private def rt467:Nat×Nat:=(79654630,3443060)
private def rt468:Nat×Nat:=(79012217,3473552)
private def rt469:Nat×Nat:=(79664182,3442606)
private def rt470:Nat×Nat:=(103851265,2606213)
private def rt471:Nat×Nat:=(94167109,2890116)
private def rt472:Nat×Nat:=(101306339,2680032)
private def rt473:Nat×Nat:=(82726673,3312703)
private def rt474:Nat×Nat:=(114718614,2346497)
private def rt475:Nat×Nat:=(82727399,3312673)
private def rt476:Nat×Nat:=(74189433,3706562)
private def rt477:Nat×Nat:=(70879501,3887359)
private def rt478:Nat×Nat:=(76082828,3612596)
private def rt479:Nat×Nat:=(77531922,3543815)
private def rt480:Nat×Nat:=(77336487,3553091)
private def rt481:Nat×Nat:=(77077599,3565379)
private def rt482:Nat×Nat:=(77422523,3549007)
private def rt483:Nat×Nat:=(79191996,3465019)
private def rt484:Nat×Nat:=(83320081,3288486)
private def rt485:Nat×Nat:=(78735832,3486671)
private def rt486:Nat×Nat:=(81343556,3369148)
private def rt487:Nat×Nat:=(80560988,3401084)
private def rt488:Nat×Nat:=(77201794,3559484)
private def rt489:Nat×Nat:=(79161623,3466461)
private def rt490:Nat×Nat:=(148827737,1777540)
private def rt491:Nat×Nat:=(141714569,1877869)
private def rt492:Nat×Nat:=(81593773,3358936)
private def rt493:Nat×Nat:=(199194818,1292222)
private def rt494:Nat×Nat:=(74719239,3677622)
private def rt495:Nat×Nat:=(69606137,3958852)
private def rt496:Nat×Nat:=(67889520,4065767)
private def rt497:Nat×Nat:=(74819968,3672538)
private def rt498:Nat×Nat:=(74836944,3671732)
private def rt499:Nat×Nat:=(81577360,3359606)
private def rt500:Nat×Nat:=(97071788,2802862)
private def rt501:Nat×Nat:=(76828852,3577186)
private def rt502:Nat×Nat:=(79884307,3432158)
private def rt503:Nat×Nat:=(67644853,4081005)
private def rt504:Nat×Nat:=(70486492,3908826)
private def rt505:Nat×Nat:=(73776524,3729116)
private def rt506:Nat×Nat:=(82516020,3321299)
private def rt507:Nat×Nat:=(68618083,4020390)
private def rt508:Nat×Nat:=(69885016,3941680)
private def rt509:Nat×Nat:=(71060274,3877484)
private def rt510:Nat×Nat:=(67403088,4096063)
private def rt511:Nat×Nat:=(69202041,3984020)
private def rt512:Nat×Nat:=(69437992,3969324)
private def rt513:Nat×Nat:=(36577389,7658193)
private def rt514:Nat×Nat:=(167369760,1565664)
private def rt515:Nat×Nat:=(76399343,3597573)
private def rt516:Nat×Nat:=(79108847,3468966)
private def rt517:Nat×Nat:=(78600962,3493072)
private def rt518:Nat×Nat:=(187292045,1390867)
private def rt519:Nat×Nat:=(156203735,1693256)
private def rt520:Nat×Nat:=(102379630,2648900)
private def rt521:Nat×Nat:=(214716729,1194679)
private def rt522:Nat×Nat:=(204402989,1252958)
private def rt523:Nat×Nat:=(117193001,2296847)
private def rt524:Nat×Nat:=(95369419,2852241)
private def rt525:Nat×Nat:=(82985511,3302139)
private def rt526:Nat×Nat:=(154936422,1707738)
private def rt527:Nat×Nat:=(78806337,3483324)
private def rt528:Nat×Nat:=(84067632,3257978)
private def rt529:Nat×Nat:=(82049963,3340319)
private def rt530:Nat×Nat:=(85073549,3216927)
private def rt531:Nat×Nat:=(79806169,3435867)
private def rt532:Nat×Nat:=(81699718,3354613)
private def rt533:Nat×Nat:=(87936721,3106044)
private def rt534:Nat×Nat:=(99853001,2722188)
private def rt535:Nat×Nat:=(76352520,3599795)
private def rt536:Nat×Nat:=(79622650,3444578)
private def rt537:Nat×Nat:=(74204275,3705751)
private def rt538:Nat×Nat:=(63803673,4334579)
private def rt539:Nat×Nat:=(59626395,4647327)
private def rt540:Nat×Nat:=(67128308,4113177)
private def rt541:Nat×Nat:=(69171779,3985905)
private def rt542:Nat×Nat:=(67903486,4064897)
private def rt543:Nat×Nat:=(72372975,3805781)
private def rt544:Nat×Nat:=(80404011,3407490)
private def rt545:Nat×Nat:=(72344052,3807361)
private def rt546:Nat×Nat:=(69544617,3962683)
private def rt547:Nat×Nat:=(112441523,2400825)
private def rt548:Nat×Nat:=(72703240,3787741)
private def rt549:Nat×Nat:=(81524026,3361783)
private def rt550:Nat×Nat:=(69059549,3992894)
private def rt551:Nat×Nat:=(72079356,3821820)
private def rt552:Nat×Nat:=(73535857,3742262)
private def rt553:Nat×Nat:=(68876981,4004265)
private def rt554:Nat×Nat:=(60967165,4541261)
private def rt555:Nat×Nat:=(155422367,1702185)
private def rt556:Nat×Nat:=(69882668,3941808)
private def rt557:Nat×Nat:=(78599142,3493159)
private def rt558:Nat×Nat:=(64655980,4274539)
private def rt559:Nat×Nat:=(69146663,3987469)
private def rt560:Nat×Nat:=(64483797,4286668)
private def rt561:Nat×Nat:=(237007164,1068724)
private def rt562:Nat×Nat:=(190203921,1366735)
private def rt563:Nat×Nat:=(114579964,2349805)
private def rt564:Nat×Nat:=(91996289,2965351)
private def rt565:Nat×Nat:=(85790698,3187660)
private def rt566:Nat×Nat:=(85006313,3219671)
private def rt567:Nat×Nat:=(94598761,2875157)
private def rt568:Nat×Nat:=(83589382,3277495)
private def rt569:Nat×Nat:=(82486781,3322493)
private def rt570:Nat×Nat:=(84274529,3249535)
private def rt571:Nat×Nat:=(79070370,3470792)
private def rt572:Nat×Nat:=(77522087,3544281)
private def rt573:Nat×Nat:=(83171928,3294532)
private def rt574:Nat×Nat:=(90512807,3016764)
private def rt575:Nat×Nat:=(77784026,3531848)
private def rt576:Nat×Nat:=(81451910,3364726)
private def rt577:Nat×Nat:=(76143118,3609734)
private def rt578:Nat×Nat:=(75058510,3661215)
private def rt579:Nat×Nat:=(83060738,3299069)
private def rt580:Nat×Nat:=(90404975,3020501)
private def rt581:Nat×Nat:=(79123722,3468259)
private def rt582:Nat×Nat:=(78166742,3513683)
private def rt583:Nat×Nat:=(76615190,3587327)
private def rt584:Nat×Nat:=(92094520,2961946)
private def rt585:Nat×Nat:=(74338101,3698441)
private def rt586:Nat×Nat:=(80523921,3402597)
private def rt587:Nat×Nat:=(69067003,3992430)
private def rt588:Nat×Nat:=(71524895,3852106)
private def rt589:Nat×Nat:=(73546237,3741695)
private def rt590:Nat×Nat:=(68882661,4003911)
private def rt591:Nat×Nat:=(69934532,3938975)
private def rt592:Nat×Nat:=(78662979,3490129)
private def rt593:Nat×Nat:=(64663434,4274014)
private def rt594:Nat×Nat:=(69157051,3986822)
private def rt595:Nat×Nat:=(64489481,4286268)
private def rt596:Nat×Nat:=(74371611,3696611)
private def rt597:Nat×Nat:=(76246671,3604819)
private def rt598:Nat×Nat:=(73828051,3726301)
private def rt599:Nat×Nat:=(81802156,3350432)
private def rt600:Nat×Nat:=(69034815,3994435)
private def rt601:Nat×Nat:=(72103221,3820516)
private def rt602:Nat×Nat:=(73569931,3740400)
private def rt603:Nat×Nat:=(68895580,4003107)
private def rt604:Nat×Nat:=(69838621,3944372)
private def rt605:Nat×Nat:=(78532305,3496331)
private def rt606:Nat×Nat:=(64860641,4260122)
private def rt607:Nat×Nat:=(67972687,4060587)
private def rt608:Nat×Nat:=(69135789,3988146)
private def rt609:Nat×Nat:=(64477846,4287088)
private def rt610:Nat×Nat:=(70093984,3930266)
private def rt611:Nat×Nat:=(188663738,1379499)
private def rt612:Nat×Nat:=(132999052,2009197)
private def rt613:Nat×Nat:=(137647343,1939155)
private def rt614:Nat×Nat:=(132649565,2014463)
private def rt615:Nat×Nat:=(137408248,1942758)
private def rt616:Nat×Nat:=(133891355,1995751)
private def rt617:Nat×Nat:=(138257799,1929956)
private def rt618:Nat×Nat:=(111912539,2413445)
private def rt619:Nat×Nat:=(133955781,1994780)
private def rt620:Nat×Nat:=(138301875,1929292)
private def rt621:Nat×Nat:=(134392307,1988203)
private def rt622:Nat×Nat:=(138600517,1924792)
private def rt623:Nat×Nat:=(147566075,1791957)
private def rt624:Nat×Nat:=(92734872,2939754)
private def rt625:Nat×Nat:=(119392245,2254595)
private def rt626:Nat×Nat:=(133948749,1994886)
private def rt627:Nat×Nat:=(138297064,1929365)
private def rt628:Nat×Nat:=(105176274,2574160)
private def rt629:Nat×Nat:=(115561720,2328187)
private def rt630:Nat×Nat:=(184298733,1415674)
private def rt631:Nat×Nat:=(135897016,1965529)
private def rt632:Nat×Nat:=(141723185,1877739)
private def rt633:Nat×Nat:=(142703703,1862964)
private def rt634:Nat×Nat:=(191822169,1353323)
private def rt635:Nat×Nat:=(87561149,3119060)
private def rt636:Nat×Nat:=(72762645,3784497)
private def rt637:Nat×Nat:=(141236036,1885079)
private def rt638:Nat×Nat:=(142370428,1867986)
private def rt639:Nat×Nat:=(75763971,3627731)
private def rt640:Nat×Nat:=(119409786,2254258)
private def rt641:Nat×Nat:=(96245717,2826823)
private def rt642:Nat×Nat:=(180425211,1447777)
private def rt643:Nat×Nat:=(122210819,2200444)
private def rt644:Nat×Nat:=(98817550,2752223)
private def rt645:Nat×Nat:=(81979136,3343210)
private def rt646:Nat×Nat:=(142675291,1863392)
private def rt647:Nat×Nat:=(143355072,1853149)
private def rt648:Nat×Nat:=(230233301,1107001)
private def rt649:Nat×Nat:=(98611334,2758205)
private def rt650:Nat×Nat:=(97143099,2800793)
private def rt651:Nat×Nat:=(231570044,1099448)
private def rt652:Nat×Nat:=(118352636,2274568)
private def rt653:Nat×Nat:=(95581529,2846089)
private def rt654:Nat×Nat:=(190647696,1363057)
private def rt655:Nat×Nat:=(115653350,2326427)
private def rt656:Nat×Nat:=(133964880,1994643)
private def rt657:Nat×Nat:=(128010764,2089015)
private def rt658:Nat×Nat:=(89332773,3057660)
private def rt659:Nat×Nat:=(143865880,1845452)
private def rt660:Nat×Nat:=(97175171,2799863)
private def rt661:Nat×Nat:=(131953551,2024951)
private def rt662:Nat×Nat:=(97723872,2783947)
private def rt663:Nat×Nat:=(89339606,3057424)
private def rt664:Nat×Nat:=(107556234,2517378)
private def rt665:Nat×Nat:=(149401105,1770989)
private def rt666:Nat×Nat:=(95137976,2858955)
private def rt667:Nat×Nat:=(103495305,2616538)
private def rt668:Nat×Nat:=(88936030,3071410)
private def rt669:Nat×Nat:=(152119376,1739927)
private def rt670:Nat×Nat:=(123120095,2182975)
private def rt671:Nat×Nat:=(139741300,1907602)
private def rt672:Nat×Nat:=(75210042,3654023)
private def rt673:Nat×Nat:=(161168207,1636528)
private def rt674:Nat×Nat:=(75954166,3618703)
private def rt675:Nat×Nat:=(112145359,2407890)
private def rt676:Nat×Nat:=(135041378,1978422)
private def rt677:Nat×Nat:=(108481018,2495315)
private def rt678:Nat×Nat:=(112503184,2399353)
private def rt679:Nat×Nat:=(104893961,2580895)
private def rt680:Nat×Nat:=(114478229,2352232)
private def rt681:Nat×Nat:=(107934203,2508361)
private def rt682:Nat×Nat:=(147690865,1790531)
private def rt683:Nat×Nat:=(95383177,2851842)
private def rt684:Nat×Nat:=(104421964,2592156)
private def rt685:Nat×Nat:=(89445333,3053759)
private def rt686:Nat×Nat:=(151041960,1752239)
private def rt687:Nat×Nat:=(73995556,3717152)
private def rt688:Nat×Nat:=(89340155,3057405)
private def rt689:Nat×Nat:=(90391661,3020962)
private def rt690:Nat×Nat:=(105574536,2564658)
private def rt691:Nat×Nat:=(147387748,1793995)
private def rt692:Nat×Nat:=(93866877,2900522)
private def rt693:Nat×Nat:=(93645016,2908211)
private def rt694:Nat×Nat:=(176924507,1476789)
private def rt695:Nat×Nat:=(173455389,1505539)
private def rt696:Nat×Nat:=(42192205,6619902)
private def rt697:Nat×Nat:=(147589764,1791686)
private def rt698:Nat×Nat:=(228809788,1115045)
private def rt699:Nat×Nat:=(132780458,2012490)
private def rt700:Nat×Nat:=(137497796,1941408)
private def rt701:Nat×Nat:=(60146553,4606178)
private def rt702:Nat×Nat:=(177589664,1471276)
private def rt703:Nat×Nat:=(53089725,5234673)
private def rt704:Nat×Nat:=(165798418,1583620)
private def rt705:Nat×Nat:=(78491537,3498266)
private def rt706:Nat×Nat:=(64183303,4307837)
private def rt707:Nat×Nat:=(67272794,4104178)
private def rt708:Nat×Nat:=(188458006,1381204)
private def rt709:Nat×Nat:=(164808419,1594932)
private def rt710:Nat×Nat:=(66795003,4133936)
private def rt711:Nat×Nat:=(66304171,4164506)
private def rt712:Nat×Nat:=(133180946,2006456)
private def rt713:Nat×Nat:=(137771783,1937280)
private def rt714:Nat×Nat:=(70812100,3891040)
private def rt715:Nat×Nat:=(99988270,2718265)
private def rt716:Nat×Nat:=(124369318,2158975)
private def rt717:Nat×Nat:=(98263826,2768285)
private def rt718:Nat×Nat:=(102289659,2651510)
private def rt719:Nat×Nat:=(89412316,3054904)
private def rt720:Nat×Nat:=(70747343,3894578)
private def rt721:Nat×Nat:=(195302514,1324480)
private def rt722:Nat×Nat:=(79677264,3441986)
private def rt723:Nat×Nat:=(241747318,1041940)
private def rt724:Nat×Nat:=(73393759,3750023)
private def rt725:Nat×Nat:=(133017680,2008916)
private def rt726:Nat×Nat:=(82559105,3319541)
private def rt727:Nat×Nat:=(82778603,3310583)
private def rt728:Nat×Nat:=(104363744,2593545)
private def rt729:Nat×Nat:=(128456470,2080452)
private def rt730:Nat×Nat:=(97837472,2780652)
private def rt731:Nat×Nat:=(102252909,2652576)
private def rt732:Nat×Nat:=(89383266,3055910)
private def rt733:Nat×Nat:=(144641643,1833763)
private def rt734:Nat×Nat:=(122400480,2196800)
private def rt735:Nat×Nat:=(146028720,1812862)
private def rt736:Nat×Nat:=(136741810,1952800)
private def rt737:Nat×Nat:=(152166880,1739385)
private def rt738:Nat×Nat:=(90901607,3003289)
private def rt739:Nat×Nat:=(91206119,2992736)
private def rt740:Nat×Nat:=(99955570,2719213)
private def rt741:Nat×Nat:=(121974324,2204987)
private def rt742:Nat×Nat:=(88183312,3097497)
private def rt743:Nat×Nat:=(102285439,2651632)
private def rt744:Nat×Nat:=(89410010,3054984)
private def rt745:Nat×Nat:=(159979548,1650111)
private def rt746:Nat×Nat:=(162295625,1623645)
private def rt747:Nat×Nat:=(115089877,2337640)
private def rt748:Nat×Nat:=(116938393,2301738)
private def rt749:Nat×Nat:=(90586445,3014212)
private def rt750:Nat×Nat:=(117580813,2289396)
private def rt751:Nat×Nat:=(117182091,2297056)
private def rt752:Nat×Nat:=(167230813,1567252)
private def rt753:Nat×Nat:=(117237437,2295993)
private def rt754:Nat×Nat:=(118589603,2270015)
private def rt755:Nat×Nat:=(135599754,1970008)
private def rt756:Nat×Nat:=(139318424,1913974)
private def rt757:Nat×Nat:=(90809842,3006469)
private def rt758:Nat×Nat:=(135430293,1972562)
private def rt759:Nat×Nat:=(139202490,1915721)
private def rt760:Nat×Nat:=(93181175,2924286)
private def rt761:Nat×Nat:=(89565086,3049609)
private def rt762:Nat×Nat:=(104812839,2582831)
private def rt763:Nat×Nat:=(150128613,1762675)
private def rt764:Nat×Nat:=(95142090,2858835)
private def rt765:Nat×Nat:=(111800853,2416110)
private def rt766:Nat×Nat:=(183070444,1425854)
private def rt767:Nat×Nat:=(133526575,2001248)
private def rt768:Nat×Nat:=(137900091,1935346)
private def rt769:Nat×Nat:=(117100744,2298619)
private def rt770:Nat×Nat:=(89195697,3062411)
private def rt771:Nat×Nat:=(178536766,1463427)
private def rt772:Nat×Nat:=(181594600,1438085)
private def rt773:Nat×Nat:=(173993397,1501081)
private def rt774:Nat×Nat:=(183577665,1421650)
private def rt775:Nat×Nat:=(128454221,2080495)
private def rt776:Nat×Nat:=(135001519,1979023)
private def rt777:Nat×Nat:=(88568391,3084152)
private def rt778:Nat×Nat:=(128935907,2071241)
private def rt779:Nat×Nat:=(135331057,1974057)
private def rt780:Nat×Nat:=(129610581,2060255)
private def rt781:Nat×Nat:=(135792624,1967102)
private def rt782:Nat×Nat:=(89391685,3055619)
private def rt783:Nat×Nat:=(106484613,2542945)
private def rt784:Nat×Nat:=(103825799,2606952)
private def rt785:Nat×Nat:=(88877924,3073424)
private def rt786:Nat×Nat:=(179264141,1457399)
private def rt787:Nat×Nat:=(89047202,3067557)
private def rt788:Nat×Nat:=(108196408,2502105)
private def rt789:Nat×Nat:=(147622727,1791310)
private def rt790:Nat×Nat:=(95121392,2859436)
private def rt791:Nat×Nat:=(103389393,2619610)
private def rt792:Nat×Nat:=(88905942,3072453)
private def rt793:Nat×Nat:=(100479825,2704007)
private def rt794:Nat×Nat:=(117468895,2291546)
private def rt795:Nat×Nat:=(89979010,3035264)
private def rt796:Nat×Nat:=(90837791,3005501)
private def rt797:Nat×Nat:=(99912554,2720461)
private def rt798:Nat×Nat:=(90579192,3014463)
private def rt799:Nat×Nat:=(106650821,2538980)
private def rt800:Nat×Nat:=(151662808,1745145)
private def rt801:Nat×Nat:=(96023110,2833280)
private def rt802:Nat×Nat:=(111986043,2411691)
private def rt803:Nat×Nat:=(92536268,2946637)
private def rt804:Nat×Nat:=(141685221,1878311)
private def rt805:Nat×Nat:=(152826319,1731849)
private def rt806:Nat×Nat:=(169157918,1545231)
private def rt807:Nat×Nat:=(90459287,3018619)
private def rt808:Nat×Nat:=(91912436,2968257)
private def rt809:Nat×Nat:=(134192961,1991206)
private def rt810:Nat×Nat:=(171228730,1523993)
private def rt811:Nat×Nat:=(90179730,3028307)
private def rt812:Nat×Nat:=(91938199,2967364)
private def rt813:Nat×Nat:=(133805257,1997048)
private def rt814:Nat×Nat:=(135150317,1976781)
private def rt815:Nat×Nat:=(128229983,2084803)
private def rt816:Nat×Nat:=(146944209,1799067)
private def rt817:Nat×Nat:=(148043934,1786497)
private def rt818:Nat×Nat:=(148871673,1777038)
private def rt819:Nat×Nat:=(153360897,1725741)
private def rt820:Nat×Nat:=(146685908,1802959)
private def rt821:Nat×Nat:=(92751373,2939182)
private def rt822:Nat×Nat:=(81666870,3355953)
private def rt823:Nat×Nat:=(89086899,3066182)
private def rt824:Nat×Nat:=(105670746,2562363)
private def rt825:Nat×Nat:=(143876396,1845294)
private def rt826:Nat×Nat:=(94564296,2876351)
private def rt827:Nat×Nat:=(109306045,2475631)
private def rt828:Nat×Nat:=(81656837,3356363)
private def rt829:Nat×Nat:=(89088142,3066139)
private def rt830:Nat×Nat:=(134224794,1990727)
private def rt831:Nat×Nat:=(92728492,2939975)
private def rt832:Nat×Nat:=(97563010,2788613)
private def rt833:Nat×Nat:=(100807813,2694493)
private def rt834:Nat×Nat:=(122465160,2195558)
private def rt835:Nat×Nat:=(87094516,3135232)
private def rt836:Nat×Nat:=(92749012,2939263)
private def rt837:Nat×Nat:=(102395666,2648435)
private def rt838:Nat×Nat:=(162886341,1616895)
private def rt839:Nat×Nat:=(188517681,1380710)
private def rt840:Nat×Nat:=(179507546,1455382)
private def rt841:Nat×Nat:=(85030480,3218684)
private def rt842:Nat×Nat:=(89033984,3068016)
private def rt843:Nat×Nat:=(162361516,1622893)
private def rt844:Nat×Nat:=(157043555,1683660)
private def rt845:Nat×Nat:=(90576094,3014571)
private def rt846:Nat×Nat:=(121604984,2212083)
private def rt847:Nat×Nat:=(102318349,2650677)
private def rt848:Nat×Nat:=(89428016,3054360)
private def rt849:Nat×Nat:=(130670511,2044284)
private def rt850:Nat×Nat:=(128632916,2077062)
private def rt851:Nat×Nat:=(97851379,2780249)
private def rt852:Nat×Nat:=(102281580,2651744)
private def rt853:Nat×Nat:=(89398954,3055367)
private def rt854:Nat×Nat:=(107285024,2523849)
private def rt855:Nat×Nat:=(89306011,3058588)
private def rt856:Nat×Nat:=(81661245,3356183)
private def rt857:Nat×Nat:=(89351855,3056999)
private def rt858:Nat×Nat:=(107554960,2517409)
private def rt859:Nat×Nat:=(149399062,1771012)
private def rt860:Nat×Nat:=(94731184,2870754)
private def rt861:Nat×Nat:=(102982715,2631407)
private def rt862:Nat×Nat:=(88895969,3072799)
private def rt863:Nat×Nat:=(128319075,2083092)
private def rt864:Nat×Nat:=(134909061,1980416)
private def rt865:Nat×Nat:=(127904375,2091059)
private def rt866:Nat×Nat:=(134625350,1984691)
private def rt867:Nat×Nat:=(128556297,2078534)
private def rt868:Nat×Nat:=(135071353,1977971)
private def rt869:Nat×Nat:=(128737853,2075046)
private def rt870:Nat×Nat:=(135195562,1976099)
private def rt871:Nat×Nat:=(90381325,3021321)
private def rt872:Nat×Nat:=(128680932,2076140)
private def rt873:Nat×Nat:=(135156619,1976686)
private def rt874:Nat×Nat:=(100504334,2703296)
private def rt875:Nat×Nat:=(128945843,2071050)
private def rt876:Nat×Nat:=(100498852,2703455)
private def rt877:Nat×Nat:=(122368633,2197412)
private def rt878:Nat×Nat:=(128816753,2073530)
private def rt879:Nat×Nat:=(135249540,1975286)
private def rt880:Nat×Nat:=(89183352,3062839)
private def rt881:Nat×Nat:=(98361645,2765447)
private def rt882:Nat×Nat:=(102548364,2644006)
private def rt883:Nat×Nat:=(89520064,3051169)
private def rt884:Nat×Nat:=(89481950,3052490)
private def rt885:Nat×Nat:=(103097297,2628083)
private def rt886:Nat×Nat:=(125138083,2144205)
private def rt887:Nat×Nat:=(89541111,3050440)
private def rt888:Nat×Nat:=(98329789,2766372)
private def rt889:Nat×Nat:=(102383842,2648778)
private def rt890:Nat×Nat:=(89463726,3053122)
private def rt891:Nat×Nat:=(104162731,2598341)
private def rt892:Nat×Nat:=(128271729,2084001)
private def rt893:Nat×Nat:=(90482636,3017809)
private def rt894:Nat×Nat:=(99012701,2746563)
private def rt895:Nat×Nat:=(102222896,2653446)
private def rt896:Nat×Nat:=(89366842,3056480)
private def rt897:Nat×Nat:=(104947830,2579610)
private def rt898:Nat×Nat:=(243893898,1029810)
private def rt899:Nat×Nat:=(196332912,1315940)
private def rt900:Nat×Nat:=(142711385,1862848)
private def rt901:Nat×Nat:=(207318810,1236482)
private def rt902:Nat×Nat:=(91258367,2990925)
private def rt903:Nat×Nat:=(75882178,3622120)
private def rt904:Nat×Nat:=(79012179,3473554)
private def rt905:Nat×Nat:=(119529023,2251967)
private def rt906:Nat×Nat:=(216481810,1184705)
private def rt907:Nat×Nat:=(76136340,3610056)
private def rt908:Nat×Nat:=(52766464,5266335)
private def rt909:Nat×Nat:=(217590283,1178442)
private def rt910:Nat×Nat:=(210119298,1220657)
private def rt911:Nat×Nat:=(221814514,1154572)
private def rt912:Nat×Nat:=(109538003,2470097)
private def rt913:Nat×Nat:=(125516748,2136930)
private def rt914:Nat×Nat:=(174978671,1492915)
private def rt915:Nat×Nat:=(162773790,1618182)
private def rt916:Nat×Nat:=(45286579,6160416)
private def rt917:Nat×Nat:=(74263875,3702495)
private def rt918:Nat×Nat:=(99234830,2740119)
private def rt919:Nat×Nat:=(141629448,1879151)
private def rt920:Nat×Nat:=(69940439,3938653)
private def rt921:Nat×Nat:=(135666506,1969003)
private def rt922:Nat×Nat:=(89947480,3036356)
private def rt923:Nat×Nat:=(111466405,2424089)
private def rt924:Nat×Nat:=(156615496,1688551)
private def rt925:Nat×Nat:=(183619641,1421302)
private def rt926:Nat×Nat:=(188240362,1383008)
private def rt927:Nat×Nat:=(128503157,2079555)
private def rt928:Nat×Nat:=(119623517,2250151)
private def rt929:Nat×Nat:=(114861553,2343087)
private def rt930:Nat×Nat:=(117219984,2296328)
private def rt931:Nat×Nat:=(114628823,2348640)
private def rt932:Nat×Nat:=(168332224,1554666)
private def rt933:Nat×Nat:=(179922063,1451946)
private def rt934:Nat×Nat:=(152986980,1730013)
private def rt935:Nat×Nat:=(181563969,1438339)
private def rt936:Nat×Nat:=(108826297,2487077)
private def rt937:Nat×Nat:=(107555902,2517386)
private def rt938:Nat×Nat:=(168524285,1552472)
private def rt939:Nat×Nat:=(143934115,1844424)
private def rt940:Nat×Nat:=(135210831,1975869)
private def rt941:Nat×Nat:=(122245414,2199779)
private def rt942:Nat×Nat:=(90140528,3029666)
private def rt943:Nat×Nat:=(52976808,5245733)
private def rt944:Nat×Nat:=(197168497,1309015)
private def rt945:Nat×Nat:=(178261934,1465705)
private def rt946:Nat×Nat:=(79059653,3471301)
private def rt947:Nat×Nat:=(44733687,6238729)
private def rt948:Nat×Nat:=(71070640,3876918)
private def rt949:Nat×Nat:=(73357205,3752020)
private def rt950:Nat×Nat:=(42495699,6573218)
private def rt951:Nat×Nat:=(66067846,4179225)
private def rt952:Nat×Nat:=(69687208,3953802)
private def rt953:Nat×Nat:=(85083911,3216504)
private def rt954:Nat×Nat:=(83746509,3271083)
private def rt955:Nat×Nat:=(141679189,1878402)
private def rt956:Nat×Nat:=(211519404,1212746)
private def rt957:Nat×Nat:=(96552357,2817929)
private def rt958:Nat×Nat:=(50860250,5470834)
private def rt959:Nat×Nat:=(84661733,3233733)
private def rt960:Nat×Nat:=(87449529,3122928)
private def rt961:Nat×Nat:=(90862922,3004630)
private def rt962:Nat×Nat:=(150688436,1756278)
private def rt963:Nat×Nat:=(136401145,1957933)
private def rt964:Nat×Nat:=(139974832,1904083)
private def rt965:Nat×Nat:=(119207442,2258145)
private def rt966:Nat×Nat:=(85981293,3179882)
private def rt967:Nat×Nat:=(134417880,1987817)
private def rt968:Nat×Nat:=(138618013,1924528)
private def rt969:Nat×Nat:=(91226214,2992039)
private def rt970:Nat×Nat:=(243052032,1034567)
private def rt971:Nat×Nat:=(84470256,3241547)
private def rt972:Nat×Nat:=(203845564,1256108)
private def rt973:Nat×Nat:=(142574183,1864916)
private def rt974:Nat×Nat:=(143285901,1854191)
private def rt975:Nat×Nat:=(85476205,3200494)
private def rt976:Nat×Nat:=(120345912,2236273)
private def rt977:Nat×Nat:=(107322290,2522960)
private def rt978:Nat×Nat:=(83922553,3263899)
private def rt979:Nat×Nat:=(142978777,1858819)
private def rt980:Nat×Nat:=(143562697,1850020)
private def rt981:Nat×Nat:=(121256938,2218770)
private def rt982:Nat×Nat:=(166822651,1571916)
private def rt983:Nat×Nat:=(115822531,2323176)
private def rt984:Nat×Nat:=(96789533,2811049)
private def rt985:Nat×Nat:=(144988095,1828542)
private def rt986:Nat×Nat:=(144937341,1829307)
private def rt987:Nat×Nat:=(100781923,2695244)
private def rt988:Nat×Nat:=(123715995,2171526)
private def rt989:Nat×Nat:=(99391288,2735581)
private def rt990:Nat×Nat:=(82455110,3323785)
private def rt991:Nat×Nat:=(142749619,1862272)
private def rt992:Nat×Nat:=(143405923,1852383)
private def rt993:Nat×Nat:=(127777932,2093488)
private def rt994:Nat×Nat:=(100939602,2690670)
private def rt995:Nat×Nat:=(84088977,3257107)
private def rt996:Nat×Nat:=(143004765,1858428)
private def rt997:Nat×Nat:=(143580477,1849753)
private def rt998:Nat×Nat:=(87557493,3119186)
private def rt999:Nat×Nat:=(97346901,2794882)
private def rt1000:Nat×Nat:=(81082167,3379815)
private def rt1001:Nat×Nat:=(142535219,1865503)
private def rt1002:Nat×Nat:=(143259244,1854593)
private def rt1003:Nat×Nat:=(84426657,3243326)
private def rt1004:Nat×Nat:=(177612787,1471085)
private def rt1005:Nat×Nat:=(141639737,1878996)
private def rt1006:Nat×Nat:=(142646614,1863824)
private def rt1007:Nat×Nat:=(118333440,2274936)
private def rt1008:Nat×Nat:=(141220604,1885312)
private def rt1009:Nat×Nat:=(142359871,1868145)
private def rt1010:Nat×Nat:=(117389674,2293068)
private def rt1011:Nat×Nat:=(91343184,2987985)
private def rt1012:Nat×Nat:=(142336707,1868494)
private def rt1013:Nat×Nat:=(143123435,1856639)
private def rt1014:Nat×Nat:=(76943661,3571736)
private def rt1015:Nat×Nat:=(119902813,2244786)
private def rt1016:Nat×Nat:=(232404672,1094731)
private def rt1017:Nat×Nat:=(166793592,1572248)
private def rt1018:Nat×Nat:=(118325307,2275093)
private def rt1019:Nat×Nat:=(132915604,2010454)
private def rt1020:Nat×Nat:=(137590254,1940015)
private def rt1021:Nat×Nat:=(114512487,2351415)
private def rt1022:Nat×Nat:=(132496471,2016770)
private def rt1023:Nat×Nat:=(137303511,1944336)
private def rt1024:Nat×Nat:=(113568721,2373932)
private def rt1025:Nat×Nat:=(133490537,2001791)
private def rt1026:Nat×Nat:=(137983586,1934088)
private def rt1027:Nat×Nat:=(115807070,2323473)
private def rt1028:Nat×Nat:=(133542919,2001001)
private def rt1029:Nat×Nat:=(138019422,1933548)
private def rt1030:Nat×Nat:=(162297286,1623627)
private def rt1031:Nat×Nat:=(115925019,2321207)
private def rt1032:Nat×Nat:=(81136788,3377586)
private def rt1033:Nat×Nat:=(104032807,2601441)
private def rt1034:Nat×Nat:=(77472447,3546637)
private def rt1035:Nat×Nat:=(164601012,1597302)
private def rt1036:Nat×Nat:=(81494613,3362983)
private def rt1037:Nat×Nat:=(159158278,1659495)
private def rt1038:Nat×Nat:=(169315647,1543429)
private def rt1039:Nat×Nat:=(63101908,4384015)
private def rt1040:Nat×Nat:=(33239771,8441152)
private def rt1041:Nat×Nat:=(195809974,1320274)
private def rt1042:Nat×Nat:=(76489839,3593277)
private def rt1043:Nat×Nat:=(169315678,1543429)
private def rt1044:Nat×Nat:=(113274394,2380954)
private def rt1045:Nat×Nat:=(114742333,2345931)
private def rt1046:Nat×Nat:=(115151145,2336178)
private def rt1047:Nat×Nat:=(115087922,2337686)
private def rt1048:Nat×Nat:=(115022974,2339236)
private def rt1049:Nat×Nat:=(115109960,2337161)
private def rt1050:Nat×Nat:=(115619478,2327077)
private def rt1051:Nat×Nat:=(133301522,2004639)
private def rt1052:Nat×Nat:=(137854274,1936037)
private def rt1053:Nat×Nat:=(115381462,2331650)
private def rt1054:Nat×Nat:=(115610909,2327242)
private def rt1055:Nat×Nat:=(153875161,1719864)
private def rt1056:Nat×Nat:=(160785361,1640903)
private def rt1057:Nat×Nat:=(122365559,2197471)
private def rt1058:Nat×Nat:=(208379226,1230490)
private def rt1059:Nat×Nat:=(102903292,2633710)
private def rt1060:Nat×Nat:=(80477874,3404476)
private def rt1061:Nat×Nat:=(164146150,1602500)
private def rt1062:Nat×Nat:=(115584001,2327759)
private def rt1063:Nat×Nat:=(116402153,2312041)
private def rt1064:Nat×Nat:=(134981262,1979328)
private def rt1065:Nat×Nat:=(138895292,1920350)
private def rt1066:Nat×Nat:=(119784452,2247059)
private def rt1067:Nat×Nat:=(137294066,1944478)
private def rt1068:Nat×Nat:=(140477561,1896508)
private def rt1069:Nat×Nat:=(135055590,1978208)
private def rt1070:Nat×Nat:=(138946143,1919584)
private def rt1071:Nat×Nat:=(135310736,1974363)
private def rt1072:Nat×Nat:=(139120697,1916954)
private def rt1073:Nat×Nat:=(216996894,1181795)
private def rt1074:Nat×Nat:=(180037718,1450988)
private def rt1075:Nat×Nat:=(88026248,3102941)
private def rt1076:Nat×Nat:=(92381848,2951988)
private def rt1077:Nat×Nat:=(75347809,3647484)
private def rt1078:Nat×Nat:=(133945708,1994932)
private def rt1079:Nat×Nat:=(138186834,1931026)
private def rt1080:Nat×Nat:=(115889100,2321897)
private def rt1081:Nat×Nat:=(194093748,1334498)
private def rt1082:Nat×Nat:=(88598058,3083123)
private def rt1083:Nat×Nat:=(72663826,3789894)
private def rt1084:Nat×Nat:=(97282633,2796746)
private def rt1085:Nat×Nat:=(163484160,1610064)
private def rt1086:Nat×Nat:=(114761620,2345471)
private def rt1087:Nat×Nat:=(98721465,2755010)
private def rt1088:Nat×Nat:=(79844735,3434036)
private def rt1089:Nat×Nat:=(134647952,1984350)
private def rt1090:Nat×Nat:=(138667263,1923786)
private def rt1091:Nat×Nat:=(99648250,2728128)
private def rt1092:Nat×Nat:=(134937849,1979982)
private def rt1093:Nat×Nat:=(81136801,3377585)
private def rt1094:Nat×Nat:=(118849981,2265013)
private def rt1095:Nat×Nat:=(107604646,2516223)
private def rt1096:Nat×Nat:=(207712653,1234256)
private def rt1097:Nat×Nat:=(98180015,2770716)
private def rt1098:Nat×Nat:=(78428758,3501246)
private def rt1099:Nat×Nat:=(81486592,3363310)
private def rt1100:Nat×Nat:=(134427394,1987674)
private def rt1101:Nat×Nat:=(138516372,1926060)
private def rt1102:Nat×Nat:=(135102068,1977508)
private def rt1103:Nat×Nat:=(138977939,1919105)
private def rt1104:Nat×Nat:=(129156465,2067098)
private def rt1105:Nat×Nat:=(135481948,1971784)
private def rt1106:Nat×Nat:=(129446362,2062730)
private def rt1107:Nat×Nat:=(135680277,1968795)
private def rt1108:Nat×Nat:=(129306935,2064831)
private def rt1109:Nat×Nat:=(135584890,1970232)
private def rt1110:Nat×Nat:=(39886208,7013073)
private def rt1111:Nat×Nat:=(133810562,1996969)
private def rt1112:Nat×Nat:=(138094376,1932419)
private def rt1113:Nat×Nat:=(54874740,5059842)
private def rt1114:Nat×Nat:=(115813307,2323353)
private def rt1115:Nat×Nat:=(133395862,2003217)
private def rt1116:Nat×Nat:=(137810665,1936694)
private def rt1117:Nat×Nat:=(48983605,5686009)
private def rt1118:Nat×Nat:=(114696194,2347032)
private def rt1119:Nat×Nat:=(96017846,2833433)
private def rt1120:Nat×Nat:=(134047784,1993394)
private def rt1121:Nat×Nat:=(138256668,1929973)
private def rt1122:Nat×Nat:=(58244673,4757833)
private def rt1123:Nat×Nat:=(116452335,2311076)
private def rt1124:Nat×Nat:=(134229340,1990658)
private def rt1125:Nat×Nat:=(138380877,1928102)
private def rt1126:Nat×Nat:=(60823822,4552601)
private def rt1127:Nat×Nat:=(116941409,2301680)
private def rt1128:Nat×Nat:=(134204854,1991027)
private def rt1129:Nat×Nat:=(138364125,1928354)
private def rt1130:Nat×Nat:=(60475980,4580118)
private def rt1131:Nat×Nat:=(116875449,2302948)
private def rt1132:Nat×Nat:=(134172419,1991516)
private def rt1133:Nat×Nat:=(138341934,1928688)
private def rt1134:Nat×Nat:=(60015202,4616569)
private def rt1135:Nat×Nat:=(116788073,2304626)
private def rt1136:Nat×Nat:=(134215634,1990865)
private def rt1137:Nat×Nat:=(138371500,1928243)
private def rt1138:Nat×Nat:=(60629110,4568004)
private def rt1139:Nat×Nat:=(116904486,2302390)
private def rt1140:Nat×Nat:=(138523170,1925958)
private def rt1141:Nat×Nat:=(63778482,4336354)
private def rt1142:Nat×Nat:=(134433525,1987582)
private def rt1143:Nat×Nat:=(138520566,1925997)
private def rt1144:Nat×Nat:=(63724423,4340162)
private def rt1145:Nat×Nat:=(117491439,2291113)
private def rt1146:Nat×Nat:=(49779645,5591449)
private def rt1147:Nat×Nat:=(134019245,1993824)
private def rt1148:Nat×Nat:=(138237143,1930267)
private def rt1149:Nat×Nat:=(68124388,4051138)
private def rt1150:Nat×Nat:=(160029964,1649535)
private def rt1151:Nat×Nat:=(60920743,4544933)
private def rt1152:Nat×Nat:=(89513136,3051410)
private def rt1153:Nat×Nat:=(77252342,3557085)
private def rt1154:Nat×Nat:=(81700959,3354562)
private def rt1155:Nat×Nat:=(92819809,2936810)
private def rt1156:Nat×Nat:=(119784454,2247059)
private def rt1157:Nat×Nat:=(78939897,3476985)
private def rt1158:Nat×Nat:=(135002477,1979008)
private def rt1159:Nat×Nat:=(138909806,1920132)
private def rt1160:Nat×Nat:=(88016487,3103279)
private def rt1161:Nat×Nat:=(135289962,1974676)
private def rt1162:Nat×Nat:=(139106485,1917168)
private def rt1163:Nat×Nat:=(86569765,3155866)
private def rt1164:Nat×Nat:=(178475342,1463936)
private def rt1165:Nat×Nat:=(79323153,3458793)
private def rt1166:Nat×Nat:=(90306275,3023922)
private def rt1167:Nat×Nat:=(182024041,1434526)
private def rt1168:Nat×Nat:=(134859373,1981165)
private def rt1169:Nat×Nat:=(138811904,1921607)
private def rt1170:Nat×Nat:=(85180991,3212542)
private def rt1171:Nat×Nat:=(186028631,1401338)
private def rt1172:Nat×Nat:=(134936787,1979998)
private def rt1173:Nat×Nat:=(138864865,1920809)
private def rt1174:Nat×Nat:=(86280716,3167662)
private def rt1175:Nat×Nat:=(187420862,1389800)
private def rt1176:Nat×Nat:=(135284747,1974755)
private def rt1177:Nat×Nat:=(91223763,2992124)
private def rt1178:Nat×Nat:=(119784451,2247060)
private def rt1179:Nat×Nat:=(137296391,1944443)
private def rt1180:Nat×Nat:=(140479152,1896484)
private def rt1181:Nat×Nat:=(119613703,2250340)
private def rt1182:Nat×Nat:=(134995055,1979120)
private def rt1183:Nat×Nat:=(138904728,1920208)
private def rt1184:Nat×Nat:=(87108455,3134749)
private def rt1185:Nat×Nat:=(188468764,1381115)
private def rt1186:Nat×Nat:=(135311068,1974358)
private def rt1187:Nat×Nat:=(139120924,1916950)
private def rt1188:Nat×Nat:=(91597679,2979165)
private def rt1189:Nat×Nat:=(146447337,1806554)
private def rt1190:Nat×Nat:=(107282328,2523913)
private def rt1191:Nat×Nat:=(106340887,2546374)
private def rt1192:Nat×Nat:=(109859555,2462425)
private def rt1193:Nat×Nat:=(111035462,2434371)
private def rt1194:Nat×Nat:=(109840613,2462877)
private def rt1195:Nat×Nat:=(163776082,1606729)
private def rt1196:Nat×Nat:=(101157122,2684361)
private def rt1197:Nat×Nat:=(81583708,3359347)
private def rt1198:Nat×Nat:=(81573675,3359756)
private def rt1199:Nat×Nat:=(52996831,5243772)
private def rt1200:Nat×Nat:=(73231826,3758869)
private def rt1201:Nat×Nat:=(66087869,4177978)
private def rt1202:Nat×Nat:=(85111063,3215396)
private def rt1203:Nat×Nat:=(90133910,3029895)
private def rt1204:Nat×Nat:=(117346174,2293904)
private def rt1205:Nat×Nat:=(86765605,3147874)
private def rt1206:Nat×Nat:=(90516544,3016634)
private def rt1207:Nat×Nat:=(81380887,3367624)
private def rt1208:Nat×Nat:=(198924524,1294462)
private def rt1209:Nat×Nat:=(92834678,2936295)
private def rt1210:Nat×Nat:=(106693482,2537962)
private def rt1211:Nat×Nat:=(105576369,2564614)
private def rt1212:Nat×Nat:=(107332510,2522716)
private def rt1213:Nat×Nat:=(107821584,2511048)
private def rt1214:Nat×Nat:=(107745948,2512852)
private def rt1215:Nat×Nat:=(107668248,2514706)
private def rt1216:Nat×Nat:=(108381865,2497680)
private def rt1217:Nat×Nat:=(133653006,1999343)
private def rt1218:Nat×Nat:=(109043943,2481884)
private def rt1219:Nat×Nat:=(133295251,2004733)
private def rt1220:Nat×Nat:=(137849984,1936101)
private def rt1221:Nat×Nat:=(108080228,2504877)
private def rt1222:Nat×Nat:=(108371614,2497925)
private def rt1223:Nat×Nat:=(128453098,2080517)
private def rt1224:Nat×Nat:=(135000751,1979034)
private def rt1225:Nat×Nat:=(111414678,2425323)
private def rt1226:Nat×Nat:=(196950645,1310821)
private def rt1227:Nat×Nat:=(129151191,2067177)
private def rt1228:Nat×Nat:=(135478340,1971838)
private def rt1229:Nat×Nat:=(81593987,3358927)
private def rt1230:Nat×Nat:=(135337855,1973955)
private def rt1231:Nat×Nat:=(128942038,2071123)
private def rt1232:Nat×Nat:=(135335251,1973994)
private def rt1233:Nat×Nat:=(97898148,2778892)
private def rt1234:Nat×Nat:=(96431690,2821429)
private def rt1235:Nat×Nat:=(98737012,2754559)
private def rt1236:Nat×Nat:=(128709776,2075585)
private def rt1237:Nat×Nat:=(135176353,1976388)
private def rt1238:Nat×Nat:=(99279742,2738817)

namespace p_30_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316281774105,31192869097,3048864158,197756172],
vx0,
![666013947592,103307841694,6312343599,0],
![0,0,11226040041,0],
vx0,
![0,0,0,1087110725],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,171897965401,9189585157,1805473854],
![14764453557401,579257656245,151891795740,0],
vx0,
![27564707872140,553302582644,15557974136,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482579602,114551566280,18721395668,458202145]
  | some i => match i.val with
    | 1 => ![339162328557,51041128462,8669967114,546763224]
    | 3 => ![767009209252,58285707578,12759173039,270022592]
    | 4 => ![649613274801,55817115410,11628541545,332517888]
    | 5 => vx16
    | 7 => ![1614577605483,113673906740,15573434310,562667710]
    | 9 => ![1663988348541,115989832198,20114662790,545773552]
    | 10 => vx16
    | 12 => ![1685629664541,116288571127,20447523800,538625784]
    | 13 => ![1614577605483,113673913053,16578821740,562667710]
    | 15 => ![1832263029042,116137038089,20278682190,493614924]
    | 16 => ![2507051801622,122012900991,23892041730,354350038]
    | 17 => ![1614577605483,113673906740,15954821718,562667710]
    | 18 => ![1732102057062,114667731073,18334337496,523277022]
    | 23 => ![1840853422541,114311660032,17568284246,491240226]
    | 24 => ![1683267563535,113673664066,16041437826,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt939,(174978732,1492915),rt940,rt941,rt942,(149659736,1768033),(73906013,3722043),rt0,(298092542,824784),rt2,rt13,rt0,rt1,rt898,rt1,rt0,rt1,rt1,rt512,rt513,rt1,rt611,rt108,rt109] [rt12,rt12,rt12,rt12,rt12,rt12,rt943,rt943,rt362,rt362,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt229,rt229,rt108,rt109],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt1,rt1,rt944,rt945,(131445639,2032604),(200774810,1279128),(99148025,2742637),rt1,rt2,rt2,rt2,rt0,rt0,rt1,rt13,rt0,rt1,rt2,rt946,rt947,rt5,(193502101,1339401),rt612,rt613] [rt90,rt90,rt90,rt90,rt90,rt90,rt948,rt948,rt363,rt363,rt230,rt73,rt73,rt73,rt230,rt73,rt73,rt73,rt230,rt73,rt949,(114700387,2346932),(114700387,2346932),rt612,rt613],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt0,rt0,rt3,rt186,rt0,(92168819,2959371),rt0,rt0,rt514,rt1,rt0,rt1,rt3,rt2,rt2,rt0,rt0,rt515,rt950,rt1,(192174514,1350403),rt614,rt615] [rt9,rt9,rt9,rt9,rt9,rt9,rt951,rt951,rt364,rt364,rt231,rt37,rt37,rt37,rt231,rt37,rt37,rt37,rt231,rt37,rt952,(113913446,2365707),(113913446,2365707),rt614,rt615],
quote90 11937 113673213661 5126230689 130396771 2048409 0 0 0 0 0 0 [rt6,rt3,rt3,rt2,rt6,rt2,rt1,rt8,rt7,rt0,rt0,rt0,rt6,rt0,rt7,rt7,rt6,rt14,rt8,rt192,rt128,rt1,rt899,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt365,rt365,rt63,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,rt292,rt292,rt61,rt62],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt2,rt64,rt0,(114952408,2340919),rt1,rt3,(186395231,1398300),rt5,rt0,rt1,rt1,rt3,rt2,rt0,rt0,rt953,rt128,rt5,rt899,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt232,rt232,rt63,rt63,rt26,rt74,rt74,rt74,rt26,rt74,rt74,rt74,rt26,rt74,rt129,rt292,rt292,rt61,rt62],
quote90 11937 115989040049 4928628711 170463172 1530338 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt0,(203178349,1259878),rt0,(142984681,1858730),rt0,rt5,rt0,rt1,rt2,rt5,rt5,rt0,rt5,rt2,rt5,(95769155,2840646),(50447687,5515438),(318772885,752073),(196891679,1311310),rt616,rt617] [rt233,rt233,rt233,rt233,rt233,rt233,rt954,rt954,rt955,rt955,rt618,rt153,rt153,rt153,rt618,rt153,rt153,rt153,rt618,rt153,rt153,(116709595,2306134),(116709595,2306134),rt616,rt617],
quote90 11937 113673213661 5478210593 130396771 2048409 0 0 0 0 0 0 [rt7,rt1,rt1,rt2,rt1,rt6,rt2,(113800513,2368402),rt2,rt0,rt0,rt3,rt0,rt0,rt2,rt2,rt2,rt2,rt0,rt192,rt128,rt3,rt899,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt365,rt365,rt63,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,rt292,rt292,rt61,rt62],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt0,rt2,rt0,(145039380,1827769),rt0,rt2,rt956,rt0,rt5,rt0,rt3,rt0,rt1,rt5,rt1,rt957,rt958,rt1,(197136413,1309281),rt619,rt620] [rt91,rt91,rt91,rt91,rt91,rt91,rt959,rt959,rt366,rt366,rt234,rt53,rt53,rt53,rt234,rt53,rt53,rt53,rt234,rt53,rt53,(116854664,2303347),(116854664,2303347),rt619,rt620],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt8,rt2,rt6,rt6,rt85,rt3,rt6,rt6,rt0,rt3,rt7,rt1,rt3,rt2,rt6,rt3,rt0,rt0,rt960,rt128,rt2,rt899,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt232,rt232,rt63,rt8,rt7,rt112,rt112,rt112,rt7,rt112,rt112,rt112,rt26,rt112,rt129,rt292,rt292,rt61,rt62],
quote90 11937 116136247636 4673261844 171853167 1518818 0 0 0 0 0 0 [rt6,rt8,rt3,rt2,rt1,rt2,rt1,rt6,rt2,rt0,rt0,rt0,rt6,rt2,rt3,rt0,rt8,rt6,rt3,(96155083,2829452),(53655608,5179248),rt1,(198794636,1295539),rt621,rt622] [rt140,rt140,rt140,rt140,rt140,rt140,rt961,rt961,rt3,rt962,rt325,rt193,rt193,rt193,rt325,rt193,rt193,rt193,rt325,rt193,(87987952,3104268),(117837592,2284463),(117837592,2284463),rt621,rt622],
quote90 11937 122012092783 1772826629 202474858 1265039 0 0 0 0 0 0 [rt5,rt0,rt2,rt0,rt1,rt2,rt1,(166301836,1577867),rt2,rt0,(229274650,1112418),rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt0,(104657105,2586546),(66519509,4151094),rt1,rt1,rt963,rt964] [rt235,rt235,rt235,rt235,rt235,rt235,rt965,rt965,(186815902,1394813),rt0,rt623,rt194,rt194,rt194,rt623,rt194,rt194,rt194,rt623,rt194,(109083012,2480952),(122360912,2197560),(122360912,2197560),rt963,rt964],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt3,rt1,rt2,rt3,rt141,rt0,(117306650,2294663),rt3,rt1,rt6,rt0,rt0,rt0,rt2,rt3,rt1,rt2,rt3,rt966,rt128,rt1,rt899,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt232,rt232,rt3,rt3,rt26,rt75,rt75,rt75,rt26,rt75,rt75,rt75,rt26,rt75,rt129,rt292,rt292,rt61,rt62],
quote90 11937 114666918471 5366704481 155375671 1702718 0 0 0 0 0 0 [rt2,rt0,rt0,rt5,rt0,(185195266,1408244),rt1,rt3,rt1,rt5,rt0,rt5,rt1,rt13,rt1,rt13,rt0,rt2,rt3,(91580154,2979773),(51746180,5375052),rt5,(197661953,1304926),(134094129,1992696),(138396523,1927866)] [rt624,rt624,rt624,rt624,rt624,rt624,(86627070,3153527),(86627070,3153527),(145325926,1823452),(145325926,1823452),(114793100,2344720),rt516,rt516,rt516,(114793100,2344720),rt516,rt516,rt516,(114793100,2344720),rt516,(84856747,3225774),(117166182,2297362),(117166182,2297362),(134094129,1992696),(138396523,1927866)],
quote90 11937 114310851750 2770939561 148883694 1776901 0 0 0 0 0 0 [rt5,rt0,rt5,rt1,rt0,(177457354,1472373),rt2,(127266296,2103318),rt2,rt2,(196677963,1313081),rt1,rt3,rt5,rt0,rt5,rt2,rt0,rt1,(89777676,3042241),(53819372,5163209),rt1,(198891782,1294734),rt967,rt968] [rt236,rt236,rt236,rt236,rt236,rt236,rt969,rt969,(151148357,1751023),rt2,rt625,rt195,rt195,rt195,rt625,rt195,rt195,rt195,rt625,rt195,(88256503,3094961),(117895177,2283356),(117895177,2283356),rt967,rt968],
quote90 11937 113672857950 1618676959 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt5,(314537932,766963),rt970,rt1,rt282,rt0,(117841317,2284391),rt1,rt2,(188807619,1378307),rt1,rt2,rt1,rt1,rt5,rt0,rt0,rt0,(86185096,3171564),(50815221,5475702),rt0,(197109702,1309503),rt626,rt627] [rt21,rt21,rt21,rt21,rt21,rt21,rt971,rt971,rt900,rt900,rt326,rt113,rt113,rt113,rt326,rt113,rt113,rt113,rt326,rt113,(83330100,3288077),(116838830,2303651),(116838830,2303651),rt626,rt627],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,(189104945,1375843),rt0,(134384268,1988324),rt2,rt0,(202621836,1263820),rt2,rt1,rt2,rt0,rt2,rt2,rt2,rt1,(92490879,2948210),(56176188,4940429),rt5,(200289859,1283147),(134785923,1982272),(138869803,1920734)] [rt628,rt628,rt628,rt628,rt628,rt628,(96328477,2824423),(96328477,2824423),(157767329,1675389),(157767329,1675389),(124620577,2154147),rt517,rt517,rt517,(124620577,2154147),rt517,rt517,rt517,(124620577,2154147),rt517,(92121363,2961016),(118723901,2267435),(118723901,2267435),(134785923,1982272),(138869803,1920734)]]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26559592347388360,45030588058325688,40386584018129208,52615255043265136,35219256059791604,48939942198365856,47146938728430048,54625300181202896⟩,⟨26559591379722388,41632407176546144,35961945715826160,47570909325591648,32358473329992416,44835501021663632,40895963745495984,49909139250108928⟩,⟨17426662455916672,32977802807364564,32643467466120760,39972079505397368,30209726936252500,37988307746484568,36066453357392472,42426456688894720⟩,⟨17426659215062768,31368120126623952,32643464225266856,39213500632407816,27736810692509520,37183153158606640,36066450116538568,41768137313727424⟩,⟨14821279891986270,29566887963340292,31260116831707600,37579322300913248,25750722373275296,35329845886256048,34864337912781648,40276280646903168⟩,⟨13325345760282414,29566887371573084,27972348851996188,35976834841631512,24508739681361668,34674963712339376,32465561331168104,38910838755123064⟩,⟨12521905393217962,26544354881541364,27972345406218120,34487207321549116,23398513190386540,32303140822516348,32119926156222964,37463364733833424⟩,⟨12521905046023638,26544354534347040,26041040057398776,33494350419353820,22492128860094836,31823241646907444,30614023427390728,36541337566193584⟩,⟨7256882083697928,25159438607569520,24109732781120636,32316549246810936,18468800294726520,30483067342128708,28355841147650276,35106079956266716⟩,⟨7256881590323924,23142248646717032,24109732287746632,31391837038992956,18468799801352516,29129346618061504,28355840654276272,34345489174597900⟩,⟨7256881413774580,23142248470167688,24109732111197288,31391836862443612,18468799624803172,29129346441512160,28355840477726928,34345488998048556⟩,⟨6673243071213632,21175487219714964,24109730591536092,30490241421199540,18399045311932920,27809467696925088,28355838958065732,33603911947299928⟩,⟨6673239486332024,21175483634833356,21203645753267408,28937778802737172,17530463783294330,27318058150768656,26289501320145104,32364064776149516⟩,⟨6673239168912440,14508661095199938,15391482929073668,21557948620089720,13187573747089822,20081678992094444,19828124764420568,24973501168558688⟩,⟨4022797260,5447727075413663,7358204105890461,12805927158506864,8094717604810826,13595160107515676,15452917687904026,20953360190608876⟩]
private theorem credit : claim92 p_30_8_8_0_0 mn introIndices startCap (flat92 55821354077959384) qs92 = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg 55821354077959384 ≤ 95630653183150751 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 vx1 95630653183150751 := approve _ lg mn tickets _ success 55821354077959384 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_30_8_8_0_0 95630653183150751 ≤ 99845733908264968 := by decide +kernel
end p_30_8_8_0_0_v
namespace p_31_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![2245164210167,22269015750,22199317308,0],
vx17,
vx0,
vx9,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,693010920435,360162008,0],
![13686868686681,0,145798460760,1943897594],
![0,414449441788,1464730153,0],
![29938890983030,0,37484816628,0],
![22461283544191,133784486628,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076836118,114304852849,18469751726,464364939]
  | some i => match i.val with
    | 1 => ![339162335895,51041107850,8669967010,546763034]
    | 3 => vx18
    | 4 => ![603370988662,54961492473,11187855210,351848656]
    | 5 => ![1614577591110,113686544529,15386828015,568760112]
    | 7 => ![1614577596639,113673906740,15573434386,562667710]
    | 9 => ![1696356030672,113546477848,16851865205,535083050]
    | 10 => ![1614577591110,113686544529,15386828015,568760112]
    | 12 => ![1730319041933,113518621684,16666463411,523865846]
    | 13 => ![1614577596639,113673906740,16578821642,562667710]
    | 15 => ![1832263010843,113974675017,20280977911,493614924]
    | 16 => ![2507213160154,123627457889,23893580336,360162544]
    | 17 => ![1614577596639,113673906740,15954821736,562667710]
    | 18 => ![1755286832672,113498247785,16910302305,515619462]
    | 23 => ![1840992849513,113835921608,17568336290,491201778]
    | 24 => ![1683267567182,113557225340,16041437834,542045496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt518,rt3,rt0,rt283,rt284,rt285,rt519,rt367,rt3,rt0,rt327,rt2,rt0,rt1,rt1,rt2,rt0,rt0,rt1,rt286,rt287,rt5,(194955189,1327358),rt237,rt130] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt2,rt2,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt629,rt629,rt237,rt130],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1,rt1,rt972,rt630,rt631,rt901,rt520,rt0,rt0,rt2,rt0,rt0,rt1,rt1,rt1,rt1,rt3,rt1,rt902,rt903,rt0,(199793552,1287260),rt632,rt633] [rt42,rt42,rt42,rt42,rt42,rt42,rt196,rt196,rt3,rt3,rt187,rt50,rt50,rt50,rt187,rt50,rt50,rt50,rt187,rt50,rt904,(118174631,2277988),(118429710,2273087),rt632,rt633],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt328,rt0,rt2,rt0,rt293,rt186,(187677337,1387674),rt368,rt0,rt3,rt634,rt3,rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt635,rt636,rt1,(197943027,1302596),rt637,rt638] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,rt1,rt0,rt142,rt43,rt43,rt43,rt142,rt43,rt43,rt43,rt142,rt43,rt639,(117170594,2297277),(117332792,2294161),rt637,rt638],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt6,rt2,rt7,rt3,rt329,rt0,rt197,rt7,rt0,rt0,rt1,rt0,rt1,rt3,rt6,rt6,rt6,rt6,rt238,rt65,rt5,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt3,rt2,rt51,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt51,rt18,rt11,rt640,rt151,rt66,rt67],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt0,rt64,rt0,rt369,rt5,rt0,rt0,rt5,rt2,rt5,rt0,rt0,rt1,rt1,rt3,rt641,rt65,(295518194,833835),rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt0,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt905,rt151,rt66,rt67],
quote90 11937 113545695051 5017729913 142812342 1861327 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt1,(170220794,1533086),rt1,(123355272,2178457),rt1,rt5,rt0,rt13,rt0,rt5,rt1,rt0,(277518908,897119),rt2,rt5,(99253788,2739570),(81331678,3369632),rt1,rt1,rt973,rt974] [rt240,rt240,rt240,rt240,rt240,rt240,rt975,rt975,rt1,(228414956,1117276),rt642,rt156,rt156,rt156,rt642,rt156,rt156,rt156,rt642,rt156,rt156,rt976,rt976,rt973,rt974],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt1,rt6,rt1,rt197,rt2,rt6,rt0,rt7,rt3,rt1,rt2,rt2,rt2,rt1,rt2,rt238,rt65,rt1,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt1,rt51,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt11,rt640,rt151,rt66,rt67],
quote90 11937 113517828624 4837108916 141241144 1885002 0 0 0 0 0 0 [rt0,rt3,rt2,rt2,rt0,rt2,rt0,rt643,rt0,rt1,rt906,rt0,rt13,rt2,rt2,rt0,rt3,rt5,rt1,rt644,rt645,rt1,(203410302,1258567),rt646,rt647] [rt48,rt48,rt48,rt48,rt48,rt48,rt241,rt241,rt648,rt1,rt157,rt39,rt39,rt39,rt157,rt39,rt39,rt39,rt157,rt39,rt39,(120227444,2238549),(120573577,2231899),rt646,rt647],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt2,rt3,rt7,rt85,rt3,rt7,rt3,rt3,rt6,rt6,rt3,rt2,rt0,rt6,rt7,rt1,rt0,rt649,rt65,rt0,rt2,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt7,rt3,rt6,rt11,rt11,rt11,rt6,rt11,rt11,rt11,rt2,rt11,rt11,rt151,rt151,rt66,rt67],
quote90 11937 113973814215 4756594266 171872622 1518657 0 0 0 0 0 0 [rt3,rt6,rt3,rt2,rt0,rt1,rt1,rt7,rt0,rt0,rt0,rt1,rt14,rt0,rt3,rt0,rt6,rt8,rt3,rt977,rt978,rt1,rt1,rt979,rt980] [rt92,rt92,rt92,rt92,rt92,rt92,rt370,rt370,rt0,rt2,rt0,rt55,rt55,rt55,(186172777,1400143),rt55,rt55,rt55,(186172777,1400143),rt55,rt55,rt981,rt981,rt979,rt980],
quote90 11937 123626593383 1676529198 202487897 1264931 0 0 0 0 0 0 [rt5,rt1,rt1,rt3,rt0,rt0,rt1,rt982,rt1,rt3,rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt1,rt2,rt983,rt984,rt5,(212195915,1208923),rt985,rt986] [rt93,rt93,rt93,rt93,rt93,rt93,rt371,rt371,rt0,rt2,rt521,rt76,rt76,rt76,rt1,rt76,rt76,rt76,rt1,rt76,rt987,(124845410,2149828),(125781340,2131847),rt985,rt986],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt2,rt7,rt7,rt141,rt1,rt372,rt2,rt1,rt3,rt0,rt0,rt0,rt0,rt6,rt2,rt1,rt1,rt650,rt65,rt1,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt3,rt0,rt51,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt11,(119772721,2247285),rt151,rt66,rt67],
quote90 11937 113497342835 5405534197 143307573 1853865 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt2,rt3,(250524950,992341),rt988,rt5,rt5,rt2,rt5,rt2,rt1,rt1,rt5,rt1,rt1,rt2,rt989,rt990,rt1,(203692653,1256972),rt991,rt992] [rt94,rt94,rt94,rt94,rt94,rt94,rt373,rt373,rt651,rt1,rt242,rt56,rt56,rt56,rt242,rt56,rt56,rt56,rt242,rt56,rt56,(120383252,2235555),(120740943,2228683),rt991,rt992],
quote90 11937 113835122808 2797160270 148884129 1776896 0 0 0 0 0 0 [rt13,rt2,rt1,rt0,rt0,rt0,rt3,rt993,rt1,rt2,(221130636,1158437),rt0,rt2,rt2,rt0,rt5,rt0,rt0,rt0,rt994,rt995,rt5,rt1,rt996,rt997] [rt95,rt95,rt95,rt95,rt95,rt95,rt374,rt374,rt2,rt2,rt288,rt77,rt77,rt77,rt288,rt77,rt77,rt77,rt288,rt77,rt998,(120803721,2227477),(121315458,2217646),rt996,rt997],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [rt5,rt5,rt5,rt970,rt1,rt282,rt3,rt652,rt13,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt999,rt1000,rt0,rt0,rt1001,rt1002] [rt21,rt21,rt21,rt21,rt21,rt21,rt243,rt243,rt0,rt2,rt289,rt78,rt78,rt78,rt289,rt78,rt78,rt78,rt289,rt78,rt1003,(119828067,2246222),(120258176,2237958),rt1001,rt1002],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt0,(186563087,1396908),rt2,(133342229,2004026),rt2,rt2,(225777111,1132181),rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(103060581,2629148),(85939748,3181577),rt5,(205759760,1245291),(143293783,1854073),(143778204,1846773)] [rt68,rt68,rt68,rt68,rt68,rt68,rt653,rt653,rt2,rt0,rt654,rt198,rt198,rt198,rt654,rt198,rt198,rt198,rt654,rt198,(89484604,3052398),(121379705,2216411),(121966242,2205143),(143293783,1854073),(143778204,1846773)]]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23749351606382548,42220347317319872,37576343277123376,49805014302259312,32409015318785780,46129701457360032,44336697987424224,51815059440197072⟩,⟨23749350667890100,38822166464713856,33151705003993868,44760668613759344,29548232618160116,42025260309831328,38085723033663696,47098898538276624⟩,⟨14613375850532588,30167852969479908,29833226623803408,37161838663080008,27518023816342924,35178066904167208,33256212515075116,39616215846577360⟩,⟨14613373700141972,28557825994496500,29833224473412792,36403260880553744,24926148108655408,34385183100826360,33256210364684500,38957897561873352⟩,⟨12011040174596664,26756648245950688,28449600226766480,34769043048173840,22940482655885692,32529129713575804,32054098195392040,37466906706305328⟩,⟨10552024280867268,26756647813721716,25161887784103544,33166563655500240,21698500123510240,31873165478207612,29655296601721084,36102897782345192⟩,⟨9710635916832846,23740986894943392,25161885504847460,31676901965199480,20587812211591364,29499772835918376,29309647490340568,34654843779425712⟩,⟨9710635638689150,23740986616799696,23230479028201940,30684912303273772,19681380575551124,29019873729360100,27803672904507280,33733330689171112⟩,⟨4448875873279680,22355908703910256,21299071221651216,29507932879711920,15660794084308378,27679537438469420,25545453017495892,32298449790459328⟩,⟨4448875315392872,20338214305952396,21299070663764408,28582990163170380,15660793526421570,26325312277296856,25545452459609084,31537548187731568⟩,⟨4448875190205952,20338214180765476,21299070538577488,28582990037983460,15660793401234650,26325312152109936,25545452334422164,31537548062544648⟩,⟨3865302193239257,18370961224564540,21299069076445824,27681169971163444,15591104433958544,25004941701774664,25545450872290500,30795668081693056⟩,⟨3865301508507005,18370960539832288,18393440577845808,26129467828664708,14722525805469308,24513535055767588,23479507124133260,29556392370309496⟩,⟨3865301181640857,12432049087822092,11249276811705216,18750128224593764,10379635759818238,17275757765331206,17018902411178574,22165847634752088⟩,⟨1831951248,5116562336250735,6085694437435611,11202254941735098,6891651235897766,12060222560950660,12977343841382126,18145915166435020⟩]
private theorem credit : claim92 p_31_0_0_0_0 mn introIndices startCap (flat92 53011107719615824) qs92 = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg 53011107719615824 ≤ 97503064783201706 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 vx1 97503064783201706 := approve _ lg mn tickets _ success 53011107719615824 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_0_0_0_0 97503064783201706 ≤ 101431148015472719 := by decide +kernel
end p_31_0_0_0_0_v
namespace p_31_11_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![1582442790397,0,20284723665,0],
![0,127094249387,742872174,0],
vx0,
![0,0,0,865067849],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,717799071102,342200031,1860255571],
![14485249214657,0,148297479451,0],
![0,0,38806145830,0],
![29925221619630,540804125018,0,0],
vx10] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187244,105684815309,17927268881,480100456]
  | some i => match i.val with
    | 1 => ![339162338038,51041102788,8669967149,546762948]
    | 3 => ![738978229943,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541621,306567903]
    | 5 => ![1347123775873,103893645393,15386824305,569875901]
    | 7 => ![1347123775873,103893618040,15573434431,562667717]
    | 9 => ![1392162003694,104108886608,16065192678,544264290]
    | 10 => ![1347123775873,103893645393,15386824305,569875901]
    | 12 => ![1415227492344,104244909568,16334835531,535133780]
    | 13 => ![1347123762071,103893618040,16578821656,562667717]
    | 15 => ![1514378047044,105047773696,19935464006,498376424]
    | 16 => ![2056364184959,114951481248,23487747969,381982781]
    | 17 => ![1347123775873,103893618040,15954821781,562667717]
    | 18 => ![1447888268873,104437531120,16716650121,522205106]
    | 23 => ![1522928972004,105146517784,17394865350,495543376]
    | 24 => ![1342911496170,103918127389,15338712031,572159273]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt294,rt3,rt3,rt244,rt245,rt375,rt330,rt1,rt0,rt3,rt5,rt0,rt5,rt1,rt0,rt0,rt0,rt0,rt907,rt908,(285936158,867525),(195109771,1326077),rt237,rt130] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt1004,rt1004,rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt655,rt655,rt237,rt130],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt909,rt0,rt522,rt331,rt332,rt333,rt334,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt2,rt2,(86881482,3143145),(60388393,4587047),rt5,(199631143,1288606),rt1005,rt1006] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,(203268324,1259370),rt0,rt656,rt199,rt199,rt199,rt656,rt199,rt199,rt199,rt656,rt199,(75268106,3651267),rt1007,rt1007,rt1005,rt1006],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,rt3,rt3,rt0,rt2,rt246,rt0,rt336,rt1,rt1,(182043976,1434361),rt2,rt0,rt2,rt1,rt1,rt2,rt0,rt1,(83097691,3297561),(57704409,4805525),(290610052,851092),(198038989,1301801),rt1008,rt1009] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,(194233992,1333335),rt0,rt657,rt200,rt200,rt200,rt657,rt200,rt200,rt200,rt657,rt200,(71922789,3830372),rt1010,rt1010,rt1008,rt1009],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt7,rt6,rt3,rt0,rt6,rt290,rt3,rt158,rt3,rt0,rt2,rt2,rt6,rt0,rt3,rt6,rt3,rt2,rt6,rt1011,rt295,rt5,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt0,rt0,rt89,rt79,rt79,rt79,rt89,rt79,rt79,rt79,rt89,rt79,rt33,rt132,rt132,rt131,rt145],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt2,rt64,rt0,rt338,rt1,rt0,(201069463,1276686),rt5,rt1,rt5,rt1,rt2,rt0,rt0,rt2,(91782267,2972768),rt295,rt1,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt1,(213921264,1199174),rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt132,rt132,rt131,rt145],
quote90 11937 104108103618 5361889555 136145630 1961783 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,(162274612,1623886),rt1,(114022452,2363106),rt0,rt1,rt2,rt5,rt3,rt5,rt0,rt1,rt5,rt0,rt5,(92939345,2932667),(64411834,4291738),rt5,(202017871,1268826),(142268041,1869529),(143076458,1857347)] [rt658,rt658,rt658,rt658,rt658,rt658,(75968214,3618036),(75968214,3618036),(216811293,1182844),rt1,(142890433,1860150),rt376,rt376,rt376,(142890433,1860150),rt376,rt376,rt376,(142890433,1860150),rt376,rt376,(119748199,2247756),(119748199,2247756),(142268041,1869529),(143076458,1857347)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt1,rt8,rt3,rt158,rt2,rt3,rt0,rt8,rt2,rt3,rt1,rt2,rt0,rt1,rt2,rt1011,rt295,rt5,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt2,rt3,rt89,rt79,rt79,rt79,rt89,rt79,rt79,rt79,rt89,rt79,rt33,rt132,rt132,rt131,rt145],
quote90 11937 104244127851 5189544975 138430738 1927350 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,rt2,rt1,(115686914,2325782),rt1,rt0,rt1,rt2,rt1,rt0,rt3,rt1,rt1,rt0,rt0,(93573799,2910679),(64851544,4260763),rt5,(202278710,1266664),rt1012,rt1013] [rt69,rt69,rt69,rt69,rt69,rt69,rt1014,rt1014,rt0,rt2,rt659,rt159,rt159,rt159,rt659,rt159,rt159,rt159,rt659,rt159,rt159,rt1015,rt1015,rt1012,rt1013],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt3,rt6,rt3,rt2,rt8,rt2,rt6,rt523,rt3,rt0,rt7,rt7,rt3,rt6,rt1,rt6,rt3,rt1,rt0,(94147884,2890783),rt295,rt0,rt0,rt131,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt6,rt6,rt7,rt33,rt33,rt33,rt89,rt33,rt33,rt33,rt6,rt33,rt33,rt132,rt132,rt131,rt130],
quote90 11937 105046983167 5100602292 168944539 1547670 0 0 0 0 0 0 [rt2,rt2,rt6,rt6,rt2,rt2,rt2,rt3,rt3,rt1,rt2,rt3,rt7,rt0,rt8,rt0,rt7,rt8,rt14,(102045866,2658581),(66741709,4137255),rt0,(203399967,1258626),(142631877,1864046),(143325371,1853597)] [rt660,rt660,rt660,rt660,rt660,rt660,(81136781,3377586),(81136781,3377586),rt2,rt1,(148059000,1786324),rt377,rt377,rt377,(148059000,1786324),rt377,rt377,rt377,(148059000,1786324),rt377,rt377,(120567450,2232016),(120567450,2232016),(142631877,1864046),(143325371,1853597)],
quote90 11937 114950685066 2194006664 199048641 1293434 0 0 0 0 0 0 [rt13,rt2,rt1,rt0,rt1,rt1,rt1,(159840694,1651697),rt0,rt3,(241864894,1041275),rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt1,(110404181,2449432),(77073917,3565554),rt5,(209529092,1223992),(144245363,1839734),(144429212,1836964)] [rt661,rt661,rt661,rt661,rt661,rt661,(104057625,2600849),(104057625,2600849),rt2,rt0,(170979844,1526056),rt524,rt524,rt524,(170979844,1526056),rt524,rt524,rt524,(170979844,1526056),rt524,(96064947,2832067),(124200553,2162217),(124200553,2162217),(144245363,1839734),(144429212,1836964)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt7,rt3,rt2,rt6,rt141,rt0,rt339,rt3,rt2,rt6,rt1,rt2,rt5,rt0,rt6,rt0,rt1,rt2,(92679649,2941667),rt295,rt1,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt2,rt6,rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt132,rt132,rt131,rt145],
quote90 11937 104436738333 5706344754 141666455 1878594 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt0,rt3,(239038740,1057245),(118043793,2280501),rt13,rt5,rt0,rt1,rt0,rt5,rt5,rt5,rt0,rt0,rt2,(94472186,2879543),(65474173,4216902),rt5,(202648057,1263603),(142433937,1867029),(143189954,1855637)] [rt146,rt146,rt146,rt146,rt146,rt146,(78324895,3506176),(78324895,3506176),(220387145,1162638),(220387145,1162638),(145247114,1824639),rt378,rt378,rt378,(145247114,1824639),rt378,rt378,rt378,(145247114,1824639),rt378,rt378,(120121748,2240579),(120121748,2240579),(142433937,1867029),(143189954,1855637)],
quote90 11937 105145729105 3276092805 147414040 1793694 0 0 0 0 0 0 [rt5,rt0,rt5,rt0,(238285780,1061499),rt3,rt2,(122230306,2200070),rt1,rt0,(210458281,1218742),rt3,rt0,rt0,rt1,rt1,rt1,rt0,rt0,(96067986,2831978),(66904721,4127102),(299318386,820474),(203496667,1258079),(142657333,1863663),(143342786,1853334)] [rt662,rt662,rt662,rt662,rt662,rt662,(81498405,3362828),(81498405,3362828),rt3,rt2,(148420624,1782192),rt525,rt525,rt525,(148420624,1782192),rt525,rt525,rt525,(148420624,1782192),rt525,(83390060,3285630),(120624770,2230915),(120624770,2230915),(142657333,1863663),(143342786,1853334)],
quote90 11937 103917333484 2254260932 129989013 2054553 0 0 0 0 0 0 [rt1,rt1,rt5,rt1016,rt910,rt526,rt911,rt912,rt13,rt0,(199859554,1286713),rt1,rt1,rt2,rt0,rt1,rt0,rt3,rt0,(91229979,2991909),(63472943,4357877),rt5,(201460916,1273442),(142121423,1871738),(142976152,1858859)] [rt44,rt44,rt44,rt44,rt44,rt44,rt296,rt296,(213650970,1200701),(213650970,1200701),(140807608,1891535),rt527,rt527,rt527,(140807608,1891535),rt527,rt527,rt527,(140807608,1891535),rt527,(79112690,3468783),(119418057,2254099),(119418057,2254099),(142121423,1871738),(142976152,1858859)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt1,rt5,rt3,rt3,rt0,(181083461,1442321),rt2,rt913,rt2,rt1,rt1,rt3,rt0,rt0,rt0,rt0,rt2,rt2,rt1,(97320701,2795642),(67793318,4071758),rt1,(204023787,1255101),(142796097,1861572),(143437719,1851904)] [rt20,rt20,rt20,rt20,rt20,rt20,rt297,rt297,rt2,rt0,(150391877,1759667),rt528,rt528,rt528,(150391877,1759667),rt528,rt528,rt528,(150391877,1759667),rt528,(84497607,3240431),(120937226,2224912),(120937226,2224912),(142796097,1861572),(143437719,1851904)]]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905718270484060,37376713981421384,32732709941224900,44961380966360824,27565381982887296,41286068121461552,39493064651525744,46971426104298592⟩,⟨18905718001465904,33978533798289660,28308072337569672,39917035947335152,24704599951735928,37181627643407136,33242090367239504,42255265871852432⟩,⟨18278892456065084,25461734781088596,24989593837788692,32318205877065292,22644100339010092,30334434118152500,28412579729060396,34772583060562640⟩,⟨12206770472077546,24718243566638216,24989589811367060,31559626218508012,21157328884038288,29538413086521392,28412575702638764,34114262899827624⟩,⟨9814431225941866,23126763071447888,23827513795848316,30033256435240364,19413592284961596,27926859070345420,27319444231980324,32645214154104116⟩,⟨8955725474524738,23126762781948548,21024896992367684,28651957472982528,18322778238755468,27381393326425904,25202662580269332,31354999055254116⟩,⟨7499245023854044,20489547535774432,21024892724929388,27232567510721292,17288254098590942,25295127943659424,24881291729146296,29981015882215788⟩,⟨7499244533002368,20489547044922756,19334186271443296,26389689523001264,16472502851511190,24894662418817332,23548996929222540,29144813576040956⟩,⟨2534754198564565,19501785660078928,17643478747115246,25372632354966568,12901785687871384,23762273458701324,21531134461696156,27854008496051232⟩,⟨2534753563360081,17590006832027754,17643478111910762,24501741172398556,12901785052666900,22538555891572340,21531133826491672,27141571349933500⟩,⟨2534753441941573,17590006710609246,17643477990492254,24501741050980048,12901784931248392,22538555770153832,21531133705073164,27141571228514992⟩,⟨2199485556568488,15726021422968808,17643476440877338,23652621217685692,12827657184452648,21345430211912528,21531132155458248,26446944080759660⟩,⟨2199484651168128,15726020517568448,15069477054758838,22331520346499184,12040384306616422,20929176803627448,19709361345004008,25354826381115472⟩,⟨2199484265182038,10051282782121282,9921479707336464,15690168013211466,8104024058451014,14449147408802388,13953653969132314,18721293968301488⟩,⟨2502497460,4749438733953221,4781364062489063,9530800293944824,5582571276380264,10382490696422010,10363932836371866,15163852256413614⟩]
private theorem credit : claim92 p_31_11_0_0_0 mn introIndices startCap (flat92 48167472958771800) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg 48167472958771800 ≤ 90369246737009425 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 vx1 90369246737009425 := approve _ lg mn tickets _ success 48167472958771800 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_11_0_0_0 90369246737009425 ≤ 94148342782130494 := by decide +kernel
end p_31_11_0_0_0_v
namespace p_31_11_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![1582442790397,127016895919,20284723665,0],
![0,0,742872174,0],
vx0,
![0,0,0,865067849],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,715657081682,223176592,1822515864],
![14485249214657,0,148416502890,0],
![0,1655849650,0,0],
![29925221619630,541367618257,38806145830,0],
vx10] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543552774,104553569229,16762255188,555293743]
  | some i => match i.val with
    | 1 => ![339162338038,51041102788,8669967149,546762948]
    | 3 => ![738978229943,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541546,306567903]
    | 5 => ![1347123775873,103970998861,15386824305,569875901]
    | 7 => ![1347123775873,103893646369,15573434436,562668023]
    | 9 => ![1392268468650,104707665013,16066437831,553569113]
    | 10 => ![1347123775873,103970998861,15386824305,569875901]
    | 12 => ![1415227492344,105121762889,16334835531,548942973]
    | 13 => ![1347123775873,103893646369,16578821656,562668023]
    | 15 => ![1676156417234,109826656653,22190453360,496352713]
    | 16 => ![2328266980873,122020591568,27008585133,364920883]
    | 17 => ![1347123775873,103893646369,15954821781,562668023]
    | 18 => ![1482630446873,104681210247,16934575645,553864898]
    | 23 => ![1612870889964,108685490665,18422180145,509107463]
    | 24 => ![1385979136824,104594265409,15830629152,554836763]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt294,rt914,rt298,rt244,rt245,rt3,rt330,rt1,rt5,rt1017,rt1,rt0,rt5,rt5,rt0,rt0,rt2,rt1,rt907,rt908,rt1,(195109771,1326077),rt237,rt130] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt1004,rt1004,rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt655,rt655,rt237,rt130],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt909,rt1,rt1,rt331,rt332,rt333,rt334,rt1,rt0,(190333208,1365663),rt0,rt2,rt1,rt2,rt1,rt0,rt0,rt0,(86881482,3143145),(60388393,4587047),rt1,(199631143,1288606),rt1005,rt1006] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,rt2,rt0,rt656,rt199,rt199,rt199,rt656,rt199,rt199,rt199,rt656,rt199,(75268106,3651267),rt1007,rt1007,rt1005,rt1006],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,rt2,rt2,rt0,rt915,rt246,(178611738,1462806),rt336,rt2,rt0,(182043976,1434361),rt1,rt1,rt2,rt0,rt1,rt1,rt2,rt1,(83097691,3297561),(57704409,4805525),rt5,(198038989,1301801),rt1008,rt1009] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,rt0,rt2,rt657,rt200,rt200,rt200,rt657,rt200,rt200,rt200,rt657,rt200,(71922789,3830372),rt1010,rt1010,rt1008,rt1009],
quote90 11937 103970179182 5470792442 130396745 2048409 0 0 0 0 0 0 [rt0,rt6,rt2,rt8,rt2,rt290,rt0,rt8,rt7,rt0,rt0,rt1,rt6,rt1,rt2,rt6,rt3,rt6,rt3,rt1011,rt295,rt1,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt1,rt0,rt89,rt79,rt79,rt79,rt89,rt79,rt79,rt79,rt89,rt79,rt33,rt132,rt132,rt131,rt145],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt0,rt64,rt0,rt338,rt0,rt1,rt0,rt5,rt2,rt5,rt0,rt2,rt3,rt3,rt2,(91782267,2972768),rt295,(296440928,830591),rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt1,(213921264,1199174),rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt132,rt132,rt131,rt145],
quote90 11937 104706853022 5340055024 136156181 1961624 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt2,(162287187,1623742),rt2,(114030137,2362923),rt0,rt1,rt1,rt0,rt1,rt5,rt5,rt0,rt5,rt0,rt5,(92942275,2932566),(64413864,4291595),rt1,(202019076,1268816),(142268358,1869524),(143076675,1857344)] [rt663,rt663,rt663,rt663,rt663,rt663,(75972718,3617822),(75972718,3617822),(216818126,1182805),(216818126,1182805),(142894937,1860082),rt379,rt379,rt379,(142894937,1860082),rt379,rt379,rt379,(142894937,1860082),rt379,rt379,(119748912,2247742),(119748912,2247742),(142268358,1869524),(143076675,1857344)],
quote90 11937 103970179182 5793911888 130396745 2048409 0 0 0 0 0 0 [rt8,rt1,rt2,rt3,rt0,rt7,rt0,rt158,rt3,rt7,rt3,rt3,rt2,rt0,rt1,rt3,rt2,rt0,rt5,rt1011,rt295,rt0,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt0,rt0,rt89,rt79,rt79,rt79,rt89,rt79,rt79,rt79,rt89,rt79,rt33,rt132,rt132,rt131,rt145],
quote90 11937 105120837163 5156226672 138430738 1927350 0 0 0 0 0 0 [rt2,rt0,rt2,rt1,rt2,(164998276,1592763),rt0,(115686914,2325782),rt2,rt2,(204994211,1249617),rt3,rt5,rt1,rt3,rt0,rt2,rt5,rt0,(93573799,2910679),(64851544,4260763),rt5,(202278710,1266664),rt1012,rt1013] [rt69,rt69,rt69,rt69,rt69,rt69,rt1014,rt1014,rt1,rt1,rt659,rt159,rt159,rt159,rt659,rt159,rt159,rt159,rt659,rt159,rt159,rt1015,rt1015,rt1012,rt1013],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt1,rt8,rt6,rt6,rt3,rt85,rt3,rt7,rt7,rt3,rt6,rt2,rt0,rt3,rt1,rt6,rt2,rt2,rt0,(94147884,2890783),rt295,rt0,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt2,rt8,rt33,rt33,rt33,rt3,rt33,rt33,rt33,rt6,rt33,rt33,rt132,rt132,rt131,rt145],
quote90 11937 109825782099 4916444534 188054619 1384547 0 0 0 0 0 0 [rt6,rt6,rt7,rt7,rt1,rt3,rt1,rt7,rt3,rt2,rt0,rt3,rt6,rt2,rt8,rt3,rt7,rt3,rt14,(107351723,2522258),(69825789,3945171),rt5,rt1,(143113489,1856789),rt130] [rt664,rt664,rt664,rt664,rt664,rt664,(87978466,3104597),(87978466,3104597),rt1,rt0,(154900685,1708146),rt380,rt380,rt380,(154900685,1708146),rt380,rt380,rt380,(154900685,1708146),rt380,rt380,(121651902,2211182),(121651902,2211182),(143113489,1856789),rt130],
quote90 11937 122019794955 1772367230 228886242 1114613 0 0 0 0 0 0 [rt5,rt1,rt13,rt1,rt1,rt0,rt3,(181574256,1438254),rt0,rt1,rt5,rt0,rt2,rt0,rt0,rt13,rt1,rt0,rt1,(118688503,2268115),(82257359,3331855),(314505937,767075),(212603940,1206618),(145054814,1827537),(144982986,1828619)] [rt665,rt665,rt665,rt665,rt665,rt665,(115556512,2328287),(115556512,2328287),rt0,rt0,(182478731,1430758),rt381,rt381,rt381,(182478731,1430758),rt381,rt381,rt381,(182478731,1430758),rt381,rt381,(126023201,2127200),(126023201,2127200),(145054814,1827537),(144982986,1828619)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt1,rt3,rt6,rt141,rt2,rt339,rt2,rt2,rt0,rt0,rt0,rt0,rt1,rt7,rt0,rt2,rt1,(92679649,2941667),rt295,rt0,rt337,rt131,rt145] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt2,rt6,rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt33,rt89,rt33,rt33,rt132,rt132,rt131,rt145],
quote90 11937 104680363427 5698256442 143513282 1850765 0 0 0 0 0 0 [rt2,rt0,rt3,rt5,rt0,(171056257,1525422),(241762810,1041852),(119389013,2254657),rt1,rt5,rt1,rt5,rt1,rt5,rt5,rt1,rt2,rt2,rt1,(94984952,2863393),(66136485,4174950),rt5,(203040944,1260654),(142537364,1865470),(143260712,1854571)] [rt666,rt666,rt666,rt666,rt666,rt666,(79794159,3436437),(79794159,3436437),(222616497,1150041),rt1,(146716378,1802500),rt529,rt529,rt529,(146716378,1802500),rt529,rt529,rt529,(146716378,1802500),rt529,(82432530,3324707),(119739065,2247931),(120354636,2236105),(142537364,1865470),(143260712,1854571)],
quote90 11937 108684648545 3081038499 156120100 1694212 0 0 0 0 0 0 [rt5,rt0,rt0,rt2,rt5,(186082566,1400891),rt0,(128571757,2078237),rt3,rt0,(215753720,1188819),rt1,rt2,rt1,rt0,rt5,rt1,rt1,rt1,(98485198,2761864),(68619339,4020312),rt1,(204513788,1252332),(142925089,1859628),(143525967,1850574)] [rt667,rt667,rt667,rt667,rt667,rt667,(85302093,3207600),(85302093,3207600),rt0,rt1,(152224312,1738728),rt530,rt530,rt530,(152224312,1738728),rt530,rt530,rt530,(152224312,1738728),rt530,(85527160,3198415),(121227679,2219332),(121227679,2219332),(142925089,1859628),(143525967,1850574)],
quote90 11937 104593446846 2210211345 134157803 1991736 0 0 0 0 0 0 [rt5,rt5,rt5,(239857964,1052616),rt1,(159905283,1650959),(227963480,1119827),(112574529,2397651),rt13,rt1,rt2,rt0,rt0,rt0,rt3,rt5,rt2,rt3,rt1,(92387431,2951795),(64293967,4300041),rt5,(201947952,1269405),(142249635,1869806),(143063866,1857537)] [rt668,rt668,rt668,rt668,rt668,rt668,(75706739,3630447),(75706739,3630447),rt1,(216414550,1185085),(142628958,1864090),rt531,rt531,rt531,(142628958,1864090),rt531,rt531,rt531,(142628958,1864090),rt531,(80136015,3420211),(119706753,2248552),(119706753,2248552),(142249635,1869806),(143063866,1857537)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt3,rt0,rt1,rt2,rt1,rt2,rt1,rt1018,rt3,rt0,(207197405,1237168),rt0,rt0,rt2,rt2,rt1,rt1,rt0,rt2,(94579492,2875824),(65848877,4192863),rt5,(202870334,1261761),(142492451,1866147),(143229985,1855034)] [rt30,rt30,rt30,rt30,rt30,rt30,rt382,rt382,rt2,rt0,(146078352,1812114),rt532,rt532,rt532,(146078352,1812114),rt532,rt532,rt532,(146078352,1812114),rt532,(82074056,3339336),(119691588,2248844),(120253505,2238048),(142492451,1866147),(143229985,1855034)]]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16967179452250974,35438175163188304,30794171122991820,43022842148127744,25626843164654216,39347529303228464,37554525833292656,45032887286065504⟩,⟨16967179183232822,32039994980056580,26369533519336596,37978497129102080,22766061133502848,35243088825174056,31303551549006424,40316727053619360⟩,⟨10262406484265424,24224955034992032,23051055026224616,30379667065501216,20705561527446012,28395895306588416,26474040917496312,32834044248998540⟩,⟨10262402457871900,22779704755102244,23051050999831092,29621087406972044,19216179547651664,27599874274985416,26474036891102788,32175724088291628⟩,⟨7875889584759575,21187479946560084,21888442227150616,28094647386448496,17475050643779324,25987943588676684,25380902590798052,30706638527423060⟩,⟨7018609097257427,21187479749822252,19085931501934580,26713213701732980,16384236690334700,25442436159880152,23264072856619892,29416344156435616⟩,⟨5554474095734655,18550667715232356,19085927234526032,25293782477859708,15346963810683414,23356248123117348,22942673100389396,28042362169124152⟩,⟨5554473604882979,18550667224380680,17394495101325432,24450892641679612,14530922510252674,22955782598275256,21609982794407888,27206122024118124⟩,⟨596059260594705,16967060444624784,15147091199461864,23282490221339972,10963090749901588,21823330736504204,19591993843506676,25915251861748388⟩,⟨596056384323689,15122437716632070,15147088323190848,22365822666547476,10963087873630572,20599638847658248,19591990967235660,25202769208774080⟩,⟨596056002590481,15122437334898862,15147087941457640,22365822284814268,10963087491897364,20599638465925040,19591990585502452,25202768827040872⟩,⟨260680323578015,13323928598338928,15147083560326364,21472069842124552,10888851951462172,19406537297533192,19591986204371176,24508096663623888⟩,⟨260673674758019,13323921949518932,12666009705381644,20114039652673620,10101573330206314,18955967041365472,17735868478237852,23395327122841976⟩,⟨260673505670174,7975562885329699,7703875124044351,13429024096361622,6165213298939151,12388704213670228,11890840199580176,16639163974180704⟩,⟨7930926466,4511351159187024,3919248673970904,8430591902231462,4590669240462702,9149214979124282,8509909983507140,13068455722168720⟩]
private theorem credit : claim92 p_31_11_1_0_0 mn introIndices startCap (flat92 46228934140538712) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg 46228934140538712 ≤ 88421813648580646 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 vx1 88421813648580646 := approve _ lg mn tickets _ success 46228934140538712 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_11_1_0_0 88421813648580646 ≤ 92019098433846347 := by decide +kernel
end p_31_11_1_0_0_v
namespace p_31_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![733228679113,91019527762,10585024499,0],
![0,0,7595773474,0],
vx0,
vx19,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1165880293989,5045426331,124368312],
![14764453557401,0,158837760351,1707542995],
![0,0,12756168351,0],
![27564707872140,0,0,0],
![22909134300221,128797623756,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187244,105684797752,17927268847,480101282]
  | some i => match i.val with
    | 1 => ![339162325804,51041102788,8669967115,546763224]
    | 3 => ![738978223027,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541634,332517888]
    | 5 => ![1347123775873,103893811081,15386824305,567558638]
    | 7 => ![1347123775873,103893811081,15573434493,562667717]
    | 9 => ![1374234340873,104752391415,18043814994,551361150]
    | 10 => ![1347123775873,103893811081,15386824305,567558638]
    | 12 => ![1391829816873,104878185519,18314448360,544395832]
    | 13 => ![1347123775873,103893811081,16578821642,562667717]
    | 15 => ![1514378047044,106040377212,19926149247,498376424]
    | 16 => ![2055777326747,114936518152,23481045174,382100982]
    | 17 => ![1347123775873,103893811081,15954821747,562667717]
    | 18 => ![1427731245873,104710965792,17954719172,530184312]
    | 23 => ![1522839418873,105145484416,17393840944,495573102]
    | 24 => ![1342911486873,103894683752,15338711997,570186410]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt294,rt0,rt298,rt244,rt245,rt375,rt330,rt0,rt5,rt669,rt5,rt1,rt5,rt898,rt2,rt0,rt0,rt1,rt512,rt513,rt1,rt611,rt108,rt109] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt670,rt670,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt229,rt229,rt108,rt109],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt909,rt2,rt522,rt331,rt332,rt333,rt334,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt5,rt2,rt0,rt1,(80183134,3417974),(44199318,6314418),rt1,(193185110,1342028),rt1019,rt1020] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,(148775632,1778136),rt2,rt340,rt114,rt114,rt114,rt340,rt114,rt114,rt114,rt340,rt114,(72480912,3799885),rt1021,rt1021,rt1019,rt1020],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,rt3,rt0,rt0,rt915,rt246,rt0,rt336,rt0,rt0,rt514,rt1,rt0,rt1,rt1,rt0,rt1,rt1,rt0,rt515,(41515334,6732604),(310194111,782235),(191592956,1355223),rt1022,rt1023] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,rt671,rt671,rt341,rt37,rt37,rt37,rt341,rt37,rt37,rt37,rt341,rt37,(68079543,4053932),rt1024,rt1024,rt1022,rt1023],
quote90 11937 103892927116 5473535719 130396745 2048409 0 0 0 0 0 0 [rt3,rt7,rt6,rt2,rt7,rt290,rt0,rt158,rt6,rt1,rt2,rt0,rt7,rt1,rt2,rt7,rt3,rt2,rt3,rt192,rt189,rt5,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt2,rt2,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt190,rt135,rt135,rt133,rt134],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt0,rt64,rt0,rt338,rt0,rt0,rt2,rt1,rt2,rt5,rt1,rt3,rt0,rt1,rt0,(85083919,3216503),rt189,rt5,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt247,rt247,rt40,rt115,rt115,rt115,rt40,rt115,rt115,rt115,rt40,rt115,rt190,rt135,rt135,rt133,rt134],
quote90 11937 104751596542 5338423367 152913615 1730852 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt0,(182260696,1432565),rt1,(126236170,2123109),rt1,rt5,rt0,rt13,rt1,rt13,rt5,rt3,rt1,rt1,rt1,(90896579,3003463),(47880992,5816987),rt5,(195369100,1323928),rt1025,rt1026] [rt147,rt147,rt147,rt147,rt147,rt147,rt672,rt672,rt673,rt673,rt343,rt96,rt96,rt96,rt343,rt96,rt96,rt96,rt343,rt96,rt96,rt1027,rt1027,rt1025,rt1026],
quote90 11937 103892927116 5796425388 130396745 2048409 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt1,rt7,rt0,rt158,rt0,rt14,rt0,rt7,rt3,rt1,rt1,rt0,rt0,rt0,rt0,rt192,rt189,rt2,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt247,rt247,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt190,rt135,rt135,rt133,rt134],
quote90 11937 104877388752 5165478642 155207119 1704644 0 0 0 0 0 0 [rt2,rt1,rt2,rt3,rt0,rt0,rt0,(127906746,2091013),rt2,rt2,(200524185,1281205),rt1,rt5,rt2,rt5,rt2,rt0,rt5,rt2,(91533363,2981394),(48216426,5777141),rt1,(195568082,1322279),rt1028,rt1029] [rt148,rt148,rt148,rt148,rt148,rt148,rt674,rt674,rt1030,rt2,rt344,rt97,rt97,rt97,rt344,rt97,rt97,rt97,rt344,rt97,rt97,rt1031,rt1031,rt1028,rt1029],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt6,rt6,rt3,rt85,rt3,rt523,rt3,rt0,rt3,rt6,rt1,rt7,rt1,rt7,rt2,rt0,rt0,(87449536,3122928),rt189,rt1,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt6,rt8,rt116,rt116,rt116,rt40,rt116,rt116,rt116,rt40,rt116,rt190,rt135,rt135,rt133,rt134],
quote90 11937 106039565304 5062351739 168865600 1548572 0 0 0 0 0 0 [rt6,rt7,rt2,rt3,rt1,rt0,rt2,rt8,rt2,rt2,rt0,rt2,rt8,rt3,rt8,rt2,rt3,rt3,rt7,(95325601,2853512),(50552637,5504092),rt5,(196953936,1310794),(133907744,1995504),(138269011,1929787)] [rt248,rt248,rt248,rt248,rt248,rt248,rt1032,rt1032,(170161009,1533769),(170161009,1533769),rt675,rt201,rt201,rt201,rt675,rt201,rt201,rt201,rt675,rt201,(82899498,3305650),(116746498,2305425),(116746498,2305425),(133907744,1995504),(138269011,1929787)],
quote90 11937 114935728523 2194898752 198991836 1293904 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt0,rt2,rt1,(159799318,1652170),rt0,rt0,rt1,rt3,rt0,rt2,rt2,rt1,rt3,rt0,rt0,(103690061,2610889),(60873654,4548659),rt1,(203076423,1260454),(135519483,1971218),(139371657,1913172)] [rt249,rt249,rt249,rt249,rt249,rt249,rt1033,rt1033,rt0,rt0,rt676,rt202,rt202,rt202,rt676,rt202,rt202,rt202,rt676,rt202,(99824573,2723013),(120375666,2235701),(120375666,2235701),(135519483,1971218),(139371657,1913172)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt0,rt7,rt7,rt2,rt3,rt339,rt2,rt0,rt3,rt1,rt3,rt3,rt1,rt3,rt2,rt0,rt1,(85981301,3179881),rt189,rt2,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt6,rt6,rt40,rt117,rt117,rt117,rt40,rt117,rt117,rt117,rt40,rt117,rt190,rt135,rt135,rt133,rt134],
quote90 11937 104710184171 5697266398 152158565 1739480 0 0 0 0 0 0 [rt2,rt0,rt1,rt5,rt2,rt3,rt1,(125686195,2133675),rt1,rt5,rt0,rt5,rt1,rt1,rt1,rt5,rt2,rt3,rt1,(90686942,3010729),(48900834,5695841),rt1,(195974077,1318914),(133649797,1999391),(138092541,1932446)] [rt250,rt250,rt250,rt250,rt250,rt250,rt1034,rt1034,rt1035,rt1035,rt677,rt203,rt203,rt203,rt677,rt203,rt203,rt203,rt677,rt203,(80190764,3417612),(116165676,2316584),(116165676,2316584),(133649797,1999391),(138092541,1932446)],
quote90 11937 105144693629 3276149877 147405361 1793793 0 0 0 0 0 0 [rt5,rt0,rt1,rt0,(238271750,1061579),rt0,rt1,(122223984,2200191),rt2,rt1,(195778786,1320533),rt1,rt1,rt1,rt0,rt1,rt3,rt1,rt1,(89367228,3056466),(50713937,5486653),rt5,(197049620,1310001),(133932933,1995125),(138286244,1929528)] [rt251,rt251,rt251,rt251,rt251,rt251,rt1036,rt1036,rt0,rt2,rt678,rt204,rt204,rt204,rt678,rt204,rt204,rt204,rt678,rt204,(83164008,3294855),(116803216,2304335),(116803216,2304335),(133932933,1995125),(138286244,1929528)],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [rt5,rt1,rt5,rt1016,rt910,rt526,rt911,rt912,rt5,rt1,(185185338,1408327),rt0,rt0,rt1,rt1,rt5,rt0,rt2,rt1,(84531631,3239042),(47283868,5894592),rt5,(195014883,1326864),(133397290,2003196),(137919792,1935049)] [rt44,rt44,rt44,rt44,rt44,rt44,rt296,rt296,rt1037,rt1037,rt679,rt205,rt205,rt205,rt679,rt205,rt205,rt205,rt679,rt205,(77539158,3543471),(115597104,2327507),(115597104,2327507),(133397290,2003196),(137919792,1935049)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt2,rt0,rt0,rt913,rt0,rt2,(198528414,1297745),rt2,rt1,rt0,rt2,rt0,rt2,rt1,rt0,(90622353,3012967),(51604243,5390397),rt1,(197577755,1305624),(134071964,1993030),(138381359,1928094)] [rt20,rt20,rt20,rt20,rt20,rt20,rt297,rt297,(173700732,1503506),rt2,rt680,rt206,rt206,rt206,rt680,rt206,rt206,rt206,rt680,rt206,(84623990,3235273),(117116273,2298321),(117116273,2298321),(134071964,1993030),(138381359,1928094)]]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905544145855856,37376539856793192,32732535816596704,44961206841732624,27565207858259100,41285893996833360,39492890526897544,46971251979670392⟩,⟨18905543916341900,33978359713165660,28307898252445676,39916861862211168,24704425866611928,37181453558283136,33241916282115504,42255091786728432⟩,⟨12210645120060556,26162179719727912,24989419751508732,32318031790785332,22643926252730132,30334260031872536,28412405642780428,34772408974282672⟩,⟨12210636236725152,24718064623444484,24989410868173328,31559447275314284,21157146518706916,29538234143327656,28412396759445024,34114083956633880⟩,⟨9814236792608814,23127083131284488,23827687063228116,30033108774013652,19413397851628548,27926716745432624,27319249798647272,32645024457900188⟩,⟨8953738352173870,23127082590033804,21024996467853572,28651903104217136,18322583553671076,27381303293483288,25202501322522476,31354832911662940⟩,⟨7503575970911932,20489432930513148,21024987103719404,27232536675468224,17288084203977862,25295013338398136,24881145431106084,29980856281622788⟩,⟨7503575727698636,20489432687299852,19334810468905176,26389648464135544,16472708274675736,24894548061194424,23548912362368712,29144669236642156⟩,⟨2534592444307772,19501660935108492,17644615100752612,25372589973046636,12901623933614594,23762148733730888,21531161346223548,27853873697775756⟩,⟨2534592312100272,17589878437740348,17644614968545112,24501832108749668,12901623801407094,22538427497284932,21531161214016048,27141455272435612⟩,⟨2534592175478724,17589878301118800,17644614831923564,24501831972128120,12901623664785546,22538427360663384,21531161077394500,27141455135814064⟩,⟨2199353819011262,15725873300615956,17644597637452348,23652825988869672,12827525446895422,21345282089559672,21531143882923284,26446830105538520⟩,⟨2199352119504938,15725871601109632,15070388634872510,22331665507987728,12040251774953234,20929027887168628,19709416853273564,25354725596303768⟩,⟨2199351537076080,10050614902607464,9921973446296622,15690386302786854,8103891330345056,14449005004168580,13953839522228594,18721333790009024⟩,⟨3140893172,4749439372348933,4781364700884775,9530800932340536,5582571914775976,10382491334817722,10363933474767578,15163852894809326⟩]
private theorem credit : claim92 p_31_11_8_0_0 mn introIndices startCap (flat92 48167300103141656) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg 48167300103141656 ≤ 86798566464373814 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 vx1 86798566464373814 := approve _ lg mn tickets _ success 48167300103141656 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_11_8_0_0 86798566464373814 ≤ 90577662509494883 := by decide +kernel
end p_31_11_8_0_0_v
namespace p_31_11_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![733228679113,0,10585024499,0],
![0,0,7595773474,0],
![0,91019527762,0,0],
vx19,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,179287284992,3767177331,124368312],
![14764453557401,564644012038,157757934869,1669803288],
![0,0,15114242834,0],
![27564707872140,550746620716,0,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543552774,104553439000,16762255191,538397264]
  | some i => match i.val with
    | 1 => ![339162325804,51041128462,8669967115,546763224]
    | 3 => ![738978223027,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541546,332517888]
    | 5 => vx14
    | 7 => ![1347123775873,103893628685,15573434493,562668849]
    | 9 => ![1374234340873,104752391415,18043814994,557203869]
    | 10 => vx14
    | 12 => ![1391829816873,104878185519,18314448611,553657579]
    | 13 => ![1347123775873,103893624761,16578821642,562668849]
    | 15 => ![1682046659873,108700591470,22677648574,495165704]
    | 16 => ![2301614518873,121244262416,28540458097,370292789]
    | 17 => ![1347123775873,103893618040,15954821747,562668849]
    | 18 => ![1486451497374,104725274224,16978221429,534586489]
    | 23 => ![1627311996774,106390945894,18587125547,506197389]
    | 24 => ![1393916109990,104119231344,15921285173,553238159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt294,rt2,rt298,rt244,rt245,rt375,rt330,rt0,rt5,rt669,rt5,rt2,rt5,rt898,rt1,rt0,rt1,rt2,rt512,rt513,rt5,rt611,rt108,rt109] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt670,rt670,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt229,rt229,rt108,rt109],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt909,rt1,rt522,rt331,rt332,rt333,rt334,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt13,rt2,rt3,rt0,(80183134,3417974),(44199318,6314418),rt5,(193185110,1342028),rt1019,rt1020] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,rt3,rt2,rt340,rt114,rt114,rt114,rt340,rt114,rt114,rt114,rt340,rt114,(72480912,3799885),rt1021,rt1021,rt1019,rt1020],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,(191653009,1354725),rt0,rt0,rt2,rt246,rt0,rt336,rt1,rt0,rt514,rt1,rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt515,(41515334,6732604),rt5,(191592956,1355223),rt1022,rt1023] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,rt671,rt671,rt341,rt37,rt37,rt37,rt341,rt37,rt37,rt37,rt341,rt37,(68079543,4053932),rt1024,rt1024,rt1022,rt1023],
quote90 11937 103892927116 5473535719 130396745 2048409 0 0 0 0 0 0 [rt2,rt7,rt0,rt3,rt6,rt290,rt1,rt7,rt6,rt2,(185433339,1406271),rt1,rt7,rt0,rt2,rt3,rt6,rt6,rt3,rt192,rt189,rt5,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt247,rt3,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt190,rt135,rt135,rt133,rt134],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt1,rt64,rt0,rt338,rt2,rt2,(186395247,1398299),rt5,rt3,rt5,rt1,rt0,rt2,rt0,rt1,(85083919,3216503),rt189,rt5,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt247,rt247,rt40,rt115,rt115,rt115,rt40,rt115,rt115,rt115,rt40,rt115,rt190,rt135,rt135,rt133,rt134],
quote90 11937 104751596542 5338423367 152913615 1730852 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt2,(182260696,1432565),rt0,(126236170,2123109),rt1,rt13,(199129168,1292766),rt5,rt3,rt1,rt5,rt3,rt5,rt1,rt5,(90896579,3003463),(47880992,5816987),rt5,(195369100,1323928),rt1025,rt1026] [rt147,rt147,rt147,rt147,rt147,rt147,rt672,rt672,rt673,rt673,rt343,rt96,rt96,rt96,rt343,rt96,rt96,rt96,rt343,rt96,rt96,rt1027,rt1027,rt1025,rt1026],
quote90 11937 103892927116 5796425388 130396745 2048409 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt0,rt3,rt3,rt158,rt2,rt14,(185433339,1406271),rt2,rt0,rt0,rt0,rt0,rt0,rt3,rt2,rt192,rt189,rt1,rt2,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt2,rt247,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt190,rt135,rt135,rt133,rt134],
quote90 11937 104877388752 5165478642 155207119 1704644 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt2,rt2,(127906746,2091013),rt1,rt0,(200524185,1281205),rt5,rt1,rt0,rt1,rt2,rt3,rt5,rt2,(91533363,2981394),(48216426,5777141),(316629947,759607),(195568082,1322279),rt1028,rt1029] [rt148,rt148,rt148,rt148,rt148,rt148,rt674,rt674,rt2,rt1030,rt344,rt97,rt97,rt97,rt344,rt97,rt97,rt97,rt344,rt97,rt97,rt1031,rt1031,rt1028,rt1029],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt2,rt3,rt2,rt85,rt6,rt523,rt6,rt1,rt7,rt2,rt2,rt2,rt0,rt6,rt3,rt2,rt1,(87449536,3122928),rt189,rt0,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt6,rt40,rt116,rt116,rt116,rt40,rt116,rt116,rt116,rt40,rt116,rt190,rt135,rt135,rt133,rt134],
quote90 11937 108699778550 4959836669 192183392 1350330 0 0 0 0 0 0 [rt3,rt3,rt3,rt7,rt3,rt2,rt2,rt3,rt2,rt2,rt3,rt3,rt7,rt0,rt3,rt2,rt3,rt2,rt6,(101799717,2665721),(53749003,5170101),rt1,(198850039,1295080),(134406891,1987983),(138610495,1924642)] [rt681,rt681,rt681,rt681,rt681,rt681,(88227568,3095964),(88227568,3095964),(180920031,1443676),rt2,(119236140,2257594),rt533,rt533,rt533,(119236140,2257594),rt533,rt533,rt533,(119236140,2257594),rt533,(88141108,3098960),(117870433,2283832),(117870433,2283832),(134406891,1987983),(138610495,1924642)],
quote90 11937 121243474589 1818671119 241868217 1041257 0 0 0 0 0 0 [rt5,rt0,rt1,rt1,rt3,rt0,rt0,(191030262,1359886),rt3,rt0,rt1,rt2,rt2,rt3,rt0,rt5,rt1,rt1,rt2,(115594563,2327556),(65560194,4210842),rt1,(205856505,1244745),(136251337,1960190),(139872344,1905628)] [rt682,rt682,rt682,rt682,rt682,rt682,(114429371,2353398),(114429371,2353398),rt0,rt1,(145437942,1821764),rt534,rt534,rt534,(145437942,1821764),rt534,rt534,rt534,(145437942,1821764),rt534,(107509865,2518485),(122023589,2204041),(122023589,2204041),(136251337,1960190),(139872344,1905628)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt7,rt2,rt8,rt3,rt141,rt0,rt339,rt2,rt3,rt8,rt1,rt1,rt2,rt0,rt2,rt1,rt1,rt2,(85981301,3179881),rt189,rt1,rt342,rt133,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt6,rt6,rt40,rt117,rt117,rt117,rt40,rt117,rt117,rt117,rt40,rt117,rt190,rt135,rt135,rt133,rt134],
quote90 11937 104724490399 5696791434 143883160 1845192 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt0,rt2,(242308381,1038769),(119658431,2249481),rt5,rt5,rt2,rt1,rt0,rt1,rt0,rt5,rt0,rt2,rt2,(88389300,3090358),(50020256,5562867),rt5,(196638124,1313411),(133824607,1996757),(138212134,1930644)] [rt683,rt683,rt683,rt683,rt683,rt683,(79955759,3428767),(79955759,3428767),(168369005,1554246),(168369005,1554246),(110964331,2436068),rt535,rt535,rt535,(110964331,2436068),rt535,rt535,rt535,(110964331,2436068),rt535,(82026465,3341278),(116559297,2309021),(116559297,2309021),(133824607,1996757),(138212134,1930644)],
quote90 11937 106390056293 3207509335 157517941 1678239 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt5,rt2,rt1,(129589938,2060566),rt1,rt1,(201929737,1269556),rt0,rt2,rt3,rt1,rt5,rt0,rt3,rt0,(92174957,2959159),(52705563,5272300),(317060716,758093),(198231064,1300209),(134243947,1990438),(138499019,1926321)] [rt684,rt684,rt684,rt684,rt684,rt684,(85912812,3182676),(85912812,3182676),(177407792,1472784),rt0,(116921383,2302065),rt536,rt536,rt536,(116921383,2302065),rt536,rt536,rt536,(116921383,2302065),rt536,(86430006,3161570),(117503529,2290881),(117503529,2290881),(134243947,1990438),(138499019,1926321)],
quote90 11937 104118448381 2241158058 134926074 1980160 0 0 0 0 0 0 [rt5,rt5,rt5,(241231539,1044854),(218099753,1175563),(160821000,1640496),(229096679,1113424),(113134133,2384300),rt5,rt0,(188188293,1383439),rt1,rt0,rt0,rt2,rt5,rt0,rt2,rt0,(85902391,3183102),(48256199,5772416),rt1,(195591676,1322083),(133549130,2000908),(138023671,1933484)] [rt685,rt685,rt685,rt685,rt685,rt685,(76042398,3614515),(76042398,3614515),(162431161,1622097),(162431161,1622097),(107050969,2529433),rt537,rt537,rt537,(107050969,2529433),rt537,rt537,rt537,(107050969,2529433),rt537,(79133650,3467788),(115939004,2320939),(115939004,2320939),(133549130,2000908),(138023671,1933484)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt1038,rt2,rt1018,rt2,rt1,(192523190,1347514),rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt2,(87881144,3107970),(49659802,5605685),rt1,(196424301,1315183),(133768318,1997605),(138173625,1931225)] [rt30,rt30,rt30,rt30,rt30,rt30,rt382,rt382,(167155712,1568110),rt2,(110164705,2455145),rt207,rt207,rt207,(110164705,2455145),rt207,rt207,rt207,(110164705,2455145),rt207,(81435370,3365401),(116432552,2311456),(116432552,2311456),(133768318,1997605),(138173625,1931225)]]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966808476369190,35437804187306520,30793800147110032,43022471172245952,25626472188772432,39347158327346688,37554154857410880,45032516310183728⟩,⟨16966808246855230,32039624043678992,26369162582959000,37978126192724496,22765690197125256,35242717888796468,31303180612628832,40316356117241760⟩,⟨10271909458398858,24223444058066208,23050684089847024,30379296129123628,20705190591068420,28395524370210832,26473669981118736,32833673312620976⟩,⟨10271906068284870,22779334455004196,23050680699733036,29620717106873988,19218416350266640,27599503974887368,26473666591004748,32175353788193596⟩,⟨7875519175278484,21188365513954152,21888969445897776,28094391156683312,17474680234298220,25987999128102292,25380532181316948,30706306840569856⟩,⟨7015020734843464,21188364972703472,19086278850523216,26713185486886780,16383865936340734,25442585676152944,23263783705192128,29416115294332588⟩,⟨5564864117097648,18550721076698872,19086275249905120,25293824821653936,15349372350163590,23356301484583864,22942433577291808,28042144427808508⟩,⟨5564863865020040,18550720824621264,17396098606226580,24450936601456948,14533996411997152,22955836198515840,21610200499690120,27205957373963580⟩,⟨595894530122859,16945463754212156,15006867114888320,23244501491159356,10962926019429662,21823450819545948,19592463432038608,25915175783590824⟩,⟨595892236473079,15103256477566400,15006864821238540,22316315042436784,10962923725779882,20599727421657712,19592461138388824,25202755196808400⟩,⟨595892008060831,15103256249154152,15006864592826292,22316314814024536,10962923497367634,20599727193245464,19592460909976576,25202754968396152⟩,⟨260667334022737,13307102878691238,15006861080784456,21411331750786728,10888838961906890,19406595604571132,19592457397934740,24508143620549992⟩,⟨260666402848585,13307101947517086,12549161191816684,20060626007596660,10101566058296876,18954780397405880,17727579897624642,23391421080852248⟩,⟨260666103544503,7965626225939305,7633762976925363,13377418254083580,6165205896813476,12384307200716546,11859809628323818,16616300527512250⟩,⟨530787174,4487897140814246,3919241273831612,8407137883858684,4590661840323410,9125760960751504,8509902583367848,13045001703795942⟩]
private theorem credit : claim92 p_31_11_9_0_0 mn introIndices startCap (flat92 46228570158186776) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg 46228570158186776 ≤ 84854639610832928 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 vx1 84854639610832928 := approve _ lg mn tickets _ success 46228570158186776 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_11_9_0_0 84854639610832928 ≤ 88451924396098629 := by decide +kernel
end p_31_11_9_0_0_v
namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1247399851,18300660572,1899896315,321836353],
vx0,
![759727864631,0,5352143362,0],
![0,0,10201686190,0],
![0,116680738679,0,0],
![0,0,0,1245109454],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,746467212047,4541742839,135000519],
![14939531654485,0,160361127182,1363770648],
vx0,
![27564707872140,419420842240,14429320568,0],
![22909134300221,138089461544,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905133677,113495428346,16762258358,533578872]
  | some i => match i.val with
    | 1 => ![339162329398,51041091099,8669967037,546763207]
    | 3 => ![738601170142,59411246451,13243075953,268281161]
    | 4 => ![603370988662,54961492473,11187855245,342906949]
    | 5 => ![1614577601006,113975479088,15386827405,562669092]
    | 7 => ![1614577601006,113864062448,15573434421,562669092]
    | 9 => ![1668695545672,113569189182,19916507077,551761042]
    | 10 => ![1614577601006,113975479088,15386827405,562669092]
    | 12 => ![1688335545672,113606363371,20218585821,547803157]
    | 13 => ![1614577601006,113673906740,16578821881,562669092]
    | 15 => ![1971921433672,116704778505,24580351964,490646227]
    | 16 => ![2752908488672,131317061188,33683256493,333240092]
    | 17 => ![1614577601006,113673917774,15954821771,562669092]
    | 18 => ![1753245745672,113631753966,18153810594,534719757]
    | 23 => ![1941333323753,115186024730,22105080071,496810762]
    | 24 => ![1749101772143,113624348456,18139580596,535555467]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt686,rt2,rt283,rt284,rt285,(140806217,1891556),(69533905,3963350),rt0,rt5,(138238780,1930243),rt5,rt0,rt0,(221639058,1155564),rt0,(176436348,1480834),rt0,(237330306,1066899),rt1039,rt1040,rt5,rt611,rt108,rt109] [rt22,rt22,rt22,rt22,rt22,rt22,(49842837,5583942),(49842837,5583942),(93351829,2918372),(93351829,2918372),rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt229,rt229,rt108,rt109],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt1,rt1,rt1,(190927540,1360738),(140784924,1891877),(197970078,1302372),(97762972,2782813),rt5,rt1,rt2,rt0,rt0,rt1,rt2,rt5,rt1,rt0,rt0,(73862164,3724438),(40854511,6842634),(310101507,782561),(193180846,1342063),(132914481,2010471),(137589486,1940027)] [rt687,rt687,rt687,rt687,rt687,rt687,(70077831,3931148),(69859223,3943089),(114737352,2346050),(114737352,2346050),(108564552,2493322),rt538,rt538,rt538,(108564552,2493322),rt538,rt538,rt538,(108564552,2493322),rt538,(66995881,4121424),(114509960,2351475),(114509960,2351475),(132914481,2010471),(137589486,1940027)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt328,rt0,rt1,rt0,rt2,rt186,(172279819,1515282),(85076425,3216809),rt1,rt2,(151217585,1750232),rt0,rt2,rt1,rt0,rt13,(193001402,1343550),rt2,rt0,(69026351,3994962),(38276535,7313524),rt5,(191651576,1354737),(132511903,2016537),(137314068,1944177)] [rt9,rt9,rt9,rt9,rt9,rt9,(60983935,4539934),(60983935,4539934),(107497268,2518785),(107497268,2518785),(101713980,2668208),rt539,rt539,rt539,(101713980,2668208),rt539,rt539,rt539,(101713980,2668208),rt539,(62768349,4407512),(113603469,2373103),(113603469,2373103),(132511903,2016537),(137314068,1944177)],
quote90 11937 113974690162 5115525041 130396771 2048409 0 0 0 0 0 0 [rt7,rt7,rt8,rt3,rt3,rt329,rt1,(106708119,2537613),rt2,rt0,rt2,rt0,rt7,rt2,rt7,rt3,rt3,rt2,rt6,(77271843,3556159),rt916,rt5,rt1041,rt299,rt300] [rt4,rt4,rt4,rt4,rt4,rt4,rt1042,rt1042,rt345,rt345,rt208,rt209,rt209,rt209,rt208,rt209,rt209,rt209,rt208,rt209,rt917,rt301,rt301,rt299,rt300],
quote90 11937 113863252783 5368151420 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt3,rt3,rt0,rt64,rt0,(107860014,2510131),rt3,rt0,(170243056,1532832),rt5,rt0,rt1,rt0,rt0,rt2,rt1,rt2,(77710919,3535318),rt916,rt1,rt1041,rt299,rt300] [rt4,rt4,rt4,rt4,rt4,rt4,(77315534,3554085),(77315534,3554085),rt345,rt345,rt208,rt540,rt540,rt540,rt208,rt540,rt540,rt540,rt208,rt540,rt917,rt301,rt301,rt299,rt300],
quote90 11937 113568390281 5016902288 168783886 1549505 0 0 0 0 0 0 [rt0,rt0,rt6,rt2,rt2,(201176775,1275797),rt1,(134669104,1984032),rt0,rt0,rt0,rt5,rt1,rt5,rt5,rt3,(245856757,1018719),rt0,rt5,(87929913,3106279),(46318260,6020086),rt1,(196421973,1315202),(133767705,1997614),(138173206,1931231)] [rt688,rt688,rt688,rt688,rt688,rt688,(84596900,3236379),(84596900,3236379),(130081951,2053152),(130081951,2053152),(123083621,2183676),rt383,rt383,rt383,(123083621,2183676),rt383,rt383,rt383,(123083621,2183676),rt383,rt383,(116431172,2311483),(116431172,2311483),(133767705,1997614),(138173206,1931231)],
quote90 11937 113974690162 5468401649 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt3,rt0,rt0,rt7,rt2,(106708119,2537613),rt0,rt6,rt2,rt7,rt3,rt0,rt1,rt0,rt0,rt0,rt0,(77271843,3556159),rt916,rt2,rt0,rt299,rt300] [rt4,rt4,rt4,rt4,rt4,rt4,rt1042,rt1042,rt345,rt345,rt208,rt209,rt209,rt209,rt7,rt209,rt209,rt209,rt208,rt209,rt917,rt301,rt301,rt299,rt300],
quote90 11937 113605559192 4833774819 171343876 1523039 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt1,rt1,(136533788,1955934),rt1,rt0,(194187136,1333724),rt0,rt5,rt0,rt2,rt0,rt2,rt1,rt1,(88640687,3081646),(46692670,5971426),rt0,(196644075,1313362),(133826173,1996733),(138213206,1930628)] [rt689,rt689,rt689,rt689,rt689,rt689,(85591836,3195775),(85591836,3195775),(131133457,2037308),(131133457,2037308),(124078557,2164561),rt384,rt384,rt384,(124078557,2164561),rt384,rt384,rt384,(124078557,2164561),rt384,rt384,(116562825,2308954),(116562825,2308954),(133826173,1996733),(138213206,1930628)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt7,rt3,rt7,rt2,rt2,rt7,rt7,rt2,rt6,rt2,rt1,rt3,rt0,rt2,rt3,rt5,rt0,(80076536,3423034),rt916,rt0,rt1041,rt299,rt300] [rt4,rt4,rt4,rt4,rt4,rt4,(81764150,3351983),(81764150,3351983),rt14,rt345,rt208,rt541,rt541,rt541,rt208,rt541,rt541,rt541,rt208,rt541,rt917,rt301,rt301,rt299,rt300],
quote90 11937 116703972780 4651383754 208307997 1230892 0 0 0 0 0 0 [rt2,rt7,rt6,rt6,rt0,rt0,rt2,rt14,rt0,rt1,rt1,rt2,rt6,rt0,rt2,rt2,rt6,rt7,rt2,(98903666,2749725),(52098833,5336925),rt1,(199851043,1286784),(134670405,1984012),(138790774,1921925)] [rt690,rt690,rt690,rt690,rt690,rt690,(99957881,2719146),(99957881,2719146),(146316331,1808528),(146316331,1808528),(138444602,1927141),rt385,rt385,rt385,(138444602,1927141),rt385,rt385,rt385,(138444602,1927141),rt385,rt385,(118463788,2272432),(118463788,2272432),(134670405,1984012),(138790774,1921925)],
quote90 11937 131316276837 1217875446 170456489 1530393 0 0 0 0 0 0 [rt5,rt1,rt1,rt0,rt0,rt0,rt2,(219649039,1166809),rt1,rt2,rt0,rt1,rt3,rt0,rt2,rt5,rt0,rt2,rt0,(120322265,2236727),(66987258,4121962),rt5,rt1,(136995394,1948979),(140381379,1897957)] [rt691,rt691,rt691,rt691,rt691,rt691,(139521569,1910913),(139521569,1910913),(188129544,1383926),(188129544,1383926),rt0,rt7,rt7,rt7,(178008289,1467807),rt7,rt7,rt7,(178008289,1467807),rt7,(109850057,2462652),(123698989,2171853),(123698989,2171853),(136995394,1948979),(140381379,1897957)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt2,rt6,rt7,rt3,rt3,(110214256,2453963),rt14,rt1,rt7,rt2,rt0,rt1,rt0,rt7,rt0,rt1,rt0,(78608301,3492724),rt916,rt0,rt1041,rt299,rt300] [rt4,rt4,rt4,rt4,rt4,rt4,(79003088,3473985),(79003088,3473985),rt345,rt345,rt208,rt542,rt542,rt542,rt208,rt542,rt542,rt542,rt208,rt542,rt917,rt301,rt301,rt299,rt300],
quote90 11937 113630969649 5401097809 153845782 1720200 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt3,(183371762,1423357),rt5,(123788262,2170138),rt1,rt5,(183543965,1421930),rt5,rt2,rt13,rt1,rt1,rt1,rt0,rt0,(83782392,3269619),(47930089,5811155),rt5,(197378120,1307278),(134019410,1993822),(138345406,1928636)] [rt692,rt692,rt692,rt692,rt692,rt692,(88733128,3078442),(88733128,3078442),(134608673,1984942),(134608673,1984942),(127366808,2101387),rt543,rt543,rt543,(127366808,2101387),rt543,rt543,rt543,(127366808,2101387),rt543,(78598874,3493171),(116997938,2300594),(116997938,2300594),(134019410,1993822),(138345406,1928636)],
quote90 11937 115185233827 2722746322 187331115 1390543 0 0 0 0 0 0 [rt1,rt0,rt5,rt1,rt0,rt1,rt1,(148178814,1784955),rt1,rt0,rt0,rt6,rt2,rt0,rt0,rt5,rt0,rt2,rt1,(93079497,2927810),(51515717,5399968),(323004140,737196),(199505135,1289650),(134579345,1985384),(138728476,1922864)] [rt7,rt7,rt7,rt7,rt7,rt7,(98408340,2764093),(98408340,2764093),(144678686,1833204),(144678686,1833204),(136895060,1950490),rt544,rt544,rt544,(136895060,1950490),rt544,rt544,rt544,(136895060,1950490),rt544,(84478819,3241198),(118258748,2276371),(118258748,2276371),(134579345,1985384),(138728476,1922864)],
quote90 11937 113623548014 1621889559 153725187 1721578 0 0 0 0 0 0 [rt5,rt5,rt1,rt1,rt1,rt2,rt2,(123700422,2171826),rt1,rt2,(183470614,1422538),rt0,rt2,rt1,rt0,rt1,rt1,rt2,rt2,(83748910,3270985),(47851091,5820873),rt5,(197331258,1307667),(134007074,1994007),(138336966,1928763)] [rt693,rt693,rt693,rt693,rt693,rt693,(88670163,3080625),(88670163,3080625),(134386812,1988285),(134386812,1988285),(127156883,2105420),rt545,rt545,rt545,(127156883,2105420),rt545,rt545,rt545,(127156883,2105420),rt545,(78469328,3499320),(116970160,2301128),(116970160,2301128),(134007074,1994007),(138336966,1928763)],
quote90 11937 113494373924 2752726924 142052965 1872770 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt2,rt1043,(233276886,1089803),rt6,rt5,rt2,(176371015,1481376),rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt2,(80508151,3403240),(48037981,5798338),rt5,(197442122,1306748),(134036258,1993568),(138356932,1928462)] [rt30,rt30,rt30,rt30,rt30,rt30,(82575817,3318859),(82575817,3318859),(134911680,1980377),(134911680,1980377),(127653514,2095878),rt546,rt546,rt546,(127653514,2095878),rt546,rt546,rt546,(127653514,2095878),rt546,(78775802,3484774),(117035875,2299865),(117035875,2299865),(134036258,1993568),(138356932,1928462)]]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20218933130388176,38689928841325512,34045924801129024,46274595826264944,28878596842791420,42599282981365672,40806279511429864,48284640964202712⟩,⟨20218932685772732,35291748482596492,29621287021876508,41230250631642000,26017814636042764,38494842327713968,34555305051546336,43568480556159264⟩,⟨11071837455648376,26637324470665100,26302808638573852,33631420677850464,23987605831113372,31647648918937708,29725794529845564,36085797861347800⟩,⟨11071834058664656,25026156628267368,26302805241590132,32872841648731092,21385977479889936,30854763869003748,29725791132861844,35427478330050692⟩,⟨8465381583545692,23225236503976292,24918166269177312,31238392250655964,19394824064834716,28997337201615180,28522996762750516,33936359194984424⟩,⟨7004889591193898,23225236030270308,21627608858345012,29635760627614056,18152841490982260,28341416194086600,26121253466379968,32572100493628400⟩,⟨6168849107019154,20206647650968776,21627605130261732,28145450628568156,17043679895703614,25965433591943760,25775584768447848,31123437259468684⟩,⟨6168848760671766,20206647304621388,19695260281009020,27153099910020844,16137443650299186,25485534417181792,24268359977007560,30201554242625692⟩,⟨917095909313632,18182442885920088,16572599719144146,24542576081844016,12129014120342226,24144983091226984,22010153696267684,28766202756790040⟩,⟨917091973753972,16237047741728716,16572595783584486,23644546640628032,12129010184782566,22791067158947920,22010149760708024,28004953856664480⟩,⟨917091500364448,16237047268339192,16572595310194962,23644546167238508,12129009711393042,22791066685558396,22010149287318500,28004953383274960⟩,⟨332704163865256,14340286027687294,16572590497958986,22768966486987616,12058506404584544,21470997676520996,22010144475082524,27262734730587236⟩,⟨332701806444423,14340283670266462,13865940418189202,21364184053016732,11189926103406728,20942794456223592,19871121301883172,25932016285552500⟩,⟨332701530930063,7862614402503306,8452644697976929,14418668484235396,6847036109107444,13611981262827320,13220243647377712,18277615218417008⟩,⟨11969333844,4666637313113928,4444173607452264,9110798951232348,5109880057816937,9823707920710750,9554041695935356,14267869558829170⟩]
private theorem credit : claim92 p_31_13_9_0_0 mn introIndices startCap (flat92 49480686373898392) qs92 = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg 49480686373898392 ≤ 88669958377465730 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 vx1 88669958377465730 := approve _ lg mn tickets _ success 49480686373898392 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_13_9_0_0 88669958377465730 ≤ 92267243162731431 := by decide +kernel
end p_31_13_9_0_0_v
namespace p_31_15_11_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![910751331680,93712670134,17282872285,0],
vx0,
vx0,
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,220925686871,2678239812,135000519],
![14939531654485,515907881850,176653950777,1445932824],
vx0,
![27564707872140,541478882322,0,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795440,94560398452,17339097427,551134445]
  | some i => match i.val with
    | 1 => ![339162326356,51041110505,8669966988,546763207]
    | 3 => ![693581342800,59423138920,14009949175,259446018]
    | 4 => ![554279434261,53828834459,11911107541,328445965]
    | 5 => ![1021234710199,91976459540,15386820447,580382730]
    | 7 => ![1082221329199,91976459540,15573434395,565119285]
    | 9 => ![1072789710199,92909538726,16316039788,567479305]
    | 10 => ![1063100678980,91976459540,15386820424,569905055]
    | 12 => ![1076077218190,92971467552,16366606001,566657680]
    | 13 => ![1152087192199,92055139424,16578821642,558854950]
    | 15 => ![1325824105199,95306169982,17797924064,515860910]
    | 16 => ![1625424609000,104107540258,22137750650,455476950]
    | 17 => ![1116580036199,92711529418,16005227938,558032965]
    | 18 => ![1160888858199,94807257654,17490973113,549103075]
    | 23 => ![1208450099200,95972004260,18207571399,539517450]
    | 24 => ![1056317151199,92599220200,15915404407,571603080]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt694,rt302,rt695,rt386,rt303,rt304,(119193183,2258419),(58860802,4707892),rt1,rt0,(138238780,1930243),rt1,rt2,rt2,rt2,rt1,rt0,rt0,rt2,rt1039,rt1040,rt5,rt611,rt108,rt109] [rt23,rt23,rt23,rt23,rt23,rt23,rt696,rt696,rt697,rt697,rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt229,rt229,rt108,rt109],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt698,rt1,rt387,rt0,rt3,(185942961,1402048),(91823655,2971334),rt5,rt0,rt2,rt0,rt2,rt0,rt1,rt13,rt1,rt2,rt0,(75666572,3632354),(39996268,6993296),rt1,(192671731,1346283),rt699,rt700] [rt31,rt31,rt31,rt31,rt31,rt31,rt701,rt701,rt702,rt702,rt346,rt118,rt118,rt118,rt346,rt118,rt118,rt118,rt346,rt118,(65588479,4209081),(114208177,2358675),(114208177,2358675),rt699,rt700],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,rt1,rt0,rt388,rt305,(159707440,1653220),(78867842,3480405),rt13,rt0,(154945690,1707632),rt2,rt2,rt2,rt2,rt1,rt0,rt2,rt1,(70728121,3895627),(37340675,7499761),rt5,(191096418,1359338),rt389,rt390] [rt24,rt24,rt24,rt24,rt24,rt24,rt703,rt703,rt704,rt704,rt347,rt119,rt119,rt119,rt347,rt119,rt119,rt119,rt347,rt119,(61233666,4520178),rt1044,rt1044,rt389,rt390],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt8,rt6,rt7,rt6,rt2,(200950590,1277671),rt8,rt2,rt0,(171953175,1517989),rt2,rt8,rt3,rt6,rt6,rt0,rt3,rt6,rt705,(41515360,6732600),rt1,(193572865,1338814),rt108,rt391] [rt4,rt4,rt4,rt4,rt4,rt4,rt706,rt706,(184334666,1415377),rt2,rt348,rt45,rt45,rt45,rt348,rt45,rt45,rt45,rt348,rt45,(68079584,4053929),rt1045,rt1045,rt108,rt391],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt2,rt1,rt64,rt0,(100386767,2706706),rt0,rt1,rt2,rt1,rt5,rt1,rt0,rt0,rt2,rt2,rt1,(78930629,3477425),(42677982,6545178),rt5,(194262540,1333099),rt392,rt393] [rt4,rt4,(86105356,3174819),rt4,rt4,rt4,rt707,rt707,rt708,rt708,rt349,rt120,rt120,rt120,rt349,rt120,rt120,rt120,rt349,rt120,(69986128,3936157),rt1046,rt1046,rt392,rt393],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt2,rt709,rt1,(104970751,2579063),rt0,rt5,rt3,rt5,rt2,rt5,rt5,rt2,(225579846,1133296),rt0,(303434835,806000),(80677936,3396312),(42498182,6572836),rt5,(194155881,1333983),rt394,rt395] [rt49,rt49,rt49,rt49,rt49,rt49,rt710,rt710,(188698552,1379211),rt2,rt350,rt98,rt98,rt98,rt350,rt98,rt98,rt98,rt350,rt98,rt98,rt1047,rt1047,rt394,rt395],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt3,rt2,rt2,rt1,rt2,rt3,(200950590,1277671),rt918,rt0,rt3,rt3,rt3,rt0,rt1,rt1,rt1,rt0,rt2,rt0,rt705,(42313475,6601248),rt2,rt2,rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt711,rt711,(187409613,1389893),(187409613,1389893),rt547,rt45,rt45,rt45,rt547,rt45,rt45,rt45,rt7,rt45,(69388385,3972414),rt1048,rt1048,rt396,rt397],
quote90 11937 92970684109 5617978907 131228923 2035869 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt2,rt3,rt2,(105282889,2571616),rt0,rt2,(177003616,1476133),rt1,rt1,rt1,rt0,rt3,rt1,rt5,rt2,(80796915,3391456),(42560856,6563195),rt1,(194193060,1333675),rt712,rt713] [rt99,rt99,rt99,rt99,rt99,rt99,(66961550,4123563),(66961550,4123563),rt0,rt0,(113098902,2385141),rt398,rt398,rt398,(113098902,2385141),rt398,rt398,rt398,(113098902,2385141),rt398,rt398,rt1049,rt1049,rt712,rt713],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt1,rt8,rt0,rt6,rt7,rt85,rt6,(106592862,2540363),rt6,rt1,rt14,rt7,rt1,rt3,rt0,rt7,rt3,rt0,rt3,(81296246,3371078),(44009878,6341251),rt2,(195052628,1326551),rt399,rt400] [rt14,rt14,rt14,rt14,rt14,rt14,rt714,rt714,rt6,rt6,rt351,rt121,rt121,rt121,rt351,rt121,rt121,rt121,rt351,rt121,(72170257,3816854),rt1050,rt1050,rt399,rt400],
quote90 11937 95305380439 5476008694 150829794 1754663 0 0 0 0 0 0 [rt0,rt6,rt2,rt8,rt0,rt0,(231089385,1102164),(114118186,2360822),rt0,rt1,rt2,rt2,rt7,rt1,rt8,rt0,rt8,rt6,rt2,(84164722,3254016),(47321929,5889645),rt5,(197017356,1310268),(133924439,1995253),(138280433,1929615)] [rt715,rt715,rt715,rt715,rt715,rt715,(79613365,3445019),(79613365,3445019),rt0,rt2,(125750717,2132435),rt548,rt548,rt548,(125750717,2132435),rt548,rt548,rt548,(125750717,2132435),rt548,(77601574,3540508),(116784091,2304703),(116784091,2304703),(133924439,1995253),(138280433,1929615)],
quote90 11937 104106748779 2840796885 187607985 1388249 0 0 0 0 0 0 [rt1,rt1,rt1,rt13,rt5,rt0,rt5,(140907239,1890034),rt5,rt0,rt0,rt3,rt5,rt6,rt0,rt5,rt2,rt2,rt2,(94376079,2882874),(53033393,5240191),(324461740,732071),(200405429,1282189),(134816346,1981813),(138890617,1920421)] [rt716,rt716,rt716,rt716,rt716,rt716,(94790697,2869028),(94790697,2869028),(225336187,1134673),(225336187,1134673),rt3,rt549,rt549,rt549,rt3,rt549,rt549,rt549,(140928049,1889720),rt549,rt14,(118792407,2266119),(118792407,2266119),(134816346,1981813),(138890617,1920421)],
quote90 11937 92710739371 6118864452 135637454 1969440 0 0 0 0 0 0 [rt1,rt2,rt0,rt6,rt6,(161668907,1630807),rt1,(103052160,2629392),rt2,rt0,rt6,rt2,rt2,rt0,rt0,rt3,rt0,rt5,rt0,(79946614,3429201),(43332983,6444425),rt0,(194651090,1329879),rt1051,rt1052] [rt253,rt253,rt253,rt253,rt253,rt253,(69013356,3995771),(69013356,3995771),rt3,rt2,(115150708,2336188),rt550,rt550,rt550,(115150708,2336188),rt550,rt550,rt550,(115150708,2336188),rt550,(71060240,3877486),rt1053,rt1053,rt1051,rt1052],
quote90 11937 94806468621 6026068102 141571810 1880020 0 0 0 0 0 0 [rt0,rt0,rt2,rt5,rt1,rt0,(227252497,1123844),(112223426,2406028),rt13,rt0,rt2,rt1,rt0,rt0,rt5,rt0,(233309671,1089618),rt2,rt0,(83442485,3283490),(44177672,6317484),rt0,(195152164,1325726),(133433429,2002651),(137944516,1934677)] [rt717,rt717,rt717,rt717,rt717,rt717,(71257987,3866685),(71257987,3866685),rt0,(196155747,1317409),(117395339,2292959),rt551,rt551,rt551,(117395339,2292959),rt551,rt551,rt551,(117395339,2292959),rt551,(72445416,3801824),(115678479,2325944),(115678479,2325944),(133433429,2002651),(137944516,1934677)],
quote90 11937 95971212374 3781763822 147371955 1794175 0 0 0 0 0 0 [rt5,rt1,rt13,rt5,(249418741,998591),rt2,(236209975,1073229),(116646872,2307339),rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt5,rt2,rt3,rt2,(85128598,3214680),(45084359,6189059),rt5,(195690016,1321268),(133575018,2000518),(138041382,1933217)] [rt718,rt718,rt718,rt718,rt718,rt718,(73667368,3735078),(73667368,3735078),(200181580,1284044),(200181580,1284044),(119804720,2246670),rt552,rt552,rt552,(119804720,2246670),rt552,rt552,rt552,(119804720,2246670),rt552,(73932261,3720609),(115997297,2319819),(115997297,2319819),(133575018,2000518),(138041382,1933217)],
quote90 11937 92598429084 2991700959 128819160 2073484 0 0 0 0 0 0 [(318308036,753707),(256700017,970317),(312066692,775651),rt1,(218019194,1176018),(160761598,1641174),(207557889,1235131),(102497694,2645475),rt5,rt2,rt0,rt2,rt0,rt1,rt1,rt5,rt0,rt0,rt2,(79735264,3439233),(42184159,6621241),(314041962,768706),(193969601,1335526),(133122120,2007342),(137731539,1937886)] [rt719,rt719,rt719,rt719,rt719,rt719,(65960533,4185908),(65960533,4185908),(187304238,1390766),(187304238,1390766),(112097886,2409023),rt553,rt553,rt553,(112097886,2409023),rt553,rt553,rt553,(112097886,2409023),rt553,(69176324,3985621),(114977502,2340321),(114977502,2340321),(133122120,2007342),(137731539,1937886)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt3,rt0,rt5,rt0,rt2,rt0,rt2,(111285922,2428395),rt1,rt1,(182016458,1434589),rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt2,(83085130,3298074),(43985509,6344702),rt1,(195038172,1326671),rt401,rt402] [rt32,rt32,rt32,rt32,rt32,rt32,rt720,rt720,rt721,rt721,rt352,rt122,rt122,rt122,rt352,rt122,rt122,rt122,rt352,rt122,(72130295,3819037),rt1054,rt1054,rt401,rt402]]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831438878634748,32302434589572076,27658430549375588,39887101574511504,22491102591037984,36211788729612240,34418785259676432,41897146712449280⟩,⟨13831437624009984,28904253420833736,23233791960113756,34842755569879240,19630319574280008,32107347265951212,28167809989783580,37180985494396520⟩,⟨13831437190421556,21621177425763820,19915313525547584,27243925564824188,17620040064598008,25260153805911388,23338299416819288,29698302748321528⟩,⟨10084827283625824,20814869333147524,19915311878343908,26485348285484860,17392180628203480,24469333367940188,23338297769615612,29039984966804460⟩,⟨7536156911592923,19326797889786580,19021627733602340,25086022170523772,15720155967171392,23136216279354580,22361062535707140,27597861997182516⟩,⟨7475381756647069,19326797255764168,16724532935178046,23934176680353920,14790155440469610,22703327191972172,20543295627432172,26390605453771728⟩,⟨5350740689384139,17121261112801498,16724529272992750,22592468016263700,13906381963702052,20914582773927608,20249540988919636,25093967046704036⟩,⟨5350740465027211,17121260888444570,15302805475684746,21908566928973996,13193411633151964,20598472411143508,19110492518850032,24349629049977052⟩,⟨121638210676492,15981045666898838,13881078247715216,21062820335798364,9872548757480804,19625412523018712,17325736333195152,23213528532335304⟩,⟨121637788133964,14194069756331258,13881077825172688,20253609537133792,9872548334938276,18526497873373320,17325735910652624,22550114904255860⟩,⟨121637640958200,14194069609155494,13881077677996924,20253609389958028,9872548187762512,18526497726197556,17325735763476860,22550114757080096⟩,⟨121635144131180,12451766011504046,13881075181169904,19464626776412012,9872545690935490,17455053857945246,17325733266649840,21903284384854580⟩,⟨121631942516460,12451762809889326,11587831973382066,18295813447312632,9150252819187116,17084436741779328,15750517308907370,20949606022722204⟩,⟨121631706269834,7403556819971924,7001351724789196,12291080422988908,5538804232272227,11263035102497694,10666787455979264,15012634735181114⟩,⟨1609287948,4352479387774911,3342766952114341,7695244730601303,4094224775337184,8495529452012434,7436990118163576,11838294794838826⟩]
private theorem credit : claim92 p_31_15_11_0_0 mn introIndices startCap (flat92 43093196344771968) qs92 = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg 43093196344771968 ≤ 79691696884931924 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 vx1 79691696884931924 := approve _ lg mn tickets _ success 43093196344771968 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_15_11_0_0 79691696884931924 ≤ 83288981670197625 := by decide +kernel
end p_31_15_11_0_0_v
namespace p_31_15_15_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![851853050415,14081835190,13321415137,0],
![0,13202042327,0,0],
vx0,
![0,114546730325,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,729905184113,984340123,146191221],
![15080393019657,0,180514406414,1209853461],
vx0,
![27564707872140,541478882322,0,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795440,94560398452,17339097536,551134446]
  | some i => match i.val with
    | 1 => ![339162332106,51041096288,8669966989,546762984]
    | 3 => ![693339279800,59411799342,14014070269,259534836]
    | 4 => ![554279434261,53828834459,11911107575,328445965]
    | 5 => ![1021234710199,91976459540,15386820511,580382731]
    | 7 => ![1082221329199,91976459540,15573434395,565119286]
    | 9 => ![1072789710199,92909538726,16316039661,567479306]
    | 10 => ![1063100678980,91976459540,15386820511,569905056]
    | 12 => ![1076077218190,92971467552,16366606161,566657681]
    | 13 => ![1152087192199,92055139424,16578821836,558854950]
    | 15 => ![1232953419199,96598031873,18576758424,534578311]
    | 16 => ![1517584893520,105762956564,22865263736,477211671]
    | 17 => ![1116580036199,92711529418,16005227925,558032966]
    | 18 => ![1155851916440,94683905664,17593602631,550117196]
    | 23 => ![1208016020199,95961371984,18214644100,539605091]
    | 24 => ![1055974012420,92592745484,15920513836,571689156]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt302,rt0,rt386,rt303,rt304,rt919,rt920,rt1,(249007780,1000914),(127070966,2107070),rt1,(210698870,1217382),rt0,rt1,rt0,rt2,rt0,rt1,(58004129,4779067),(30554447,9195399),rt5,rt611,rt108,rt109] [rt23,rt23,rt23,rt23,rt23,rt23,rt12,rt12,rt921,rt921,rt353,rt100,rt100,rt100,rt353,rt100,rt100,rt100,rt353,rt100,rt100,rt229,rt229,rt108,rt109],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,(228876255,1114669),rt1,(215004963,1193050),(194388054,1332059),(143336616,1853427),(208430738,1230199),(102928731,2632972),rt0,rt1,rt3,rt5,rt2,rt5,rt0,rt3,rt0,rt1,rt1,(70578490,3903801),(37306332,7506889),rt5,(192668996,1346305),(132779737,2012501),(137497303,1941416)] [rt722,rt722,rt722,rt722,rt722,rt722,(73780741,3728885),(73780741,3728885),(165645928,1585362),rt2,(130654359,2044527),rt554,rt554,rt554,(130654359,2044527),rt554,rt554,rt554,(130654359,2044527),rt554,(61177347,4524634),(114206555,2358714),(114206555,2358714),(132779737,2012501),(137497303,1941416)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt723,(194957503,1327339),rt1,(183141893,1425262),rt388,rt305,rt0,rt922,rt2,rt0,(143777876,1846778),rt5,rt0,rt5,rt0,rt1,(183505984,1422244),rt1,rt1,(65630342,4206473),(34655351,8091655),(309390203,785062),(191096418,1359338),rt389,rt390] [rt24,rt24,rt24,rt24,rt24,rt24,rt306,rt306,rt1055,rt1055,rt354,rt123,rt123,rt123,rt354,rt123,rt123,rt123,rt354,rt123,(56830097,4882705),rt1044,rt1044,rt389,rt390],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt3,rt3,rt2,rt6,rt3,rt555,rt2,rt307,rt3,rt1,rt1056,rt0,rt7,rt2,rt2,rt8,rt7,rt3,rt6,rt724,(38830035,7206490),rt5,(193572865,1338814),rt725,rt391] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,(172411408,1514191),rt2,rt403,rt46,rt46,rt46,rt403,rt46,rt46,rt46,rt403,rt46,(63676015,4343572),rt1045,rt1045,rt725,rt391],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt0,rt3,rt2,rt923,rt2,rt1,(161747288,1629911),rt13,rt1,rt0,rt0,rt1,rt0,rt0,rt2,(73832850,3726039),(39992658,6993945),rt5,(194262540,1333099),rt392,rt393] [rt4,rt4,rt4,rt4,rt4,rt4,rt308,rt308,(176286343,1482078),rt0,rt355,rt124,rt124,rt124,rt355,rt124,rt124,rt124,rt355,rt124,(65582559,4209449),rt1046,rt1046,rt392,rt393],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt3,rt709,rt3,(116050388,2318799),rt0,rt2,rt2,rt1,rt0,rt1,rt5,rt0,(211326189,1213838),rt0,rt5,(75580157,3636455),(39812858,7026253),rt5,(194155881,1333983),rt394,rt395] [rt49,rt49,rt49,rt49,rt49,rt49,rt726,rt726,(176775294,1478025),rt0,rt356,rt101,rt101,rt101,rt356,rt101,rt101,rt101,rt356,rt101,rt101,rt1047,rt1047,rt394,rt395],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,rt8,rt0,rt307,rt0,rt3,rt2,rt6,rt1,rt2,rt3,rt0,rt1,rt1,rt1,rt724,(39628151,7059443),rt1,rt0,rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt3,rt0,rt3,rt46,rt46,rt46,rt3,rt46,rt46,rt46,rt7,rt46,(64984816,4251374),rt1048,rt1048,rt396,rt397],
quote90 11937 92970684109 5617978907 131228923 2035869 0 0 0 0 0 0 [rt2,rt0,rt2,rt2,rt1,rt2,rt0,(116362526,2312802),rt0,rt2,(165835802,1583193),rt3,rt1,rt0,rt1,rt2,rt0,rt1,rt0,(75699137,3630808),(39875532,7014991),rt5,(194193060,1333675),rt712,rt713] [rt99,rt99,rt99,rt99,rt99,rt99,rt727,rt727,rt0,rt0,rt357,rt102,rt102,rt102,rt357,rt102,rt102,rt102,rt357,rt102,rt102,rt1049,rt1049,rt712,rt713],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt6,rt3,rt6,rt3,rt7,rt6,rt8,rt2,rt6,rt6,rt2,rt6,rt2,rt6,rt7,rt1,rt1,(76198468,3607107),(41324554,6764370),rt1,(195052628,1326551),rt399,rt400] [rt14,rt14,rt14,rt14,rt14,rt14,rt309,rt309,rt2,rt8,rt358,rt125,rt125,rt125,rt358,rt125,rt125,rt125,rt358,rt125,(67766688,4073417),rt1050,rt1050,rt399,rt400],
quote90 11937 96597243616 5426224925 150360155 1760030 0 0 0 0 0 0 [rt6,rt6,rt6,rt3,rt1,rt0,rt2,rt6,rt0,rt0,rt0,rt1,rt6,rt0,rt8,rt2,rt3,rt7,rt3,(80899495,3387270),(42866155,6516233),rt5,(195967115,1318972),(133647964,1999419),(138091287,1932465)] [rt728,rt728,rt728,rt728,rt728,rt728,(93189711,2923990),(93189711,2923990),(190332408,1365670),(190332408,1365670),(150125989,1762705),rt556,rt556,rt556,(150125989,1762705),rt556,rt556,rt556,(150125989,1762705),rt556,(70294706,3919302),(116161549,2316663),(116161549,2316663),(133647964,1999419),(138091287,1932465)],
quote90 11937 105762161393 2742059244 185071309 1409272 0 0 0 0 0 0 [rt5,rt2,rt5,rt13,rt1,rt2,rt1,rt2,rt2,rt0,rt3,rt0,rt0,rt5,rt3,rt0,rt0,rt0,rt3,(90990096,3000222),(48292254,5768134),rt5,(199185908,1292296),(134495309,1986651),(138670984,1923730)] [rt729,rt729,rt729,rt729,rt729,rt729,(112165398,2407412),(112165398,2407412),rt0,rt2,(169129291,1545559),rt557,rt557,rt557,(169129291,1545559),rt557,rt557,rt557,(169129291,1545559),rt557,(79192776,3464982),(118069523,2280007),(118069523,2280007),(134495309,1986651),(138670984,1923730)],
quote90 11937 92710739371 6118864452 135637454 1969440 0 0 0 0 0 0 [rt0,rt2,rt1,rt3,rt3,(161668907,1630807),rt1,(114131797,2360498),rt7,rt1,rt6,rt2,rt1,rt2,rt2,rt6,rt0,rt0,rt3,(74848835,3671168),(40647659,6877076),rt2,rt0,rt1051,rt1052] [rt253,rt253,rt253,rt253,rt253,rt253,(81811258,3350061),(81811258,3350061),rt6,rt2,rt3,rt558,rt558,rt558,(140755573,1892319),rt558,rt558,rt558,(140755573,1892319),rt558,(66656671,4142551),rt1053,rt1053,rt1051,rt1052],
quote90 11937 94683116928 6030163358 140957548 1889276 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt1,rt2,rt1,(123936579,2167288),rt2,rt13,rt0,rt0,rt0,rt0,rt5,rt0,rt2,rt0,rt1,(78586187,3493774),(41396325,6752420),rt1,(195095203,1326198),(133418434,2002877),(137934257,1934831)] [rt730,rt730,rt730,rt730,rt730,rt730,(88104729,3100221),(88104729,3100221),(183806136,1419757),rt2,(144978347,1828689),rt404,rt404,rt404,(144978347,1828689),rt404,rt404,rt404,(144978347,1828689),rt404,rt404,(115644715,2326592),(115644715,2326592),(133418434,2002877),(137934257,1934831)],
quote90 11937 95960580070 3782349842 147319009 1794780 0 0 0 0 0 0 [rt5,rt2,rt13,rt5,(249515628,998044),(183986242,1418264),rt1,(127770168,2093637),rt0,rt2,(175361771,1489740),rt5,rt1,rt13,rt0,rt0,rt0,rt0,rt2,(80047461,3424414),(42390758,6589360),rt1,(195685107,1321309),(133573726,2000537),(138040498,1933231)] [rt731,rt731,rt731,rt731,rt731,rt731,(91587436,2979520),(91587436,2979520),rt0,rt0,(148461054,1781730),rt559,rt559,rt559,(148461054,1781730),rt559,rt559,rt559,(148461054,1781730),rt559,(69515120,3964520),(115994386,2319875),(115994386,2319875),(133573726,2000537),(138040498,1933231)],
quote90 11937 92591963553 2992122196 128777306 2074288 0 0 0 0 0 0 [rt5,rt5,rt1,(241219851,1044920),(218089185,1175623),(160813208,1640585),rt1,(113608870,2372974),rt1,rt5,(163536357,1609468),rt5,rt0,rt1,rt0,rt0,rt0,rt2,rt1,(74649508,3681431),(39492292,7083856),rt5,(193965719,1335559),(133121099,2007358),(137730840,1937897)] [rt732,rt732,rt732,rt732,rt732,rt732,(81436416,3365358),(81436416,3365358),rt0,(175351930,1489822),(138310034,1929169),rt560,rt560,rt560,(138310034,1929169),rt560,rt560,rt560,(138310034,1929169),rt560,(64762026,4267069),(114975202,2340376),(114975202,2340376),(133121099,2007358),(137730840,1937897)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,(237521839,1065816),rt0,rt0,rt1057,rt2,rt0,rt0,rt1,rt1,rt5,rt1,rt1,rt0,rt0,rt3,(77987352,3522197),(41300185,6768427),rt5,(195038172,1326671),rt401,rt402] [rt32,rt32,rt32,rt32,rt32,rt32,rt405,rt405,rt2,rt0,rt733,rt210,rt210,rt210,rt733,rt210,rt210,rt210,rt733,rt210,(67726726,4075906),rt1054,rt1054,rt401,rt402]]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831436119532698,32302431830470024,27658427790273536,39887098815409456,22491099831935936,36211785970510192,34418782500574380,41897143953347232⟩,⟨13831435610555102,28904251407378860,23233789946658872,34842753556424356,19630317560825124,32107345252496332,28167807976328700,37180983480941632⟩,⟨13831435168245674,21621175403587876,19915311503371644,27243923542648244,17620038042422070,25260151783735448,23338297394643348,29698300726145592⟩,⟨10084825238187398,20814867287709152,19915309832905536,26485346240046484,17392178582765110,24469331322501816,23338295724177240,29039982921366092⟩,⟨7536154864331309,19326795842524976,19021625686340728,25086020123262164,15720153919909786,23136214232092972,22361060488445536,27597859949920912⟩,⟨7475379712950814,19326795212067704,16724530891481574,23934174636657456,14790153396773144,22703325148275704,20543293583735708,26390603410075264⟩,⟨5350738611822599,17121259035239956,16724527195431202,22592465938702160,13906379886140510,20914580696366068,20249538911358092,25093964969142492⟩,⟨5350738381815115,17121258805232472,15302803392472642,21908564845761896,13193409549939864,20598470327931408,19110490435637928,24349626966764952⟩,⟨121636047240930,15981043503463278,13881076084279654,21062818172362792,9872546594045228,19625410359583152,17325734169759588,23213526368899736⟩,⟨121635796440486,14194067764637780,13881075833479210,20253607545440304,9872546343244784,18526495881679840,17325733918959144,22550112912562376⟩,⟨121635572828692,14194067541025986,13881075609867416,20253607321828512,9872546119632990,18526495658068048,17325733695347350,22550112688950584⟩,⟨121633074810036,12451763942182902,13881073111848760,19464624707090864,9872543621614334,17455051788624100,17325731197328694,21903282315533432⟩,⟨121632144465602,12451763011838468,11587832175331204,18295813649261776,9150253021136250,17084436943728468,15750517510856508,20949606224671344⟩,⟨121631759961223,7403556873663313,7001351778480583,12291080476680294,5538804285963609,11263035156189080,10666787509670648,15012634788872508⟩,⟨1634055568,4352479412542534,3342766976881961,7695244755368926,4094224800104804,8495529476780057,7436990142931196,11838294819606448⟩]
private theorem credit : claim92 p_31_15_15_0_0 mn introIndices startCap (flat92 43093189288999544) qs92 = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg 43093189288999544 ≤ 79091648495954082 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 vx1 79091648495954082 := approve _ lg mn tickets _ success 43093189288999544 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_15_15_0_0 79091648495954082 ≤ 82688933281219783 := by decide +kernel
end p_31_15_15_0_0_v
namespace p_31_15_7_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![1085071603221,28262759162,16332164131,0],
![708421548,154379260612,0,0],
![529575575479,0,0,0],
![0,0,0,1207269066],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,67848463149,0,1511635808],
![14886900238365,630816537662,153335119858,0],
![0,706910413,38806145830,0],
![29925221619630,531200743278,0,0],
vx10] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795439,94560398452,17339097437,551211073]
  | some i => match i.val with
    | 1 => ![339162338036,51041121341,8669967150,546762984]
    | 3 => ![693581342799,59423138920,14009949350,259446018]
    | 4 => ![554279434260,53828834459,11911107675,328445965]
    | 5 => ![1021234710198,91976459540,15386820463,577327793]
    | 7 => ![1082221329198,91976459540,15573434342,565036283]
    | 9 => ![1073911645198,92930672502,16191171665,566710833]
    | 10 => ![1063100678979,91976459540,15386820456,568889313]
    | 12 => ![1077509202519,92998450944,16245453920,565984673]
    | 13 => ![1152087060779,92055224354,16578821748,558856098]
    | 15 => ![1325824105198,95894807550,17792103642,515937538]
    | 16 => ![1687629239198,103137496795,21711441895,443016363]
    | 17 => ![1127888312499,92325715230,15997493156,555830953]
    | 18 => ![1217981054049,93775745894,16856266010,539625378]
    | 23 => ![1208400229029,95970778528,18206820213,539605033]
    | 24 => ![1056289930339,92598707928,15914993846,570261818]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt694,rt302,rt695,rt386,rt303,rt304,rt919,rt920,rt1,rt1,(142590291,1864673),rt1,rt0,rt5,rt0,rt2,rt2,rt1,rt3,(65088245,4244088),(45109551,6185491),rt5,(195109771,1326077),rt237,rt130] [rt23,rt23,rt23,rt23,rt23,rt23,rt12,rt12,(155407369,1702356),(155407369,1702356),rt734,rt160,rt160,rt160,rt734,rt160,rt160,rt160,rt734,rt160,rt160,rt655,rt655,rt237,rt130],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt1,rt387,rt406,rt407,rt1058,rt1059,rt0,rt2,(170115972,1534284),rt5,rt1,rt1,rt3,rt2,rt0,rt0,rt1,(77652909,3538072),(51866048,5362092),rt1,(199117764,1292861),(141504591,1881033),(142554156,1865217)] [rt31,rt31,rt31,rt31,rt31,rt31,rt408,rt408,rt0,rt2,rt735,rt161,rt161,rt161,rt735,rt161,rt161,rt161,rt735,rt161,rt161,(118029130,2280783),(118029130,2280783),(141504591,1881033),(142554156,1865217)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt723,(194957503,1327339),rt561,rt3,rt388,rt305,rt0,rt922,rt0,rt1,(159297201,1657908),rt0,rt3,rt5,rt1,rt0,rt0,rt2,rt0,(72714458,3787129),(49210456,5659062),rt5,(197542451,1305916),(141089891,1887281),(142270445,1869492)] [rt24,rt24,rt24,rt24,rt24,rt24,rt306,rt306,rt2,(173616024,1504208),rt736,rt162,rt162,rt162,rt736,rt162,rt162,rt162,rt736,rt162,rt162,(117095347,2298723),(117095347,2298723),(141089891,1887281),(142270445,1869492)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt6,rt6,rt2,rt6,rt555,rt1,rt307,rt3,rt1,rt2,rt0,rt7,rt1,rt6,rt2,rt2,rt6,rt7,rt1060,(53385140,5205739),rt5,(200018898,1285393),(141741813,1877458),(142716448,1862772)] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt3,rt0,rt2,rt163,rt163,rt163,(151341155,1748820),rt163,rt163,rt163,(151341155,1748820),rt163,rt163,(118563286,2270521),(118563286,2270521),(141741813,1877458),(142716448,1862772)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt2,rt64,rt0,rt923,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt1,rt1,rt2,(80916965,3386557),(54547762,5091867),rt1,(200708572,1279677),(141923369,1874722),(142840657,1860900)] [rt4,rt4,rt4,rt4,rt4,rt4,rt308,rt308,rt2,rt3,rt737,rt164,rt164,rt164,rt737,rt164,rt164,rt164,rt737,rt164,rt164,(118972098,2262667),(118972098,2262667),(141923369,1874722),(142840657,1860900)],
quote90 11937 92929887202 5769524383 130964827 2039849 0 0 0 0 0 0 [rt5,rt0,rt0,rt1,rt2,(163547127,1609345),rt1,(115279598,2333607),rt0,rt0,rt0,rt2,rt0,rt0,rt5,rt0,(230312248,1106555),rt2,rt5,(82370465,3327239),(54389353,5107383),rt5,(200614603,1280456),(141898632,1875095),(142823733,1861155)] [rt738,rt738,rt738,rt738,rt738,rt738,(82634018,3316484),(82634018,3316484),rt2,(196671098,1313138),(154900231,1708151),rt409,rt409,rt409,(154900231,1708151),rt409,rt409,rt409,rt2,rt409,rt409,(118916396,2263737),(118916396,2263737),(141898632,1875095),(142823733,1861155)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt7,rt2,rt1,(233133590,1090613),rt0,rt3,rt0,rt307,rt3,rt6,rt0,rt7,rt2,rt1,rt1,rt0,rt0,rt5,rt2,rt1060,(54183255,5127569),rt2,(200492344,1281469),(141866448,1875580),(142801714,1861487)] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,rt0,rt6,rt165,rt165,rt165,rt3,rt165,rt165,rt165,rt8,rt165,rt165,(118843927,2265129),(118843927,2265129),(141866448,1875580),(142801714,1861487)],
quote90 11937 92997659909 5616953723 131403549 2033238 0 0 0 0 0 0 [rt1,rt0,rt5,(246143187,1017100),rt2,(164095432,1603079),rt2,(115614674,2327170),rt0,rt3,(180730631,1445245),rt0,rt1,rt1,rt1,rt2,rt2,(289766461,854058),rt1,(82498188,3322027),(54457934,5100665),rt5,(200655286,1280118),(141909342,1874934),(142831060,1861045)] [rt739,rt739,rt739,rt739,rt739,rt739,(82874205,3306682),(82874205,3306682),rt0,rt2,rt2,rt410,rt410,rt410,(155140418,1705407),rt410,rt410,rt410,rt3,rt410,rt410,(118940512,2263273),(118940512,2263273),(141909342,1874934),(142831060,1861045)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt3,rt6,rt6,rt2,rt7,(117672499,2287635),rt2,rt2,rt6,rt3,rt1,rt6,rt0,rt6,rt6,rt0,rt0,(83282583,3290016),(55879658,4966605),rt2,rt0,(142131359,1871588),rt130] [rt14,rt14,rt14,rt14,rt14,rt14,rt309,rt309,rt7,rt3,rt924,rt166,rt166,rt166,rt2,rt166,rt166,rt166,rt924,rt166,rt166,(119177633,2258718),(119440431,2253669),(142131359,1871588),rt130],
quote90 11937 95893983654 5453326039 150780467 1755227 0 0 0 0 0 0 [rt2,rt3,rt6,rt3,rt1,rt3,rt2,rt6,rt0,rt2,rt0,rt3,rt3,rt1,rt6,rt2,rt8,rt6,rt6,(86137364,3173512),(59191711,4681715),rt5,(203463389,1258267),(142648572,1863795),(143336793,1853424)] [rt740,rt740,rt740,rt740,rt740,rt740,(89717787,3044317),(89717787,3044317),rt1,rt3,(161984000,1627206),rt411,rt411,rt411,(161984000,1627206),rt411,rt411,rt411,rt3,rt411,rt411,(120605044,2231294),(120605044,2231294),(142648572,1863795),(143336793,1853424)],
quote90 11937 103136708172 2898655283 183995198 1418190 0 0 0 0 0 0 [rt5,rt0,rt1,rt5,rt5,rt2,(302444621,809482),rt2,rt1,rt3,rt0,rt5,rt3,rt0,rt1,rt0,rt0,rt0,rt2,(95359336,2852534),(66089015,4177906),rt5,rt1,(143725661,1847565),(144073667,1842321)] [rt741,rt741,rt741,rt741,rt741,rt741,(107059992,2529218),(107059992,2529218),(227683851,1121407),rt0,(179326205,1456885),rt412,rt412,rt412,(179326205,1456885),rt412,rt412,rt412,(179326205,1456885),rt412,rt412,(123030336,2184699),(123030336,2184699),(143725661,1847565),(144073667,1842321)],
quote90 11937 92324900408 6131582240 135571905 1970428 0 0 0 0 0 0 [rt2,rt6,rt1,rt8,rt2,(161590778,1631700),rt2,(114084052,2361637),rt7,rt2,rt6,rt0,rt0,rt0,rt0,rt6,rt0,rt0,rt0,(81914751,3345837),(55418342,5007328),rt3,(201225005,1275397),(142059320,1872674),(142933665,1859499)] [rt742,rt742,rt742,rt742,rt742,rt742,(81777033,3351457),(81777033,3351457),rt7,rt2,rt2,rt413,rt413,rt413,(154043246,1717944),rt413,rt413,rt413,(154043246,1717944),rt413,rt413,(119278219,2256785),(119278219,2256785),(142059320,1872674),(142933665,1859499)],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt2,rt2,rt2,rt5,rt1,(170265251,1532578),(241754924,1041897),(119385119,2254732),rt0,rt1,rt0,rt0,rt5,rt1,rt5,rt0,rt0,rt0,rt5,(83935393,3263375),(57135832,4855716),rt5,(202243830,1266953),(142327525,1868632),(143117153,1856734)] [rt8,rt8,rt8,rt8,rt8,rt8,(85576913,3196384),(85576913,3196384),(200407583,1282171),(200407583,1282171),(157843126,1674523),rt414,rt414,rt414,(157843126,1674523),rt414,rt414,rt414,(157843126,1674523),rt414,rt414,(119817238,2246430),(119882138,2245183),(142327525,1868632),(143117153,1856734)],
quote90 11937 95969991531 3781831111 147365876 1794245 0 0 0 0 0 0 [rt5,rt5,rt5,rt5,(249408452,998650),rt0,rt5,(127721873,2094565),rt0,rt0,(190840766,1361457),rt5,rt2,rt1,rt2,rt2,rt0,rt3,rt0,(87113167,3134585),(56953189,4871839),rt5,(202135485,1267851),(142299003,1869062),(143097640,1857028)] [rt743,rt743,rt743,rt743,rt743,rt743,(91552817,2980720),(91552817,2980720),rt0,rt0,(163819030,1606238),rt415,rt415,rt415,(163819030,1606238),rt415,rt415,rt415,(163819030,1606238),rt415,rt415,(119817915,2246417),(119817915,2246417),(142299003,1869062),(143097640,1857028)],
quote90 11937 92597915798 2991734400 128815837 2073548 0 0 0 0 0 0 [(318299826,753736),rt1,rt5,rt1,(218013571,1176050),rt3,(229989022,1108381),(113574797,2373787),rt0,rt1,rt3,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt1,(81720635,3353759),(54053419,5140285),rt1,(200415325,1282107),(141846172,1875886),(142787843,1861696)] [rt744,rt744,rt744,rt744,rt744,rt744,(81411992,3366355),(81411992,3366355),(195119537,1325996),(195119537,1325996),(153678205,1722115),rt416,rt416,rt416,(153678205,1722115),rt416,rt416,rt416,(153678205,1722115),rt416,rt416,(118798273,2266006),(118798273,2266006),(141846172,1875886),(142787843,1861696)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt2,rt3,rt1,rt3,rt1,rt0,rt0,rt1057,rt0,rt0,(186367969,1398525),rt5,rt3,rt0,rt2,rt2,rt3,rt0,rt0,(85071467,3217012),(55855289,4968756),rt5,(201484205,1273249),(142127554,1871646),(142980346,1858795)] [rt32,rt32,rt32,rt32,rt32,rt32,rt405,rt405,rt1,rt1,rt745,rt167,rt167,rt167,rt745,rt167,rt167,rt167,rt745,rt167,rt167,(119431862,2253833),(119431862,2253833),(142127554,1871646),(142980346,1858795)]]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831434091938018,32302429802875344,27658425762678856,39887096787814784,22491097804341256,36211783942915504,34418780472979700,41897141925752544⟩,⟨13831432778636566,28904248575460324,23233787114740336,34842750724505824,19630314728906588,32107342420577800,28167805144410164,37180980649023096⟩,⟨13831432310682088,21621172546024200,19915308645807980,27243920685084580,17620035184858450,25260148926171776,23338294537079684,29698297868581928⟩,⟨10090164750142272,20814862225095300,19915304770291684,26485341177432636,17392173520151260,24469326259887960,23338290661563388,29039977858752240⟩,⟨7536301155712891,19326789521022980,19022105235254076,25086075605237656,15720147598407796,23136207910590976,22361054166943540,27597859934896216⟩,⟨7475391103268622,19326789260012544,16724944158335404,23934218127384284,14790164787091118,22703319196220540,20543335270192936,26390607548383776⟩,⟨5352719755609807,17121256514072640,16724940665780572,22592578447764304,13906421776093282,20914578175198752,20249609384418296,25093984081652520⟩,⟨5352719368970427,17121256127433260,15303412665369848,21908662819413464,13193612887746944,20598467650132200,19110602389957584,24349650028598672⟩,⟨121649589253878,15981035846132134,13881871796535810,21062908151265128,9872560136058172,19625402702252008,17325836604258464,23213552704571892⟩,⟨121649461634122,14194062619145816,13881871668916054,20253777166774460,9872560008438416,18526490736187876,17325836476638708,22550147945930908⟩,⟨121649222729870,14194062380241564,13881871430011802,20253776927870208,9872559769534164,18526490497283624,17325836237734456,22550147707026656⟩,⟨121645605686850,12451759991316144,13881867812968782,19464870725378056,9872556152491142,17455047837757338,17325832620691436,21903324574737936⟩,⟨121630763648188,12451745149277480,11588482603049796,18296004094329076,9150251640318826,17084419081167474,15750633002033988,20949639448224224⟩,⟨121630571773127,7403545951691875,7001741675414091,12291303486247944,5538803097775510,11263024234217638,10666984829449356,15012745526784494⟩,⟨465380648,4352585732416255,3342765808207041,7695351075242647,4094223631429884,8495635796653778,7436988974256276,11838401139480168⟩]
private theorem credit : claim92 p_31_15_7_0_0 mn introIndices startCap (flat92 43093193116789496) qs92 = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg 43093193116789496 ≤ 82518767740387985 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 vx1 82518767740387985 := approve _ lg mn tickets _ success 43093193116789496 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_15_7_0_0 82518767740387985 ≤ 86116052525653686 := by decide +kernel
end p_31_15_7_0_0_v
namespace p_31_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![2245164210167,22269015750,21360014296,0],
vx17,
vx22,
vx9,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,360162008,0],
![10534640253419,630561604093,141744100328,2021789839],
![0,9298687628,4604779712,0],
![30506618134902,463796091180,26357972116,0],
![22856032845581,137588465950,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076836118,114304923665,18469751726,464365874]
  | some i => match i.val with
    | 1 => vx23
    | 3 => vx18
    | 4 => vx24
    | 5 => vx25
    | 7 => ![1614577631855,113673906740,15573434385,562667710]
    | 9 => ![1691973855672,113550085608,17339548235,536530546]
    | 10 => ![1614577591110,113686544529,15386828014,568760112]
    | 12 => ![1730319028583,113518621684,16666463410,523865846]
    | 13 => ![1614577631855,113673906740,16578821642,562667710]
    | 15 => ![1832263010843,117450513725,20280977910,493614924]
    | 16 => ![2507213199989,125257580553,23893580742,360161914]
    | 17 => ![1614577631855,113673906740,15954821735,562667710]
    | 18 => ![1755286832672,113498263743,16910302304,515619462]
    | 23 => ![1840992846672,113835921608,17568336289,491201778]
    | 24 => ![1683267567182,113557225340,16041437833,542045496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt686,rt0,rt283,rt284,rt285,rt519,rt367,rt1,rt13,rt327,rt0,rt2,rt1,rt1,rt2,rt1,rt0,rt2,rt286,rt287,rt0,rt291,rt70,rt86] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt562,rt562,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt70,rt86],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt1,rt2,rt972,rt630,rt631,rt1,rt520,rt1,rt2,(199921745,1286198),rt2,rt1,rt0,rt2,rt13,rt2,rt0,rt1,rt902,rt903,rt1,rt1061,rt417,rt418] [rt42,rt42,rt42,rt42,rt42,rt42,rt196,rt196,rt1,rt0,rt187,rt50,rt50,rt50,rt187,rt50,rt50,rt50,rt187,rt50,rt904,rt1062,rt1063,rt417,rt418],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,(191653059,1354725),rt2,rt0,rt2,rt186,rt2,rt368,rt0,rt0,rt634,rt1,rt2,rt2,rt2,rt1,rt0,rt0,rt1,rt635,rt636,(262760950,949007),rt746,rt254,rt255] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,rt0,rt0,rt142,rt43,rt43,rt43,rt142,rt43,rt43,rt43,rt142,rt43,rt639,rt563,rt747,rt254,rt255],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt7,rt6,rt3,rt3,rt3,rt329,rt0,rt197,rt3,rt2,rt0,rt2,rt3,rt3,rt3,rt2,rt3,rt2,rt6,rt238,rt65,rt5,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt2,rt1,rt51,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt11,rt256,rt71,rt28,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,rt64,rt2,rt369,rt0,rt1,rt2,rt5,rt2,rt5,rt1,rt3,rt0,rt1,rt0,rt641,rt65,rt1,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt2,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt748,rt71,rt28,rt25],
quote90 11937 113549290680 5017598791 146945252 1799051 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt1,(175146889,1491521),rt0,(126365663,2120621),rt1,rt13,rt1,rt1,rt2,rt5,rt1,rt2,rt1,rt0,rt1,(100401279,2706285),(81248136,3373042),rt5,(167329267,1566127),(134867108,1981048),(138817196,1921527)] [rt749,rt749,rt749,rt749,rt749,rt749,(85290876,3208058),(85290876,3208058),rt1,(228180333,1118601),(180239882,1449312),rt419,rt419,rt419,(180239882,1449312),rt419,rt419,rt419,(180239882,1449312),rt419,rt419,(118066900,2280057),(118659420,2268674),(134867108,1981048),(138817196,1921527)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt7,rt0,rt0,rt0,rt1,rt3,rt0,rt197,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt2,rt1,rt238,rt65,rt0,rt3,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt1,rt2,rt51,rt18,rt18,rt18,rt51,rt18,rt18,rt18,rt0,rt18,rt11,rt256,rt71,rt28,rt25],
quote90 11937 113517828624 4837108916 141241144 1885002 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt2,rt2,rt643,rt2,rt2,rt906,rt2,rt5,rt0,rt0,rt0,rt1,rt5,rt1,rt644,rt645,rt5,(167762901,1561172),rt1064,rt1065] [rt48,rt48,rt48,rt48,rt48,rt48,rt241,rt241,rt648,rt648,rt157,rt39,rt39,rt39,rt157,rt39,rt39,rt39,rt157,rt39,rt39,(117636814,2288320),(118966926,2262766),rt1064,rt1065],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt3,rt2,rt7,rt85,rt6,(121669821,2210838),rt3,rt0,rt2,rt14,rt5,rt2,rt1,rt2,rt8,rt0,rt0,rt649,rt65,rt1,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt7,rt7,rt7,rt11,rt11,rt11,rt14,rt11,rt11,rt11,rt6,rt11,rt11,rt750,rt71,rt28,rt25],
quote90 11937 117449731983 4622644872 171872622 1518657 0 0 0 0 0 0 [rt6,rt2,rt6,rt6,rt0,rt0,rt2,rt7,rt2,rt5,rt0,rt2,rt3,rt1,rt2,rt2,rt7,rt7,rt3,rt977,rt978,(273479104,911323),(168915747,1547999),rt420,rt310] [rt92,rt92,rt92,rt92,rt92,rt92,rt370,rt370,rt0,rt1,rt0,rt55,rt55,rt55,(186172777,1400143),rt55,rt55,rt55,rt2,rt55,rt55,rt1066,rt1066,rt420,rt310],
quote90 11937 125256688643 1579301619 202487897 1264931 0 0 0 0 0 0 [rt5,rt1,rt3,rt0,rt0,rt0,rt2,rt982,rt0,rt1,rt1,rt1,rt0,rt0,rt2,rt5,rt3,rt2,rt3,rt983,rt984,rt5,(176548514,1479905),rt1067,rt1068] [rt93,rt93,rt93,rt93,rt93,rt93,rt371,rt371,rt0,rt1,rt521,rt76,rt76,rt76,rt521,rt76,rt76,rt76,rt521,rt76,rt987,(122254780,2199599),(125197132,2143071),rt1067,rt1068],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt1,rt2,rt3,rt141,rt0,rt372,rt3,rt0,rt8,rt0,rt0,rt1,rt2,rt6,rt0,rt0,rt0,rt650,rt65,rt1,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt2,rt0,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt0,rt11,rt11,rt751,rt71,rt28,rt25],
quote90 11937 113497342835 5405534197 143307573 1853865 0 0 0 0 0 0 [rt0,rt0,rt0,rt5,rt0,rt3,(250524950,992341),rt988,rt1,rt5,rt1,rt5,rt0,rt5,rt5,rt5,rt0,rt2,rt1,rt989,rt990,(272069748,916278),(168045251,1557946),rt1069,rt1070] [rt94,rt94,rt94,rt94,rt94,rt94,rt373,rt373,rt651,rt651,rt242,rt56,rt56,rt56,rt242,rt56,rt56,rt56,rt242,rt56,rt56,(117792622,2285327),(119167151,2258919),rt1069,rt1070],
quote90 11937 113835122808 2797160270 148884129 1776896 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt2,rt2,rt1,rt993,rt0,rt2,(221130636,1158437),rt0,rt0,rt2,rt1,rt13,rt0,rt0,rt1,rt994,rt995,rt1,(169014470,1546871),rt1071,rt1072] [rt95,rt95,rt95,rt95,rt95,rt95,rt374,rt374,rt0,rt3,rt0,rt77,rt77,rt77,rt288,rt77,rt77,rt77,rt288,rt77,rt998,(118213091,2277249),(119854461,2245714),rt1071,rt1072],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt421,rt282,rt1,rt652,rt5,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt999,rt1000,rt5,rt752,rt257,rt258] [rt21,rt21,rt21,rt21,rt21,rt21,rt243,rt243,rt0,rt0,rt289,rt78,rt78,rt78,rt0,rt78,rt78,rt78,rt289,rt78,rt1003,rt753,rt754,rt257,rt258],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt13,rt2,rt2,rt0,rt2,rt3,rt1,(133342229,2004026),rt1,rt1,(225777111,1132181),rt0,rt2,rt0,rt0,rt0,rt3,rt1,rt1,(103060581,2629148),(85939748,3181577),(275416450,904511),(170112358,1534325),rt755,rt756] [rt68,rt68,rt68,rt68,rt68,rt68,rt653,rt653,rt1,rt0,rt654,rt198,rt198,rt198,rt654,rt198,rt198,rt198,rt654,rt198,(89484604,3052398),(118789075,2266183),(120633014,2230757),rt755,rt756]]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23749358854484320,42220354565421648,37576350525225160,49805021550361080,32409022566887556,46129708705461816,44336705235526000,51815066688298856⟩,⟨23749357915991876,38822173712815632,33151712252095648,44760675861861136,29548239866261900,42025267557933104,38085730281765472,47098905786378400⟩,⟨14613383098723288,30167860217670608,29833233871994116,37161845911270712,27518031064533628,35178074152357920,33256219763265828,39616223094768064⟩,⟨14613380689530632,28557832983885156,29833231462801460,36403267869942416,24926155098044080,34385190090215028,33256217354073172,38957904551262016⟩,⟨12011046918992716,26756654990346736,28449606971162536,34769049792569900,22940489400281740,32529136457971860,32054104939788100,37466913450701376⟩,⟨10552030701945212,26756654234799612,25161894205181448,33166570076578144,21698506544588136,31873171899285524,29655303022798996,36102904203423104⟩,⟨9710642338277646,23740993316388184,25161891926292248,31676908386644268,20587818633036164,29499779257363164,29309653911785368,34654850200870512⟩,⟨9710642100059062,23740993078169600,23230485489571840,30684918764643672,19681387036921032,29019880190730000,27803679365877192,33733337150540996⟩,⟨4448882098103692,22355914928734252,21299077446475248,29507939104535952,15660800309132284,27679543663293452,25545459242319932,32298456015283328⟩,⟨4448881540216952,20338220530776468,21299076888588508,28582996387994484,15660799751245544,26325318502120940,25545458684433192,31537554412555644⟩,⟨4448881344818324,20338220335377840,21299076693189880,28582996192595856,15660799555846916,26325318306722312,25545458489034564,31537554217157016⟩,⟨3865308093179499,18370967124504780,21299074976386092,27681175871103708,15591110333898786,25004947601714904,25545456772230776,30795673981633304⟩,⟨3865307408500439,18370966439825720,18393446477839268,26129473728658164,14722531705462742,24513540955761024,23479513024126716,29556398270302928⟩,⟨3865307087293919,11703121034039760,12582190528897214,18750134130246852,10379641665471300,17275763670984272,17018908316831630,22165853540405160⟩,⟨7737632528,5116568241932015,6085700343116891,11202260847416378,6891657141579046,12060228466631940,12977349747063406,18145921072116300⟩]
private theorem credit : claim92 p_31_16_0_0_0 mn introIndices startCap (flat92 53011114966710560) qs92 = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg 53011114966710560 ≤ 96027017073319304 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 vx1 96027017073319304 := approve _ lg mn tickets _ success 53011114966710560 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_16_0_0_0 96027017073319304 ≤ 99955100305590317 := by decide +kernel
end p_31_16_0_0_0_v
namespace p_31_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![2245164210167,22269015750,21360014296,0],
vx22,
vx17,
vx9,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,360162008,0],
![10534640253419,629741093115,141744100328,2016476577],
![0,9298687628,4604779712,0],
![30506618134902,602205068108,26357972116,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209672,114029911233,17927272169,480100471]
  | some i => match i.val with
    | 1 => vx23
    | 3 => vx18
    | 4 => vx24
    | 5 => vx25
    | 7 => ![1614577631855,113673906740,15573434385,562667710]
    | 9 => ![1696146373672,113546648758,16875198524,535152292]
    | 10 => vx25
    | 12 => ![1730319028583,113518621684,16666463410,523865846]
    | 13 => ![1614577631855,113673906740,16578821642,562667710]
    | 15 => ![1832263010843,118271024703,20280977910,493614924]
    | 16 => ![2507213199989,126078091531,23893580742,365475176]
    | 17 => ![1614577631855,113673906740,15954821735,562667710]
    | 18 => ![1755286832672,113498142603,16910302304,515619462]
    | 23 => ![1840992846672,113835921608,17568336289,491201778]
    | 24 => ![1683267567182,113557225340,16041437833,542045496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt3,rt925,rt283,rt284,rt285,rt519,rt367,rt3,rt5,rt327,rt1,rt0,rt13,rt5,rt3,rt2,rt0,rt2,rt286,rt287,rt5,rt291,rt70,rt86] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt562,rt0,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt70,rt86],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1073,rt1,rt1,rt630,rt631,rt901,rt520,rt0,rt0,rt2,rt1,rt1,rt2,rt0,rt13,rt2,rt0,rt0,rt902,rt903,rt1,rt1061,rt417,rt418] [rt42,rt42,rt42,rt42,rt42,rt42,rt196,rt196,rt1,rt2,rt187,rt50,rt50,rt50,rt187,rt50,rt50,rt50,rt187,rt50,rt904,rt1062,rt1063,rt417,rt418],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt328,rt0,rt0,rt0,rt293,rt186,rt0,rt368,rt0,rt1,rt634,rt2,rt1,rt2,rt3,rt1,rt1,rt2,rt0,rt635,rt636,rt5,rt746,rt254,rt255] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,rt3,rt1,rt142,rt43,rt43,rt43,rt142,rt43,rt43,rt43,rt142,rt43,rt639,rt563,rt747,rt254,rt255],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt3,rt3,rt3,rt2,rt3,rt1,rt7,rt2,rt1,rt0,rt0,rt7,rt2,rt3,rt3,rt3,rt3,rt3,rt238,rt65,(269493508,925336),rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt2,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt51,rt18,rt11,rt256,rt71,rt28,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt64,rt2,rt369,rt2,rt2,rt1,rt5,rt1,rt5,rt0,rt0,rt1,rt0,rt0,rt641,rt65,rt5,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt2,rt0,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt748,rt71,rt28,rt25],
quote90 11937 113545867088 5017723639 143010086 1858347 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt1,rt0,rt0,(123499308,2175689),rt1,rt1,rt0,rt13,rt1,rt1,rt5,rt0,(277672420,896579),rt1,rt5,(99308691,2737977),(81327681,3369795),rt1,(167376454,1565588),(134879530,1980861),(138825694,1921399)] [rt757,rt757,rt757,rt757,rt757,rt757,(85467337,3200856),(85467337,3200856),(228403730,1117339),rt1,(180416344,1447850),rt422,rt422,rt422,(180416344,1447850),rt422,rt422,rt422,rt0,rt422,rt422,(117770191,2285758),(118692882,2268031),(134879530,1980861),(138825694,1921399)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt8,rt2,rt0,rt3,rt0,rt3,rt2,rt197,rt2,rt2,rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt3,rt238,rt65,rt0,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt1,rt0,rt18,rt18,rt18,rt51,rt18,rt18,rt18,rt2,rt18,rt11,rt256,rt71,rt28,rt25],
quote90 11937 113517828624 4837108916 141241144 1885002 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt1,(168348053,1554486),rt0,rt643,rt0,rt2,rt906,rt1,rt13,rt0,rt0,rt2,rt0,rt1,rt1,rt644,rt645,rt1,(167762901,1561172),rt1064,rt1065] [rt48,rt48,rt48,rt48,rt48,rt48,rt241,rt241,rt648,rt1,rt157,rt39,rt39,rt39,rt157,rt39,rt39,rt39,rt157,rt39,rt39,(117636814,2288320),(118966926,2262766),rt1064,rt1065],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt6,rt6,rt8,rt85,rt2,rt7,rt7,rt2,rt3,rt7,rt1,rt14,rt2,rt8,rt8,rt0,rt2,rt649,rt65,rt2,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt2,rt14,rt0,rt11,rt11,rt11,rt8,rt11,rt11,rt11,rt3,rt11,rt11,rt750,rt71,rt28,rt25],
quote90 11937 118270242961 4591025324 171872622 1518657 0 0 0 0 0 0 [rt3,rt3,rt7,rt2,rt1,rt2,rt0,rt6,rt1,rt0,rt1,rt0,rt7,rt1,rt7,rt0,rt3,rt6,rt7,rt977,rt978,rt5,(168915747,1547999),rt420,rt310] [rt92,rt92,rt92,rt92,rt92,rt92,rt370,rt370,rt0,rt2,rt0,rt55,rt55,rt55,rt2,rt55,rt55,rt55,rt0,rt55,rt55,rt1066,rt1066,rt420,rt310],
quote90 11937 126077199622 1530361966 202487897 1264931 0 0 0 0 0 0 [rt5,rt0,rt0,rt2,rt1,rt1,rt0,rt982,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt13,rt2,rt1,rt3,rt983,rt984,rt1,(176548514,1479905),rt1067,rt1068] [rt93,rt93,rt93,rt93,rt93,rt93,rt371,rt371,rt3,rt1,rt521,rt76,rt76,rt76,rt0,rt76,rt76,rt76,rt1,rt76,rt987,(122254780,2199599),(125197132,2143071),rt1067,rt1068],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt1,rt2,rt2,rt2,rt1,rt372,rt7,rt0,rt6,rt0,rt3,rt1,rt0,rt3,rt0,rt0,rt2,rt650,rt65,rt2,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt2,rt0,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt3,rt11,rt11,rt751,rt71,rt28,rt25],
quote90 11937 113497342835 5405534197 143307573 1853865 0 0 0 0 0 0 [rt2,rt0,rt0,rt5,rt0,rt0,rt1,rt988,rt5,rt1,rt3,rt5,rt1,rt13,rt5,rt1,rt2,rt1,rt0,rt989,rt990,rt1,(168045251,1557946),rt1069,rt1070] [rt94,rt94,rt94,rt94,rt94,rt94,rt373,rt373,rt651,rt651,rt242,rt56,rt56,rt56,rt242,rt56,rt56,rt56,rt242,rt56,rt56,(117792622,2285327),(119167151,2258919),rt1069,rt1070],
quote90 11937 113835122808 2797160270 148884129 1776896 0 0 0 0 0 0 [rt5,rt0,rt1,rt2,rt2,rt0,rt0,rt993,rt3,rt3,rt1,rt2,rt0,rt0,rt0,rt13,rt2,rt0,rt1,rt994,rt995,rt5,(169014470,1546871),rt1071,rt1072] [rt95,rt95,rt95,rt95,rt95,rt95,rt374,rt374,rt0,rt0,rt288,rt77,rt77,rt77,rt288,rt77,rt77,rt77,rt288,rt77,rt998,(118213091,2277249),(119854461,2245714),rt1071,rt1072],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [rt5,rt5,rt5,rt970,rt421,rt282,rt0,rt652,rt5,rt1,rt2,rt1,rt1,rt3,rt1,rt5,rt2,rt1,rt3,rt999,rt1000,rt1,rt752,rt257,rt258] [rt21,rt21,rt21,rt21,rt21,rt21,rt243,rt243,rt0,rt2,rt289,rt78,rt78,rt78,rt289,rt78,rt78,rt78,rt289,rt78,rt1003,rt753,rt754,rt257,rt258],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt0,(181083492,1442321),rt2,(129993587,2054484),rt0,rt2,(222980823,1147982),rt0,rt1,rt2,rt1,rt2,rt2,rt0,rt2,(101784158,2666172),(84854575,3225863),rt1,(169468628,1541681),rt758,rt759] [rt20,rt20,rt20,rt20,rt20,rt20,rt760,rt760,rt1,rt0,rt926,rt211,rt211,rt211,rt0,rt211,rt211,rt211,rt926,rt211,(88354670,3091559),(118442443,2272842),(120176521,2239527),rt758,rt759]]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087877221499580,40558872932436912,35914868892240428,48143539917376352,30747540933902824,44468227072477088,42675223602541264,50153585055314128⟩,⟨22087876283007144,37160692079830896,31490230619110920,43099194228876400,27886758233277168,40363785924948376,36424248648780752,45437424153393680⟩,⟨20091694063187080,27682018969716284,28171752239009388,35500364278285988,25856549431548896,33516592519373192,31594738130281096,37954741461783336⟩,⟨12951899056545906,26896351350900432,28171749829816732,34741786236957684,23264673465059348,32723708457230304,31594735721088440,37296422918277288⟩,⟨10349565286007986,25095173357362008,26788125338177808,33107568159585168,21279007767297012,30867654824987124,30392623306803364,35805431817716644⟩,⟨8890549347815636,25095172880670068,23500412851051904,31505088722448596,20037025190458592,30211690545155964,27993821668669444,34441422849293560⟩,⟨8049160715353337,22079511693463868,23500410303367940,30015426763719952,18926337010111844,27838297634438856,27648172288861048,32993368577946196⟩,⟨8049160477134761,22079511455245292,21569003866647536,29023437141719368,18019905413996728,27358398567805696,26142197742952884,32071855527616716⟩,⟨2787400475179412,20694433305809952,19637595823550944,27846457481611640,13999318686208004,26018062040369148,23883977619395624,30636974392359044⟩,⟨2787399917292668,18676738907852164,19637595265664200,26921514765070172,13999318128321260,24663836879196636,23883977061508880,29876072789631348⟩,⟨2787399721894036,18676738712453532,19637595070265568,26921514569671540,13999317932922628,24663836683798004,23883976866110248,29876072594232716⟩,⟨2203826470255200,16709485501580474,19637593353461780,26019694248179392,13929628710974488,23343465978790600,23883975149306460,29134192358709000⟩,⟨2203825785576140,16709484816901414,16731964854914956,24467992105733848,13061050082538444,22852059332836716,21818031401202408,27894916647378624⟩,⟨2203825464369638,10041639411115540,10920708905972928,17088652507322548,8718160042547020,15614282048059984,15357426693907360,20504371917480888⟩,⟨2823769742,4922483282615238,5373614103964009,10296094562809504,6137864512853572,11110828168997756,11511475793047840,16484439449192022⟩]
private theorem credit : claim92 p_31_17_0_0_0 mn introIndices startCap (flat92 51349633333725824) qs92 = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg 51349633333725824 ≤ 94362676819147724 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 vx1 94362676819147724 := approve _ lg mn tickets _ success 51349633333725824 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_17_0_0_0 94362676819147724 ≤ 98141772864268793 := by decide +kernel
end p_31_17_0_0_0_v
namespace p_31_17_17_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![2245164210167,9717947455,21360014296,0],
![0,156794413116,839303013,0],
vx0,
vx9,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,550463994028,230539162,0],
![7178721024173,0,141873693468,2032201880],
![0,50379811656,22368604379,0],
![32017891965978,640482148997,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905132526,113495161222,16762258410,564696363]
  | some i => match i.val with
    | 1 => ![339162344146,51041107850,8669967009,546763034]
    | 3 => ![763680101007,58411093628,12815878909,268669756]
    | 4 => vx24
    | 5 => ![1614577594025,113767646812,15386827405,568760112]
    | 7 => ![1614577596639,113673925738,15573434385,562668123]
    | 9 => ![1672896744305,123727006294,19447454034,542831212]
    | 10 => ![1614577594025,113767646812,15386827405,568760112]
    | 12 => ![1730319028583,122865283150,16666463410,523865846]
    | 13 => ![1614577596639,113673925738,16578821642,562668123]
    | 15 => ![1957694239493,130487167834,19863512735,459744728]
    | 16 => ![2804102370983,127804550554,27153211093,448794028]
    | 17 => ![1614577596639,113673925738,15954821735,562668123]
    | 18 => ![1777064155672,113527205722,17617189790,564334848]
    | 23 => ![2088216381922,130648565374,19931210235,430068390]
    | 24 => ![1768770322622,123369787906,16878059233,511166080]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt686,rt2,rt283,rt284,rt285,rt519,rt367,rt0,rt1,rt327,rt13,rt2,rt5,(286740622,864696),rt2,rt0,rt0,rt0,rt286,rt287,(196480095,1314721),(121356921,2216849),rt137,rt87] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt562,rt562,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt137,rt87],
quote90 11937 58410308293 8100120899 251291681 989332 194179929 1333783 157785143 1675186 113414803 2377604 [rt0,(217911505,1176627),rt0,(204704743,1251253),(185075526,1409237),(136469803,1956898),(208027633,1232477),(102729666,2638747),rt1,rt1,rt2,rt1,rt2,rt3,rt1,rt5,rt2,rt0,rt5,(91391793,2986301),(75818716,3625132),rt1,(126157637,2124617),(128527758,2079082),(135051828,1978265)] [rt149,rt149,rt149,rt149,rt149,rt149,(73246316,3758077),(73246316,3758077),rt1,rt2,(168195323,1556231),rt423,rt423,rt423,(168195323,1556231),rt423,rt423,rt423,(168195323,1556231),rt423,rt423,(115620235,2327063),(117440074,2292100),(128527758,2079082),(135051828,1978265)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt328,rt0,rt0,rt1074,rt293,rt186,rt0,rt368,rt0,rt3,rt634,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt0,rt635,rt636,(201317484,1274630),(124344758,2159447),(128050520,2088251),(134725333,1983184)] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,rt0,rt2,rt142,rt43,rt43,rt43,rt142,rt43,rt43,rt43,rt142,rt43,rt639,rt563,(115752466,2324522),(128050520,2088251),(134725333,1983184)],
quote90 11937 113766848589 5122905645 130396771 2048409 0 0 0 0 0 0 [rt6,rt3,rt8,rt7,rt6,rt329,rt2,rt197,rt7,rt1,rt1,rt3,rt3,rt1,rt6,rt2,rt7,rt6,rt6,rt238,rt65,rt0,rt927,rt311,rt312] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt1,rt51,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt51,rt18,rt11,(115198433,2335166),rt928,rt311,rt312],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt1,rt64,rt1,rt369,rt2,rt0,rt3,rt1,rt2,rt5,rt2,rt0,rt3,rt0,rt1,rt641,rt65,(208050042,1232350),rt927,rt311,rt312] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt1,rt1,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt6,rt928,rt311,rt312],
quote90 11937 123726168951 4646479655 164808862 1594927 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt1,(196438868,1315062),rt0,(139377428,1913085),rt0,rt5,rt0,rt13,rt1,rt1,rt13,rt1,rt1,rt0,rt0,(105361057,2569751),(80884461,3387883),rt0,(129162667,2067004),(129318829,2064651),(135593027,1970110)] [rt761,rt761,rt761,rt761,rt761,rt761,(84484103,3240982),(84484103,3240982),(227158974,1124373),(227158974,1124373),(179433110,1455999),rt424,rt424,rt424,(179433110,1455999),rt424,rt424,rt424,(179433110,1455999),rt424,rt424,(117867772,2283883),(120237454,2238356),(129318829,2064651),(135593027,1970110)],
quote90 11937 113766848589 5475164054 130396771 2048409 0 0 0 0 0 0 [rt7,rt2,rt2,rt1,rt2,rt6,rt0,rt197,rt0,rt3,rt0,rt3,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt238,rt65,rt3,rt927,rt311,rt312] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt1,rt1,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt2,rt18,rt11,(115198433,2335166),rt928,rt311,rt312],
quote90 11937 122864464287 4481901053 141241144 1885002 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt0,(168348053,1554486),rt1,rt643,rt5,rt1,rt906,rt1,rt1,rt0,rt0,rt1,rt1,rt13,rt3,rt644,rt645,rt1,(129812034,2057220),(129489775,2062075),(135709977,1968348)] [rt48,rt48,rt48,rt48,rt48,rt48,rt241,rt241,rt1,rt648,rt0,rt39,rt39,rt39,rt157,rt39,rt39,rt39,rt157,rt39,rt39,(117636814,2288320),(120841950,2226743),(129489775,2062075),(135709977,1968348)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt6,rt7,rt6,rt85,rt6,rt7,rt3,rt1,rt2,rt7,rt2,rt7,rt0,rt2,rt6,rt1,rt1,rt649,rt65,rt0,rt927,rt311,rt312] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt6,rt7,rt2,rt11,rt11,rt11,rt6,rt11,rt11,rt11,rt6,rt11,rt11,rt6,rt928,rt311,rt312],
quote90 11937 130486322927 4120261451 168334782 1554637 0 0 0 0 0 0 [rt6,rt6,rt7,rt6,rt0,(200641480,1280233),rt3,(141945691,1874386),rt0,rt0,rt2,rt1,rt8,rt2,rt8,rt0,rt8,rt6,rt2,(106340019,2546395),(86313726,3166315),rt1,(132383338,2018474),(130166668,2051876),(136173063,1961370)] [rt762,rt762,rt762,rt762,rt762,rt762,(96528319,2818626),(96528319,2818626),rt0,rt1,rt0,rt425,rt425,rt425,(191477325,1356181),rt425,rt425,rt425,rt2,rt425,rt425,(119679657,2249073),(123235575,2180756),(130166668,2051876),(136173063,1961370)],
quote90 11937 127803745432 1427381561 230111887 1107687 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt1,rt0,rt2,(186943829,1393753),rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt0,rt3,rt1,rt2,(123492250,2175825),(102449307,2646879),rt1,(141955058,1874245),(132686415,2013908),(137896908,1935394)] [rt763,rt763,rt763,rt763,rt763,rt763,(132323296,2019379),(132323296,2019379),rt0,rt3,(227272303,1123732),rt426,rt426,rt426,(227272303,1123732),rt426,rt426,rt426,rt1,rt426,rt426,(118960661,2262886),(132145884,2022052),(132686415,2013908),(137896908,1935394)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt8,rt0,rt8,rt7,rt141,rt1,rt372,rt3,rt0,rt3,rt1,rt0,rt2,rt1,rt8,rt0,rt1,rt0,rt650,rt65,rt0,rt927,rt311,rt312] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt1,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt2,rt11,rt11,rt6,rt928,rt311,rt312],
quote90 11937 113526338984 5404571530 149298147 1772165 0 0 0 0 0 0 [rt2,rt2,rt1,rt5,rt0,rt2,rt5,(128079501,2087694),rt5,rt1,rt1,rt13,rt0,rt5,rt5,rt1,rt1,rt2,rt2,(101054553,2687336),(82870264,3306843),(211025002,1215540),(130340656,2049254),(129628934,2059979),(135805181,1966913)] [rt764,rt764,rt764,rt764,rt764,rt764,(88889384,3073027),(88889384,3073027),rt1,(232735977,1092859),(183838390,1419490),rt427,rt427,rt427,(183838390,1419490),rt427,rt427,rt427,(183838390,1419490),rt427,rt427,(115128693,2336714),(121334044,2217289),(129628934,2059979),(135805181,1966913)],
quote90 11937 130647715617 1870502098 168908489 1548082 0 0 0 0 0 0 [rt5,rt0,rt5,rt0,rt0,rt0,rt0,(142363577,1868089),rt0,rt1,(233310401,1089613),rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt2,(106499307,2542595),(88801947,3076057),(216721886,1183349),(133859365,1996233),(130555231,2046021),(136438892,1957364)] [rt765,rt765,rt765,rt765,rt765,rt765,(102048159,2658515),(102048159,2658515),rt1,rt1,rt0,rt564,rt564,rt564,(196997165,1310435),rt564,rt564,rt564,(196997165,1310435),rt564,(92464865,2949111),(119722914,2248242),(124609608,2154358),(130555231,2046021),(136438892,1957364)],
quote90 11937 123368914572 986967386 143034328 1857982 0 0 0 0 0 0 [rt1,rt0,rt13,rt5,(231206245,1101503),(170485383,1530153),rt1,(123516965,2175350),rt1,rt0,rt0,rt0,rt3,rt1,rt1,rt5,rt1,rt1,rt2,(99315422,2737782),(82712157,3313295),(210873154,1216398),(130246866,2050667),(129604244,2060351),(135788289,1967168)] [rt8,rt8,rt8,rt8,rt8,rt8,(88538641,3085183),(88538641,3085183),rt0,rt1,(183487648,1422396),rt565,rt565,rt565,(183487648,1422396),rt565,rt565,rt565,(183487648,1422396),rt565,(86123881,3174063),(117772019,2285723),(121246735,2218966),(129604244,2060351),(135788289,1967168)],
quote90 11937 113494373924 2752726924 142052965 1872770 0 0 0 0 0 0 [rt3,rt0,rt2,rt1,rt1,rt1043,rt3,(122802146,2189083),rt2,rt2,(216975598,1181915),rt0,rt0,rt1,rt1,rt2,rt2,rt0,rt2,(99042950,2745685),(82524091,3320970),rt0,(130135304,2052348),(129574875,2060793),(135768197,1967470)] [rt30,rt30,rt30,rt30,rt30,rt30,rt1075,rt1075,rt1,rt0,rt766,rt212,rt212,rt212,rt766,rt212,rt212,rt212,rt766,rt212,(85928058,3182054),(115118976,2336945),(121142882,2220961),(129574875,2060793),(135768197,1967470)]]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216991576502976,38687987287440304,34043983247243816,46272654272379744,28876655288906216,42597341427480472,40804337957544656,48282699410317504⟩,⟨20216991409157080,35289807205980840,29619345745260856,41228309355026336,26015873359427104,38492901051098320,34553363774930680,43566539279543616⟩,⟨11074904618770606,26635807752608624,26300867365159316,33629479404435916,23985664557698832,31645707645523116,29723853256431024,36083856587933304⟩,⟨11074902922168930,25025116082504412,26300865668557640,32870902075698596,21391052144258020,30852824295971204,29723851559829348,35425538757018236⟩,⟨8478679094825641,23224287166179664,24916683513075616,31236583432192908,19408121576114668,28996345388608472,28521737115620980,33934507149698268⟩,⟨7018020347259529,23224284592667120,21629080055913080,29634121605477716,18166136902455644,28340427108001744,26122882868491932,32570423290048448⟩,⟨6171749195996190,20208318824484612,21629078261651716,28144392347956564,17052567396628874,25967104765459596,25777203934801424,31122377470295064⟩,⟨6171748957777610,20208318586266032,19696911890226192,27152382919303988,16145832308357570,25487205698826436,24270814776054188,30200836041916384⟩,⟨916378507854715,18361379586698544,17218474644094360,23439183049017996,12128296718883300,24146803213475488,22012463260050256,28765902081351772⟩,⟨916377335364755,16395744489831816,17218473471604400,22738256985832416,12128295546393340,22753018652502208,22012462087560296,28004950055757412⟩,⟨916376635952823,16395743790419884,17218472772192468,22738256286420484,12128294846981408,22753017953090280,22012461388148364,28004949356345480⟩,⟨332701226046344,14479246991027124,17218469049067060,22054850794866840,12058503466765632,21437572321589488,22012457665022956,27263018551443284⟩,⟨332690241031863,14479236006012644,14404163426882460,20792239175879076,11189914537994168,20922129830607424,19912766099798936,25884702773632868⟩,⟨332690072713649,8687352970147949,7908776428357214,14381039897733482,6847024650891030,13637479141812492,13364404777744892,18255712542668996⟩,⟨562519864,4709810165073473,4444162200638284,9153971803191892,5109868651002957,9866880772670294,9554030289121376,14311042410788712⟩]
private theorem credit : claim92 p_31_17_17_0_0 mn introIndices startCap (flat92 49478747837866048) qs92 = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg 49478747837866048 ≤ 91901324521016834 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 vx1 91901324521016834 := approve _ lg mn tickets _ success 49478747837866048 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_17_17_0_0 91901324521016834 ≤ 95498609306282535 := by decide +kernel
end p_31_17_17_0_0_v
namespace p_31_19_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![2367153954973,9189087512,23365251603,0],
vx0,
![0,145368000531,0,0],
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,628871601496,0,0],
![10534640253419,0,142104262336,1981667014],
![0,6240615069,30962751827,0],
![30506618134902,467739807442,0,0],
![22856032845581,128288333459,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187244,105684798215,17927268689,480100325]
  | some i => match i.val with
    | 1 => ![339162335895,51041102788,8669967013,546762948]
    | 3 => ![738978220801,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541544,306567903]
    | 5 => ![1347123775873,103893625805,15386824367,562667773]
    | 7 => ![1347123775873,103893783586,15573434366,562667773]
    | 9 => ![1390025882873,104096294160,16251631811,545568805]
    | 10 => ![1347123775873,103893783586,15386824367,562667773]
    | 12 => ![1416999092934,104255358160,16184937924,534818605]
    | 13 => ![1347123775873,103893783586,16578821642,562667773]
    | 15 => ![1514378384076,106082931953,19906446304,498376246]
    | 16 => ![2140237161294,115703723756,22888707606,384780870]
    | 17 => ![1347123775873,103893783586,15954821736,562667773]
    | 18 => ![1450343981226,104452013882,16565802842,521528701]
    | 23 => ![1522649536295,105143293496,17391674841,495635936]
    | 24 => ![1342911522006,103919443630,15338712536,564866697]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt294,rt0,rt298,rt244,rt245,rt375,rt330,rt1,rt5,rt327,rt5,rt0,rt5,rt5,rt2,rt1,rt1,rt1,rt286,rt287,rt5,rt291,rt70,rt86] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt428,rt428,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt70,rt86],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt0,rt3,rt522,rt331,rt332,rt333,rt334,rt2,rt3,rt0,rt2,rt0,rt0,rt1,rt5,rt1,rt3,rt0,rt1076,rt1077,rt5,(163829159,1606122),rt1078,rt1079] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,rt0,rt3,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt1080,(116177363,2316359),rt1078,rt1079],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt2,rt0,rt915,rt246,rt2,rt336,rt0,rt0,rt1081,rt1,rt0,rt2,rt1,rt3,rt3,rt2,rt2,rt1082,rt1083,rt1,(162237005,1624315),rt767,rt768] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,rt1,rt1,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt929,(115048307,2338631),rt767,rt768],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt7,rt2,rt7,rt7,rt7,rt290,rt0,rt158,rt0,rt0,rt1,rt2,rt3,rt0,rt2,rt6,rt2,rt6,rt8,rt429,rt138,rt5,rt213,rt70,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt0,rt3,rt3,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt769,rt152,rt70,rt72],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt1,rt64,rt1,rt338,rt3,rt2,rt1,rt5,rt1,rt5,rt1,rt2,rt3,rt0,rt2,rt1084,rt138,rt5,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt0,rt1,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt930,rt152,rt82,rt72],
quote90 11937 104095505811 5362348958 137725620 1937975 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,(164157833,1602366),rt0,rt6,rt0,rt0,rt0,rt1,rt2,rt5,rt1,rt1,rt1,rt0,rt1,(98878391,2750459),(79330527,3458443),rt5,(166191730,1579125),(134567653,1985560),(138612328,1924614)] [rt770,rt770,rt770,rt770,rt770,rt770,(75877873,3622324),(75877873,3622324),rt1,rt1,(175985881,1484568),rt430,rt430,rt430,(175985881,1484568),rt430,rt430,rt430,(175985881,1484568),rt430,rt430,(117653337,2288003),(117852751,2284171),(134567653,1985560),(138612328,1924614)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt1,rt2,rt2,rt158,rt1,rt6,rt0,rt6,rt1,rt1,rt0,rt2,rt0,rt0,rt3,rt429,rt138,rt2,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt1,rt3,rt2,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt769,rt152,rt82,rt72],
quote90 11937 104254576023 5189147905 137160420 1946492 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt0,rt1085,rt0,rt1086,rt1,rt0,rt1,rt0,rt5,rt0,rt3,rt1,rt0,rt1,rt2,rt1087,rt1088,rt5,(166496762,1575640),rt1089,rt1090] [rt103,rt103,rt103,rt103,rt103,rt103,rt431,rt431,rt0,rt0,rt261,rt60,rt60,rt60,rt261,rt60,rt60,rt60,rt261,rt60,rt60,(117610721,2288821),(118069060,2280016),rt1089,rt1090],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt1,rt7,rt6,rt3,rt7,rt3,rt8,rt7,rt7,rt2,rt2,rt6,rt1,rt3,rt0,rt2,rt3,rt0,rt1,rt1091,rt138,rt1,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt7,rt7,rt7,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt6,rt10,rt10,rt152,rt152,rt82,rt72],
quote90 11937 106082040968 5060714880 168698627 1550480 0 0 0 0 0 0 [rt8,rt2,rt6,rt3,rt1,rt0,rt0,rt6,rt1,rt1,rt2,rt0,rt7,rt1,rt8,rt1,rt2,rt2,rt0,(107477955,2519246),(81701135,3354555),rt5,(167597989,1563056),rt1092,rt86] [rt104,rt104,rt104,rt104,rt104,rt104,rt1093,rt1093,rt3,rt0,(181244809,1440984),rt168,rt168,rt168,(181244809,1440984),rt168,rt168,rt168,rt2,rt168,rt168,rt1094,rt1094,rt1092,rt86],
quote90 11937 115702913172 2149139766 193972026 1335506 0 0 0 0 0 0 [rt5,rt2,rt5,rt1,rt3,rt2,rt0,(156142913,1693951),rt0,rt2,rt5,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt2,(114495040,2351831),(93632251,2908653),rt5,(174675596,1495427),(136801023,1951907),(140140253,1901591)] [rt262,rt262,rt262,rt262,rt262,rt262,rt1095,rt1095,rt0,rt0,rt1096,rt169,rt169,rt169,rt1096,rt169,rt169,rt169,rt1096,rt169,rt169,(121894280,2206525),(123868976,2168587),(136801023,1951907),(140140253,1901591)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt3,rt3,rt1,rt8,rt6,rt2,rt0,rt339,rt3,rt2,rt6,rt0,rt0,rt0,rt2,rt2,rt2,rt0,rt2,rt1097,rt138,rt2,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt6,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt0,rt10,rt10,(117463682,2291646),rt152,rt82,rt72],
quote90 11937 104451221824 5705863905 140388088 1897856 0 0 0 0 0 0 [rt1,rt0,rt0,rt5,rt0,(167331279,1566104),rt1,(117112637,2298391),rt5,rt5,rt0,rt5,rt2,rt5,rt5,rt5,rt1,rt0,rt1,(99617618,2729016),(80480409,3404373),(270173214,922946),(166873847,1571331),(134747219,1982855),(138735175,1922763)] [rt263,rt263,rt263,rt263,rt263,rt263,rt1098,rt1098,(237851076,1063956),rt0,rt771,rt170,rt170,rt170,rt771,rt170,rt170,rt170,rt771,rt170,rt170,(117854085,2284146),(118336465,2274878),(134747219,1982855),(138735175,1922763)],
quote90 11937 105142503431 3276270594 147387002 1794003 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt0,rt2,rt1,(122210612,2200448),rt0,rt1,(222491608,1150746),rt2,rt0,rt1,rt2,rt1,rt0,rt0,rt2,(101560846,2672650),(81858813,3348120),rt5,(167691524,1561988),(134962472,1979611),(138882437,1920544)] [rt264,rt264,rt264,rt264,rt264,rt264,rt1099,rt1099,rt2,rt0,rt772,rt171,rt171,rt171,rt772,rt171,rt171,rt171,rt772,rt171,rt171,(118381799,2274007),(118916310,2263738),(134962472,1979611),(138882437,1920544)],
quote90 11937 103918655913 2254174774 129989013 2054553 0 0 0 0 0 0 [rt5,rt1,rt5,rt1016,rt910,rt526,rt911,rt912,rt13,rt2,rt1,rt1,rt0,rt0,rt0,rt13,rt2,rt2,rt1,(96730345,2812766),(78432359,3501075),rt5,(165658932,1585214),rt1100,rt1101] [rt44,rt44,rt44,rt44,rt44,rt44,rt296,rt296,rt1,(230957307,1102910),rt773,rt172,rt172,rt172,rt773,rt172,rt172,rt172,rt773,rt172,rt172,(117070002,2299210),(117474924,2291430),rt1100,rt1101],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt913,rt1,rt2,(225252402,1135146),rt1,rt1,rt0,rt2,rt0,rt2,rt0,rt0,(102821067,2636095),(82752735,3311639),(272355592,915273),(168221804,1555928),rt1102,rt1103] [rt20,rt20,rt20,rt20,rt20,rt20,rt297,rt297,rt0,rt0,rt774,rt173,rt173,rt173,rt774,rt173,rt173,rt173,rt774,rt173,rt173,(118724031,2267432),(119292351,2256514),rt1102,rt1103]]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905037488662248,37376033199599568,32732029159403088,44960700184539008,27564701201065484,41285387339639744,39492383869703936,46970745322476784⟩,⟨18905037261132700,33977853057956460,28307391597236468,39916355207001960,24703919211402724,37180946903073928,33241409626906300,42254585131519232⟩,⟨18278219089026536,25461053197073032,24988913104302328,32317525143578932,22643419605523728,30333753384666132,28411898995574036,34771902327076280⟩,⟨12218696479783546,24717564731587532,24988910976316376,31558947383457332,21156650048987608,29537734251470704,28411896867588084,34113584064776936⟩,⟨9813739047141238,23127674248379516,23827967511843744,30032710016051756,19412900106160968,27926330499272568,27318752053179696,32644536848733284⟩,⟨8949451878010319,23127673732978924,21025121303502648,28651702347116716,18322085834053588,27381028137179584,25202074347821644,31354395891131028⟩,⟨7512660407300563,20489110996293500,21025106580185820,27232391151557812,17287655410264720,25294691404178488,24880755544172584,29980438462676824⟩,⟨7512660157774775,20489110746767712,19336050559049376,26389480882623984,16473072243825254,24894226120662284,23548653843003404,29144283251820836⟩,⟨2534208790184169,19501356441740884,17646978141584806,25372458876849032,12901240279490988,23761844240363276,21531177632012228,27853547185888448⟩,⟨2534208620852037,17589564987726308,17646977972252674,24501982004951920,12901240110158856,22538114047270888,21531177462680096,27141167348513924⟩,⟨2534208223518897,17589564590393168,17646977574919534,24501981607618780,12901239712825716,22538113649937748,21531177065346956,27141166951180784⟩,⟨2199067770735786,15725553029714368,17646962516806122,23653251764504508,12827239398619946,21344961818658088,21531162007233544,26446581716726040⟩,⟨2199067619848186,15725552878826768,15072313241573464,22331968491151884,12039967275296482,20928709164885768,19709530692194036,25354508390851172⟩,⟨1693152709827053,10187535187755538,9923014817263500,15690844970503256,8103607237497310,14448700700132222,13954229016794498,18721414969677116⟩,⟨1377696524,4749437609152285,4781362937688127,9530799169143888,5582570151579328,10382489571621074,10363931711570930,15163851131612678⟩]
private theorem credit : claim92 p_31_19_0_0_0 mn introIndices startCap (flat92 48166792001258640) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg 48166792001258640 ≤ 90003575883007809 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 vx1 90003575883007809 := approve _ lg mn tickets _ success 48166792001258640 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_19_0_0_0 90003575883007809 ≤ 93782671928128878 := by decide +kernel
end p_31_19_0_0_0_v
namespace p_31_19_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![1989980728783,6714957191,23365251603,0],
![0,147842130852,0,0],
![377173226191,0,0,0],
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,142104232630,0],
![7178721024173,548267504871,0,2088426272],
![0,682872852593,8423917023,0],
![32017891965978,0,13944687356,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187243,105684817680,17927268720,480100672]
  | some i => match i.val with
    | 1 => ![339162344145,51041102788,8669967013,546762948]
    | 3 => ![738978235257,59395480719,13236652599,259662526]
    | 4 => ![598187407800,55423529064,11628541544,306567903]
    | 5 => ![1347123775872,103893694536,15386824367,562667773]
    | 7 => ![1347123775872,103893694536,15573434266,562667773]
    | 9 => ![1380249857105,112197098916,17339548121,549464953]
    | 10 => ![1347123775872,103893694536,15386824367,562667773]
    | 12 => ![1416999081683,114023910120,16184937924,534818605]
    | 13 => ![1347123775872,103893694536,16578821642,562667773]
    | 15 => ![1514378506872,123651035172,19906446736,498376246]
    | 16 => ![2140237161293,130760785548,22888707606,369870926]
    | 17 => ![1347123775872,103893694536,15954821628,562667773]
    | 18 => ![1450344005897,109547082960,16565802842,521528701]
    | 23 => ![1522649547653,117655691256,17391674841,495635936]
    | 24 => ![1342911502277,112761430500,15338712536,564866697]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt294,rt914,rt3,rt244,rt245,rt375,rt330,rt2,rt5,rt2,rt1,rt0,rt1,rt5,rt0,rt1,rt0,rt1,rt286,rt287,(196480095,1314721),(121356921,2216849),rt137,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt428,rt428,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt137,rt87],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt909,rt2,rt522,rt331,rt332,rt333,rt334,rt2,rt2,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt3,rt3,rt1076,rt1077,(203800317,1256364),(125878293,2129984),rt775,rt776] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,rt1,rt0,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt1080,(117180033,2297096),rt775,rt776],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,rt2,rt0,rt0,rt2,rt246,rt3,rt336,rt0,rt0,rt1081,rt3,rt1,rt1,rt0,rt1,rt1,rt3,rt3,rt1082,rt1083,(201222576,1275417),(124286138,2160573),rt313,rt314] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,(211540329,1212628),rt0,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt929,(115697897,2325571),rt313,rt314],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt3,rt6,rt0,rt3,rt6,rt3,rt1,rt158,rt2,rt3,rt2,rt2,rt6,rt0,rt6,rt3,rt7,rt3,rt0,rt429,rt138,rt1,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt2,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt2,rt10,rt10,rt931,rt316,rt35,rt36],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt0,rt64,rt0,rt338,rt0,rt2,rt2,rt5,rt3,rt1,rt0,rt2,rt2,rt0,rt0,rt1084,rt138,(206839890,1239188),rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,(232275972,1095459),rt0,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt931,rt316,rt35,rt36],
quote90 11937 112196240639 5066940323 146945252 1799051 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt3,(175146889,1491521),rt1,(121888843,2206630),rt2,rt5,rt3,rt1,rt0,rt5,rt13,rt0,rt5,rt3,rt13,(101438195,2676208),(79144163,3467289),rt1,(128130311,2086718),(129047063,2069105),(135407102,1972911)] [rt777,rt777,rt777,rt777,rt777,rt777,(75464445,3641948),(75464445,3641948),(242197960,1039393),rt1,(175572453,1487994),rt432,rt432,rt432,(175572453,1487994),rt432,rt432,rt432,rt0,rt432,rt432,(116918746,2302116),(119276436,2256820),(129047063,2069105),(135407102,1972911)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt6,rt3,rt158,rt0,rt6,rt0,rt6,rt2,rt0,rt0,rt2,rt1,rt0,rt0,rt429,rt138,rt1,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt1,rt0,rt2,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt2,rt10,rt10,rt931,rt316,rt35,rt36],
quote90 11937 114023063972 4817908043 137160420 1946492 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,(221711435,1155155),rt1085,rt1,rt1086,rt0,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt3,rt5,rt2,rt1087,rt1088,rt1,(128545895,2078734),rt1104,rt1105] [rt103,rt103,rt103,rt103,rt103,rt103,rt431,rt431,rt2,rt2,rt261,rt60,rt60,rt60,rt261,rt60,rt60,rt60,rt261,rt60,rt60,(117408379,2292709),(119663302,2249387),rt1104,rt1105],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt2,rt3,rt7,rt85,rt6,rt523,rt6,rt3,rt3,rt2,rt0,rt3,rt3,rt3,rt7,rt3,rt0,rt1091,rt138,rt0,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt2,rt7,rt10,rt10,rt10,rt8,rt10,rt10,rt10,rt0,rt10,rt10,rt931,rt316,rt35,rt36],
quote90 11937 123650186612 4383701606 168698627 1550480 0 0 0 0 0 0 [rt0,rt6,rt6,rt6,rt0,rt0,rt2,rt3,rt0,rt2,rt0,rt0,rt3,rt0,rt7,rt0,rt6,rt3,rt7,(107477955,2519246),(81701135,3354555),rt1,(129647122,2059705),rt1106,rt1107] [rt104,rt104,rt104,rt104,rt104,rt104,rt1093,rt1093,rt0,rt2,rt0,rt168,rt168,rt168,rt0,rt168,rt168,rt168,rt2,rt168,rt168,(119988682,2243136),(120688434,2229692),rt1106,rt1107],
quote90 11937 130759984134 1251055711 193972026 1335506 0 0 0 0 0 0 [rt1,rt1,rt5,rt2,rt0,rt0,rt0,(156142913,1693951),rt2,rt0,rt5,rt3,rt2,rt0,rt1,rt1,rt2,rt0,rt0,(114495040,2351831),(93632251,2908653),rt1,(136724729,1953057),(131309536,2034655),(136954938,1949588)] [rt262,rt262,rt262,rt262,rt262,rt262,rt1095,rt1095,rt0,rt2,rt1096,rt169,rt169,rt169,rt1,rt169,rt169,rt169,rt1,rt169,rt169,(121894280,2206525),(127276974,2103113),(131309536,2034655),(136954938,1949588)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt0,rt6,rt3,rt141,rt0,rt339,rt6,rt1,rt14,rt1,rt1,rt0,rt0,rt7,rt2,rt2,rt1,rt1097,rt138,rt2,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt2,rt0,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt931,rt316,rt35,rt36],
quote90 11937 109546204942 5536711316 140388088 1897856 0 0 0 0 0 0 [rt1,rt0,rt2,rt5,rt1,(167331279,1566104),(237153150,1067900),(117112637,2298391),rt5,rt1,rt0,rt13,rt2,rt1,rt1,rt13,rt1,rt1,rt1,(99617618,2729016),(80480409,3404373),(208729748,1228509),(128922981,2071489),(129255732,2065602),(135549860,1970760)] [rt263,rt263,rt263,rt263,rt263,rt263,rt1098,rt1098,rt1,(237851076,1063956),rt771,rt170,rt170,rt170,rt771,rt170,rt170,rt170,rt771,rt170,rt170,(116208473,2315762),(120014331,2242643),(129255732,2065602),(135549860,1970760)],
quote90 11937 117654897471 2586626092 147387002 1794003 0 0 0 0 0 0 [rt13,rt2,rt0,rt2,(238242074,1061746),rt0,rt0,(122210612,2200448),rt1,rt2,(222491608,1150746),rt0,rt2,rt3,rt1,rt5,rt1,rt0,rt0,(101560846,2672650),(81858813,3348120),(210053589,1221029),(129740658,2058295),(129470985,2062359),(135697122,1968541)] [rt264,rt264,rt264,rt264,rt264,rt264,rt1099,rt1099,rt1,rt2,rt772,rt171,rt171,rt171,rt772,rt171,rt171,rt171,rt772,rt171,rt171,(118381799,2274007),(120775506,2228019),(129470985,2062359),(135697122,1968541)],
quote90 11937 112760574474 1678113307 129989013 2054553 0 0 0 0 0 0 [(306774187,794259),rt1,rt1,rt1,rt1,rt526,rt911,rt912,rt13,rt0,rt0,rt2,rt0,rt1,rt2,rt5,rt3,rt1,rt0,(96730345,2812766),(78432359,3501075),(206762768,1239624),(127708066,2094830),rt778,rt779] [rt44,rt44,rt44,rt44,rt44,rt44,rt296,rt296,(230957307,1102910),rt1,rt773,rt172,rt172,rt172,rt773,rt172,rt172,rt172,rt773,rt172,rt172,(117070002,2299210),(118883367,2264371),rt778,rt779],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,(181083461,1442321),rt1,rt913,rt1,rt1,(225252402,1135146),rt0,rt0,rt0,rt0,rt0,rt3,rt2,rt0,(102821067,2636095),(82752735,3311639),(210912126,1216177),(130270937,2050305),rt780,rt781] [rt20,rt20,rt20,rt20,rt20,rt20,rt297,rt297,rt1,rt3,rt774,rt173,rt173,rt173,rt774,rt173,rt173,rt173,rt774,rt173,rt173,rt6,(121269143,2218535),rt780,rt781]]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905029246705308,37376024957642632,32732020917446148,44960691942582072,27564692959108544,41285379097682800,39492375627746992,46970737080519832⟩,⟨18905028936603088,33977844733426844,28307383272706860,39916346882472336,24703910886873112,37180938578544320,33241401302376688,42254576806989616⟩,⟨18278210764498648,25461044872545140,24988904779774436,32317516819051040,22643411280995832,30333745060138236,28411890671046140,34771894002548356⟩,⟨12218682975831284,24717551227635292,24988897472364136,31558933879505088,21156636545035364,29537720747518460,28411883363635840,34113570560824672⟩,⟨9813732714320240,23127667915558540,23827961179022768,30032703683230780,19412893773339992,27926324166451588,27318745720358720,32644530515912296⟩,⟨8949442642030984,23127664496999788,21025112067523512,28651693111137588,18322076598074456,27381018901200448,25202065111842512,31354386655151880⟩,⟨7512658212155312,20489108801148260,21025104385040580,27232388956412572,17287653215119486,25294689209033248,24880753349027352,29980436267531580⟩,⟨7512655439589728,20489106028582676,19336045840864340,26389476164438948,16473067525640220,24894221402477248,23548649124818368,29144278533635812⟩,⟨2534212065401012,19501359716957716,17646981416801636,25372462152065864,12901243554707834,23761847515580108,21531180907229064,27853550461105288⟩,⟨2534211494871024,17589567861745284,17646980846271648,24501984878970892,12901242984177846,22538116921289864,21531180336699076,27141170222532912⟩,⟨2534211097539716,17589567464413976,17646980448940340,24501984481639584,12901242586846538,22538116523958556,21531179939367768,27141169825201604⟩,⟨2199077906543557,15725563165522130,17646972652613880,23653261900312268,12827249534427718,21344971954465848,21531172143041308,26446591852533812⟩,⟨2199069228177073,15725554487155646,15072314849902344,22331970099480760,12039968883625368,20928710773214644,19709532300522912,25354509999180056⟩,⟨2199069030409127,10049200713748434,9923016403444290,15690846556684040,8103608823678104,14448702286313010,13954230602975284,18721416555857896⟩,⟨2972163488,4749439203619249,4781364532155091,9530800763610852,5582571746046292,10382491166088038,10363933306037894,15163852726079642⟩]
private theorem credit : claim92 p_31_19_16_0_0 mn introIndices startCap (flat92 48166783908420448) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg 48166783908420448 ≤ 89438899785353074 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 vx1 89438899785353074 := approve _ lg mn tickets _ success 48166783908420448 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_19_16_0_0 89438899785353074 ≤ 93217995830474143 := by decide +kernel
end p_31_19_16_0_0_v
namespace p_31_19_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![2367153954973,0,23365251603,0],
![0,20878247180,0,0],
vx0,
![0,133678840864,0,810200337],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![7178721024172,550058683358,142104232630,2005858822],
![0,24179995056,22368604378,0],
![32017891965978,656901679051,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543517183,104553529968,16762255267,557351817]
  | some i => match i.val with
    | 1 => ![339162344147,51041102788,8669967013,546762948]
    | 3 => ![738978235259,59395480719,13236652599,259662526]
    | 4 => ![598187407802,55423529064,11628541544,306567903]
    | 5 => ![1347123775874,103893639192,15386824367,562668122]
    | 7 => ![1347123775874,103893639192,15573434266,562668122]
    | 9 => ![1393080066943,112046140620,15911735692,544351597]
    | 10 => ![1347123775874,103893639192,15386824367,562668122]
    | 12 => ![1416999081685,112987614888,16184938005,534818605]
    | 13 => ![1347123775874,103893639192,16578821642,562668122]
    | 15 => ![1659456241727,119758946544,21734417817,452645020]
    | 16 => ![2319205642465,131912609976,26156270817,336873052]
    | 17 => ![1347123775874,103893639192,15954821628,562668122]
    | 18 => ![1487450608915,104602065528,16856269782,556960567]
    | 23 => ![1618021397995,118461589104,18481008741,464038266]
    | 24 => ![1385073656874,112118323848,15820286511,547542709]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt914,rt298,rt244,rt245,rt375,rt330,rt3,rt5,rt2,rt5,rt0,rt13,rt5,rt1,rt3,rt0,rt2,rt286,rt287,(196480095,1314721),(121356921,2216849),rt137,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt428,rt428,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt137,rt87],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt1,rt0,rt522,rt331,rt332,rt333,rt334,rt0,rt1,(202382980,1265800),rt0,rt2,rt1,rt3,rt0,rt2,rt2,rt1,rt1076,rt1077,(203800317,1256364),(125878293,2129984),rt775,rt776] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,rt1,rt0,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt1080,(117180033,2297096),rt775,rt776],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,rt2,rt0,rt3,rt915,rt246,rt0,rt336,rt3,rt1,rt1081,rt0,rt1,rt1,rt3,rt3,rt1,rt0,rt0,rt1082,rt1083,(201222576,1275417),(124286138,2160573),rt313,rt314] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,rt2,rt0,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt929,(115697897,2325571),rt313,rt314],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt3,rt6,rt14,rt2,rt6,rt290,rt3,rt158,rt8,rt0,rt0,rt0,rt3,rt2,rt3,rt0,rt6,rt6,rt6,rt429,rt138,rt1,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt0,rt1,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt6,rt316,rt35,rt36],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,rt64,rt2,rt338,rt0,rt3,rt3,rt5,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt1084,rt138,rt1,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt1,rt1,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt6,rt316,rt35,rt36],
quote90 11937 112045343659 5072443067 134845147 1981379 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt0,(160724541,1641598),rt1,(113075186,2385706),rt2,rt5,rt0,rt13,rt0,rt5,rt1,rt1,rt5,rt0,rt1,(98078636,2773657),(79388752,3455680),(207681303,1234434),(128275404,2083931),(129085258,2068372),(135433233,1972518)] [rt782,rt782,rt782,rt782,rt782,rt782,(76007040,3616193),(76007040,3616193),(234176541,1084719),(234176541,1084719),(176115048,1483497),rt433,rt433,rt433,(176115048,1483497),rt433,rt433,rt433,(176115048,1483497),rt433,rt433,(117358382,2293669),(119411502,2254225),(129085258,2068372),(135433233,1972518)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt3,rt0,rt0,rt3,rt2,rt6,rt0,rt158,rt0,rt7,rt0,rt6,rt2,rt1,rt0,rt0,rt1,rt0,rt1,rt429,rt138,rt0,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt0,rt0,rt0,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt107,rt10,rt10,rt6,rt316,rt35,rt36],
quote90 11937 112986823598 4857289136 137160420 1946492 0 0 0 0 0 0 [rt2,rt5,rt0,rt1,rt0,rt1085,rt2,rt1086,rt2,rt2,(216271316,1185895),rt0,rt5,rt3,rt1,rt2,rt0,rt1,rt2,rt1087,rt1088,(208119236,1231959),(128545895,2078734),rt1104,rt1105] [rt103,rt103,rt103,rt103,rt103,rt103,rt431,rt431,rt2,rt1,rt261,rt60,rt60,rt60,rt261,rt60,rt60,rt60,rt261,rt60,rt60,(117610721,2288821),(119663302,2249387),rt1104,rt1105],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt6,rt6,rt3,rt85,rt8,rt523,rt2,rt0,rt3,rt8,rt1,rt8,rt3,rt3,rt7,rt0,rt0,rt1091,rt138,rt3,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt6,rt7,rt3,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt2,rt10,rt10,rt6,rt316,rt35,rt36],
quote90 11937 119758114895 4533688080 184189910 1416576 0 0 0 0 0 0 [rt6,rt6,rt3,rt7,rt1,rt0,rt2,rt6,rt0,rt0,rt0,rt2,rt6,rt2,rt3,rt2,rt2,rt3,rt6,(111779065,2416630),(84466841,3241686),(212558380,1206875),(131287755,2034983),(129878257,2056222),(135975751,1964343)] [rt783,rt783,rt783,rt783,rt783,rt783,(87272210,3129074),(87272210,3129074),rt0,rt0,rt0,rt434,rt434,rt434,rt0,rt434,rt434,rt434,(187380218,1390136),rt434,rt434,(119425591,2253954),(122215698,2200350),(129878257,2056222),(135975751,1964343)],
quote90 11937 131911782101 1182356334 221663240 1155427 0 0 0 0 0 0 [rt1,rt0,rt5,rt0,rt0,rt2,rt0,(176313057,1481856),rt3,rt2,rt5,rt1,rt3,rt2,rt0,rt5,rt0,rt0,rt2,(122183425,2200970),(97044037,2803667),(224637720,1138619),(138748620,1922560),(131842323,2026627),(137319436,1944096)] [rt2,rt2,rt2,rt2,rt2,rt2,rt6,rt6,rt0,rt0,(215281317,1191489),rt435,rt435,rt435,(215281317,1191489),rt435,rt435,rt435,rt1,rt435,rt435,(122683069,2191371),(129161013,2067029),(131842323,2026627),(137319436,1944096)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt3,rt0,rt3,rt6,rt141,rt1,rt339,rt2,rt1,rt6,rt0,rt2,rt2,rt2,rt3,rt3,rt1,rt2,rt1097,rt138,rt0,rt315,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt7,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt107,rt10,rt10,rt6,rt316,rt35,rt36],
quote90 11937 104601193998 5700884854 142849673 1860764 0 0 0 0 0 0 [rt0,rt1,rt0,rt5,rt0,(170265289,1532578),rt1,(118905644,2263943),rt13,rt1,rt3,rt5,rt1,rt13,rt5,rt5,rt0,rt3,rt0,(100301069,2709192),(81187795,3375504),(209409132,1224670),(129342606,2064293),(129366198,2063938),(135625434,1969622)] [rt8,rt8,rt8,rt8,rt8,rt8,(79998014,3426761),(79998014,3426761),rt1,(239482913,1054735),(180106021,1450422),rt436,rt436,rt436,(180106021,1450422),rt436,rt436,rt436,(180106021,1450422),rt436,rt436,(115363169,2332002),(120404960,2235138),(129366198,2063938),(135625434,1969622)],
quote90 11937 118460721823 2542211543 156618642 1688515 0 0 0 0 0 0 [rt1,rt1,rt5,rt0,(253164451,982748),(186676788,1395966),rt2,(128934893,2071260),rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt5,rt0,rt2,rt0,(104123983,2599266),(83676942,3273922),(211799749,1211162),(130819182,2042044),(129754906,2058080),(135891362,1965614)] [rt784,rt784,rt784,rt784,rt784,rt784,(85519907,3198711),(85519907,3198711),rt1,rt0,(185627915,1404659),rt437,rt437,rt437,(185627915,1404659),rt437,rt437,rt437,(185627915,1404659),rt437,rt437,(119077859,2260635),(121779504,2208730),(129754906,2058080),(135891362,1965614)],
quote90 11937 112117483249 1720011462 134070151 1993057 0 0 0 0 0 0 [rt1,rt1,(310201630,782209),(239701253,1053501),rt1,(159800809,1652153),(227834193,1120557),(112510684,2399174),rt1,rt0,rt1,rt2,rt0,rt3,rt1,rt5,rt1,rt0,rt0,(97863461,2779898),(79236121,3462924),(207534713,1235262),(128184862,2085670),(129061423,2068830),(135416927,1972763)] [rt785,rt785,rt785,rt785,rt785,rt785,(75668444,3632265),(75668444,3632265),(233662781,1087622),(233662781,1087622),(175776452,1486303),rt438,rt438,rt438,(175776452,1486303),rt438,rt438,rt438,(175776452,1486303),rt438,rt438,(117377717,2293298),(119327216,2255844),(129061423,2068830),(135416927,1972763)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt2,rt1038,rt1,rt1018,rt0,rt0,(219247177,1169079),rt0,rt0,rt3,rt2,rt0,rt1,rt0,rt0,(100079859,2715608),(80808294,3390992),(209044653,1226730),(129117484,2067752),rt1108,rt1109] [rt30,rt30,rt30,rt30,rt30,rt30,rt382,rt382,rt1,rt0,rt786,rt174,rt174,rt174,rt786,rt174,rt174,rt174,rt786,rt174,rt174,(115350159,2332252),(120195394,2239164),rt1108,rt1109]]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966613648409778,35437609359347104,30793605319150620,43022276344286544,25626277360813016,39346963499387264,37553960029451456,45032321482224304⟩,⟨16966613338296134,32039429135119892,26368967674399904,37977931284165392,22765495288566160,35242522980237364,31302985704069732,40316161208682664⟩,⟨10280274684931214,24222260797511000,23050489181464052,30379101220740652,20704995682685448,28395329461827848,26473475072735756,32833478404238000⟩,⟨10280270937804122,22779139189608104,23050485434336960,29620521841477912,19218224507008188,27599308709491280,26473471325608664,32175158522797516⟩,⟨7875324474569633,21189259675807904,21889552939272140,28094295443480148,17474485533589364,25987915926700952,25380337480608092,30706122276161676⟩,⟨7011036958701422,21189258813670056,19086706384193792,26713287427807852,16383670914744728,25442613217870712,23263659428512780,29415980971822168⟩,⟨5574256225367058,18550706814359992,19086702398252328,25293986969624312,15349251228331218,23356287222244984,22942351362239088,28042034280743328⟩,⟨5574256006592690,18550706595585624,17397646407867302,24451076731441900,14534668092643170,22955821969480200,21610249691821324,27205879100638768⟩,⟨595816744336630,17028697165762486,15242934023334834,23028543266448020,10962848233643452,21823452194515724,19592785586164684,25915155140040904⟩,⟨595813019656614,15177101280921810,15242930298654818,22151287796065112,10962844508963436,20599718446075452,19592781861484668,25202771747318496⟩,⟨595812394214494,15177100655479690,15242929673212698,22151287170622992,10962843883521316,20599717820633332,19592781236042548,25202771121876376⟩,⟨260683083224965,13371794383003216,15242925756892866,21295962802242836,10888854711109118,19406577131147252,19592777319722716,24508197029215216⟩,⟨260672431606385,13371783731384636,12745874659662968,19975257414084320,10101572087054676,18959545535221704,17742391548865654,23385126840474124⟩,⟨260672007860843,8003828318961766,7751793344694793,13410771932114902,6165211801129816,12401277960464156,11912355342115348,16631162821300350⟩,⟨6405415688,4514205562295404,3919247148460126,8433446305339842,4590667714951924,9152069382232664,8509908457996362,13071310125277100⟩]
private theorem credit : claim92 p_31_19_17_0_0 mn introIndices startCap (flat92 46228368310161072) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg 46228368310161072 ≤ 87483580155147525 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 vx1 87483580155147525 := approve _ lg mn tickets _ success 46228368310161072 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_19_17_0_0 87483580155147525 ≤ 91080864940413226 := by decide +kernel
end p_31_19_17_0_0_v
namespace p_31_19_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![2367153954973,10080823016,23365251603,0],
![0,144476265027,0,0],
vx0,
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,142104262336,0],
![10534640253419,625909551325,0,1944321630],
![0,5063512041,30962751827,0],
![30506618134902,600167294098,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543510617,104553493556,16762255267,556390734]
  | some i => match i.val with
    | 1 => ![339162335895,51041102788,8669967013,546762948]
    | 3 => ![738978220801,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541544,306567903]
    | 5 => ![1347123775873,103893625805,15386824367,566253364]
    | 7 => ![1347123775873,103893636662,15573434366,562667949]
    | 9 => ![1387711799873,105834745466,16534671451,546491305]
    | 10 => ![1347123775873,103893625805,15386824367,566253364]
    | 12 => ![1416999092934,105128463548,16184938005,550919494]
    | 13 => ![1347123775873,103893636662,16578821642,562667949]
    | 15 => ![1686132884328,113397852476,21961298658,472246944]
    | 16 => ![2363756713944,125507715257,26276861168,357033209]
    | 17 => ![1347123775873,103893636662,15954821628,562667949]
    | 18 => ![1482371870424,104678245568,16931623563,555204464]
    | 23 => ![1611220400873,109608204026,18403328401,508299849]
    | 24 => ![1385510237151,104402266664,15825274166,557830534]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt294,rt3,rt298,rt244,rt245,rt375,rt330,rt0,rt5,rt327,rt5,rt2,rt5,rt5,rt1,rt0,rt0,rt0,rt286,rt287,rt5,rt291,rt70,rt86] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt428,rt428,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt70,rt86],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt1,rt1,rt1,rt331,rt332,rt333,rt334,rt2,rt0,rt0,rt1,rt0,rt1,rt3,rt5,rt2,rt0,rt0,rt1076,rt1077,rt5,(163829159,1606122),rt1078,rt1079] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,rt0,rt2,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt58,rt259,rt58,rt58,rt1080,(116177363,2316359),rt1078,rt1079],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,rt0,rt0,rt2,rt2,rt246,rt0,rt336,rt1,rt0,rt1081,rt1,rt3,rt3,rt2,rt2,rt1,rt1,rt2,rt1082,rt1083,rt5,(162237005,1624315),rt767,rt768] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,rt2,rt2,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt59,rt260,rt59,rt59,rt929,(115048307,2338631),rt767,rt768],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt7,rt7,rt6,rt3,rt2,rt290,rt0,rt158,rt7,rt0,rt0,rt1,rt6,rt1,rt6,rt8,rt7,rt3,rt3,rt429,rt138,rt5,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt1,rt1,rt0,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt2,rt10,rt10,rt769,rt152,rt82,rt72],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt2,rt3,rt2,rt338,rt0,rt1,rt0,rt13,rt2,rt1,rt0,rt2,rt0,rt1,rt0,rt1084,rt138,rt1,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,(232275972,1095459),(232275972,1095459),rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt930,rt152,rt82,rt72],
quote90 11937 105833904602 5298954954 140124261 1901832 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,(167016818,1569697),rt3,(116920467,2302083),rt2,rt1,rt0,rt1,rt1,rt1,rt1,rt2,rt5,rt0,rt5,(99544367,2731141),(79286411,3460537),rt5,(166165561,1579425),(134560764,1985664),(138607615,1924685)] [rt787,rt787,rt787,rt787,rt787,rt787,(75780008,3626969),(75780008,3626969),rt0,rt1,(175888016,1485379),rt439,rt439,rt439,(175888016,1485379),rt439,rt439,rt439,(175888016,1485379),rt439,rt439,(117834193,2284528),(117834193,2284528),(134560764,1985664),(138607615,1924685)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt1,rt1,rt2,rt1,rt2,rt2,rt158,rt0,rt2,rt1,rt3,rt2,rt0,rt0,rt3,rt0,rt0,rt2,rt429,rt138,rt0,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt0,rt0,rt107,rt10,rt10,rt10,rt107,rt10,rt10,rt10,rt2,rt10,rt10,rt769,rt152,rt82,rt72],
quote90 11937 105127669028 5155967035 137160420 1946492 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt1085,rt0,rt1086,rt0,rt0,(216271316,1185895),rt3,rt13,rt0,rt2,rt2,rt2,rt13,rt1,rt1087,rt1088,rt5,(166496762,1575640),rt1089,rt1090] [rt103,rt103,rt103,rt103,rt103,rt103,rt431,rt431,rt2,rt0,rt261,rt60,rt60,rt60,rt261,rt60,rt60,rt60,rt261,rt60,rt60,(117610721,2288821),(118069060,2280016),rt1089,rt1090],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt8,rt8,rt7,rt2,rt7,rt523,rt6,rt1,rt3,rt6,rt1,rt3,rt0,rt2,rt3,rt2,rt1,rt1091,rt138,rt2,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt7,rt3,rt6,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt3,rt10,rt10,rt930,rt152,rt82,rt72],
quote90 11937 113396961477 4778824100 186112630 1400642 0 0 0 0 0 0 [rt3,rt3,rt6,rt6,rt0,rt1,rt1,rt7,rt0,rt2,rt1,rt3,rt2,rt1,rt2,rt5,rt7,rt8,rt2,(112312902,2403893),(84975393,3220932),(274490268,907768),(169540298,1540862),(135449160,1972278),(139215397,1915527)] [rt788,rt788,rt788,rt788,rt788,rt788,(88400376,3089975),(88400376,3089975),rt0,rt1,rt3,rt440,rt440,rt440,rt0,rt440,rt440,rt440,rt3,rt440,rt440,(120227344,2238551),(120227344,2238551),(135449160,1972278),(139215397,1915527)],
quote90 11937 125506850544 1564380628 222685193 1149652 0 0 0 0 0 0 [rt13,rt3,rt1,rt0,rt5,rt0,rt2,(177057442,1475687),rt0,rt0,rt5,rt0,rt2,rt0,rt0,rt1,rt0,rt2,rt1,(122467167,2195519),(97893340,2779031),rt1,(177203298,1474478),(137466438,1941881),(140595486,1894731)] [rt789,rt789,rt789,rt789,rt789,rt789,(117057392,2299452),(117057392,2299452),rt0,rt0,rt1,rt441,rt441,rt441,rt1,rt441,rt441,rt441,rt1,rt441,rt441,(124059234,2164932),(125661464,2134150),(137466438,1941881),(140595486,1894731)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt3,rt6,rt2,rt6,rt3,rt141,rt2,rt339,rt3,rt0,rt6,rt2,rt1,rt2,rt0,rt7,rt0,rt0,rt2,rt1097,rt138,rt2,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt6,rt3,rt107,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt2,rt10,rt10,rt930,rt152,rt82,rt72],
quote90 11937 104677378786 5698355532 143488264 1851142 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,(241725909,1042061),(119370790,2255007),rt5,rt1,rt0,rt5,rt1,rt5,rt5,rt5,rt2,rt1,rt1,(100478372,2704049),(81090974,3379455),rt5,(167236038,1567192),(134842566,1981418),(138800405,1921780)] [rt790,rt790,rt790,rt790,rt790,rt790,(79783229,3436956),(79783229,3436956),(239906249,1052343),(239906249,1052343),(179891237,1452202),rt442,rt442,rt442,(179891237,1452202),rt442,rt442,rt442,rt0,rt442,rt442,(117468237,2291559),(118593308,2269944),(134842566,1981418),(138800405,1921780)],
quote90 11937 109607386927 3030180010 155960334 1696038 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt0,rt0,rt1,(128455385,2080473),rt2,rt0,(227706315,1121280),rt2,rt2,rt0,rt0,rt1,rt2,rt0,rt0,(103941206,2603626),(83547291,3279213),(273118696,912590),(168693139,1550542),(135226146,1975638),(139062826,1917826)] [rt791,rt791,rt791,rt791,rt791,rt791,(85232291,3210448),(85232291,3210448),rt2,rt3,(185340299,1407042),rt443,rt443,rt443,(185340299,1407042),rt443,rt443,rt443,(185340299,1407042),rt443,rt443,(119028223,2261588),(119626593,2250092),(135226146,1975638),(139062826,1917826)],
quote90 11937 104401378455 2222724828 134112416 1992420 0 0 0 0 0 0 [rt5,(255246293,975428),(310299419,781865),(239776817,1053074),(216784524,1182995),(159851185,1651578),rt1,(112541469,2398440),rt5,rt0,rt0,rt0,rt1,rt2,rt2,rt5,rt1,rt0,rt1,(97875196,2779558),(79244445,3462529),(268986174,927120),(166140666,1579709),(134554210,1985763),(138603131,1924753)] [rt792,rt792,rt792,rt792,rt792,rt792,(75686909,3631388),(75686909,3631388),rt1,rt0,(175794917,1486150),rt444,rt444,rt444,(175794917,1486150),rt444,rt444,rt444,(175794917,1486150),rt444,rt444,(117380904,2293237),(117816539,2284867),(134554210,1985763),(138603131,1924753)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt1,rt1038,rt2,rt1018,rt1,rt1,(219247177,1169079),rt2,rt0,rt2,rt0,rt0,rt1,rt1,rt1,(100079859,2715608),(80808294,3390992),rt5,(167068350,1569109),(134798422,1982083),(138770205,1922235)] [rt30,rt30,rt30,rt30,rt30,rt30,rt382,rt382,rt0,rt1,rt786,rt174,rt174,rt174,rt786,rt174,rt174,rt174,rt786,rt174,rt174,(117428771,2292317),(118474394,2272228),(134798422,1982083),(138770205,1922235)]]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966762672224898,35437758383162220,30793754342965732,43022425368101656,25626426384628128,39347112523202384,37554109053266576,45032470506039424⟩,⟨16966762444695346,32039578241519096,26369116780799112,37978080390564600,22765644394965368,35242672086636576,31303134810468944,40316310315081864⟩,⟨10274154192123752,24223133791100380,23050638287864976,30379250327141552,20705144789086372,28395478568228780,26473624179136680,32833627510638928⟩,⟨10274151325229032,22779289176241412,23050635420970256,29620671828111188,19218374493641488,27599458696124584,26473621312241960,32175308509430816⟩,⟨7875474943629744,21188612642033300,21889133444767852,28094373412282536,17474636002649476,25987985017920792,25380487949668204,30706265347236308⟩,⟨7013963668866091,21188611958145068,19086401060652000,26713220574344456,16383821562054456,25442601109499888,23263758260953016,29416087231219000⟩,⟨5567385428971776,18550725909945024,19086397990053192,25293876652542796,15349350976114116,23356306317830012,22942420021100288,28042123449515088⟩,⟨5567385176585392,18550725657558640,17396521167531630,24450982557331688,14534186928132536,22955841031453212,21610222390544044,27205944930806700⟩,⟨595883225881717,16930472568930592,15198884521046100,23284550999583004,10962914715188540,21823460883590768,19592559310981220,25915179791463328⟩,⟨595879443070153,15089951677043100,15198880738234536,22373486205105312,10962910932376976,20599733588846556,19592555528169652,25202768067188992⟩,⟨595878334650873,15089950568623820,15198879629815256,22373485096686032,10962909823957696,20599732480427276,19592554419750372,25202766958769712⟩,⟨260679427122091,13295442977958750,15198876220499216,21485197200995516,10888851055006248,19406598646976908,19592551010434332,24508165806527472⟩,⟨260669626977567,13295433177814226,12709166954791840,20120228363678196,10101569282425862,18953910649127336,17739498062439944,23395845446498864⟩,⟨260669289857692,7958736169518472,7729767686546257,13435087937646386,6165209083126669,12381243754061288,11902502802607166,16641942710155708⟩,⟨3696033282,4512870239886312,3919244439077720,8432110982930750,4590665005569518,9150734059823572,8509905748613956,13069974802868008⟩]
private theorem credit : claim92 p_31_19_1_0_0 mn introIndices startCap (flat92 46228517184821288) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg 46228517184821288 ≤ 88050327923106692 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 vx1 88050327923106692 := approve _ lg mn tickets _ success 46228517184821288 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_19_1_0_0 88050327923106692 ≤ 91647612708372393 := by decide +kernel
end p_31_19_1_0_0_v
namespace p_31_19_3_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![356018980813,100238645344,168079012,587947141],
vx0,
![1359625491238,0,25681312898,0],
![0,122205742746,0,512663874],
![1249854062849,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,623016304304,142104262336,0],
![10534640253419,0,0,1935301781],
![0,6944581503,30962751827,0],
![30506618134902,586553641184,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808796801,94560398452,17339097392,549686170]
  | some i => match i.val with
    | 1 => ![339162335893,51041126173,8669967011,546762936]
    | 3 => ![693581342799,59423138920,14009949175,259446018]
    | 4 => ![554279421710,53828834459,11911107565,328445965]
    | 5 => ![1021234710198,91976459540,15386820603,605478960]
    | 7 => ![1082221329198,91976459540,15573434278,577208640]
    | 9 => ![1073996110209,92932261430,16181770812,581021148]
    | 10 => ![1063100678979,91976459540,15386820603,586072020]
    | 12 => ![1077617222198,93000477330,16236326753,579342936]
    | 13 => ![1152087192198,92055160494,16578821642,558855505]
    | 15 => ![1325822632198,96986635770,17885420842,511936805]
    | 16 => ![1822338233289,103093347384,20909475500,453839310]
    | 17 => ![1111929284198,92725343848,16016275786,565181700]
    | 18 => ![1268212867032,92916557346,16169138928,550661165]
    | 23 => ![1235867995198,95284261014,17784446628,529176845]
    | 24 => ![1067776210269,92401275400,15757091436,583904760]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt694,rt302,rt695,rt3,rt303,rt304,(112678790,2395164),(55643818,4987424),rt1,rt1,rt327,rt3,rt1,rt1,rt0,rt5,rt1,rt1,rt0,rt286,rt287,rt5,rt291,rt70,rt86] [rt23,rt23,rt23,rt23,rt23,rt23,rt1110,rt1110,(194919145,1327657),(194919145,1327657),rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt80,rt80,rt70,rt86],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt698,rt0,rt387,rt406,rt407,(179428568,1456036),(88606671,3082825),rt2,rt1,rt1,rt2,rt0,rt1,rt0,rt5,rt0,rt0,rt2,(94201370,2888929),(74482378,3690560),rt1,(163315780,1611988),rt1111,rt1112] [rt31,rt31,rt31,rt31,rt31,rt31,rt1113,rt1113,(224919045,1137030),rt1,(165230806,1590106),rt445,rt445,rt445,(165230806,1590106),rt445,rt445,rt445,(165230806,1590106),rt445,rt445,rt1114,rt1114,rt1111,rt1112],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt723,rt2,rt561,rt0,rt388,rt305,(153193047,1727659),(75650858,3633099),rt3,rt1,(195550274,1322427),rt0,rt2,rt0,rt2,rt5,rt0,rt2,rt0,(89262919,3060081),(71826785,3835616),rt1,(161740468,1629989),rt1115,rt1116] [rt24,rt24,rt24,rt24,rt24,rt24,rt1117,rt1117,(213127800,1203658),(213127800,1203658),(159339672,1657423),rt446,rt446,rt446,(159339672,1657423),rt446,rt446,rt446,(159339672,1657423),rt446,rt446,rt1118,rt1118,rt1115,rt1116],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt6,rt6,rt7,rt3,rt555,rt2,rt1119,rt2,rt0,rt0,rt2,rt2,rt2,rt3,rt6,rt3,rt3,rt8,(97026336,2804180),(76001469,3616458),(265871568,938071),(164216914,1601691),rt1120,rt1121] [rt4,rt4,rt4,rt4,rt4,rt4,rt1122,rt1122,rt0,rt2,(168600740,1551598),rt447,rt447,rt447,(168600740,1551598),rt447,rt447,rt447,(168600740,1551598),rt447,rt447,rt1123,rt1123,rt1120,rt1121],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt5,rt0,rt1,rt0,rt3,rt0,(97169783,2800019),rt2,rt2,rt0,rt13,rt2,rt0,rt1,rt3,rt3,rt2,rt2,(97465427,2791444),(77164092,3561274),rt5,(164906589,1593811),rt1124,rt1125] [rt4,rt4,rt4,rt4,rt4,rt4,rt1126,rt1126,(232712439,1092992),(232712439,1092992),(171179889,1524398),rt448,rt448,rt448,(171179889,1524398),rt448,rt448,rt448,(171179889,1524398),rt448,rt448,rt1127,rt1127,rt1124,rt1125],
quote90 11937 92931478621 5769466349 130975129 2039694 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt2,(163452169,1610430),rt0,(100924947,2691095),rt1,rt5,rt1,rt5,rt1,rt1,rt1,rt2,rt5,rt1,rt1,(98896807,2749924),(77007293,3568716),rt1,(164813575,1594873),rt1128,rt1129] [rt265,rt265,rt265,rt265,rt265,rt265,rt1130,rt1130,rt0,rt0,(170832047,1527280),rt449,rt449,rt449,(170832047,1527280),rt449,rt449,rt449,(170832047,1527280),rt449,rt449,rt1131,rt1131,rt1128,rt1129],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt3,rt1,rt2,rt0,rt3,rt3,(194436197,1331660),rt1119,rt0,rt6,rt0,rt7,rt2,rt2,rt2,rt2,rt2,rt0,rt2,(97026336,2804180),(76799584,3578575),rt0,(164690361,1596281),rt1132,rt1133] [rt4,rt4,rt4,rt4,rt4,rt4,rt1134,rt1134,rt2,rt3,rt3,rt450,rt450,rt450,rt3,rt450,rt450,rt450,rt2,rt450,rt450,rt1135,rt1135,rt1132,rt1133],
quote90 11937 92999692178 5616876489 131416704 2033040 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt2,rt2,rt1,(101261712,2681327),rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt2,rt5,rt1,(99025174,2746201),(77076320,3565440),rt5,(164854522,1594405),rt1136,rt1137] [rt266,rt266,rt266,rt266,rt266,rt266,rt1138,rt1138,rt1,rt2,(170985177,1526011),rt451,rt451,rt451,(170985177,1526011),rt451,rt451,rt451,(170985177,1526011),rt451,rt451,rt1139,rt1139,rt1136,rt1137],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt3,rt7,rt2,rt3,rt6,rt85,rt7,(103375878,2620002),rt2,rt0,rt6,rt6,rt2,rt8,rt1,rt2,rt6,rt2,rt1,(99831044,2722825),(78495987,3498055),rt1,(165696677,1584782),rt70,rt1140] [rt14,rt14,rt14,rt14,rt14,rt14,rt1141,rt1141,rt6,rt3,rt6,rt452,rt452,rt452,rt7,rt452,rt452,rt452,rt6,rt452,rt452,(117186471,2296972),(117501690,2290916),rt70,rt1140],
quote90 11937 96985843605 5411249676 151571292 1746190 0 0 0 0 0 0 [rt2,rt2,rt2,rt7,rt2,rt0,rt0,rt8,rt0,rt0,rt3,rt2,rt6,rt2,rt3,rt1,rt3,rt3,rt3,(102905395,2633649),(81808011,3350193),rt5,(167661388,1562332),(134954539,1979731),(138877010,1920626)] [rt793,rt793,rt793,rt793,rt793,rt793,(71125836,3873903),(71125836,3873903),rt2,rt2,rt0,rt453,rt453,rt453,rt0,rt453,rt453,rt453,rt0,rt453,rt453,(118746932,2266992),(118894940,2264149),(134954539,1979731),(138877010,1920626)],
quote90 11937 103092485039 2901292987 177198873 1474515 0 0 0 0 0 0 [rt1,rt2,rt5,rt1,rt5,rt0,rt1,(130108308,2052755),rt5,rt0,(241025052,1046021),rt0,rt2,rt3,rt0,rt0,rt2,rt0,rt0,(110020818,2458578),(91273385,2990404),rt5,(173276303,1507024),(136432660,1957458),(139888243,1905388)] [rt794,rt794,rt794,rt794,rt794,rt794,(92123706,2960935),(92123706,2960935),rt0,rt1,(202479773,1264998),rt454,rt454,rt454,(202479773,1264998),rt454,rt454,rt454,(202479773,1264998),rt454,rt454,(120679235,2229869),(122876685,2187651),(136432660,1957458),(139888243,1905388)],
quote90 11937 92724552991 6118409135 135601106 1969988 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt6,(161780501,1629532),rt2,(99903373,2720727),rt2,rt3,rt6,rt3,rt2,rt0,rt1,rt7,rt3,rt0,rt0,(98507407,2761219),(77730432,3534392),rt0,(165242545,1589972),(134317781,1989326),(138441382,1927190)] [rt795,rt795,rt795,rt795,rt795,rt795,(62080184,4455989),(62080184,4455989),rt3,rt7,(172436251,1513986),rt455,rt455,rt455,rt0,rt455,rt455,rt455,(172436251,1513986),rt455,rt455,(117179648,2297103),(117179648,2297103),(134317781,1989326),(138441382,1927190)],
quote90 11937 92915684219 6088841829 137026529 1948509 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt2,(163324572,1611888),(204215176,1254019),(100846971,2693357),rt1,rt5,rt2,rt5,rt0,rt1,rt13,rt5,rt5,rt0,rt2,(98867085,2750786),(80709763,3395013),(270393489,922172),(167009901,1569776),(134783035,1982315),(138759678,1922394)] [rt796,rt796,rt796,rt796,rt796,rt796,(68689495,4015942),(68689495,4015942),(236059093,1074082),(236059093,1074082),(179045562,1459210),rt456,rt456,rt456,(179045562,1459210),rt456,rt456,rt456,(179045562,1459210),rt456,rt456,(117459026,2291736),(118432946,2273025),(134783035,1982315),(138759678,1922394)],
quote90 11937 95283474431 3819669813 150715578 1755968 0 0 0 0 0 0 [rt1,rt0,rt1,rt5,(243622513,1031344),rt0,(224406524,1139926),(110818007,2439559),rt5,rt2,rt1,rt0,rt1,rt1,rt0,rt1,rt1,rt1,rt0,(102667809,2640541),(80093149,3422245),rt5,(166644122,1573956),(134686744,1983766),(138693803,1923386)] [rt797,rt797,rt797,rt797,rt797,rt797,(67321607,4101138),(67321607,4101138),(245133857,1022804),(245133857,1022804),(177677673,1470547),rt457,rt457,rt457,(177677673,1470547),rt457,rt457,rt457,(177677673,1470547),rt457,rt457,(118173559,2278008),(118173559,2278008),(134686744,1983766),(138693803,1923386)],
quote90 11937 92400483578 3004597343 130216590 2051124 0 0 0 0 0 0 [rt1,rt5,rt5,(238743756,1058912),(215850524,1188272),(159162478,1659447),(199064585,1293301),(98303469,2767135),rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt5,rt1,rt2,rt0,(97897561,2778909),(76888717,3574344),rt1,(164743235,1595677),(134186338,1991306),(138351457,1928545)] [rt267,rt267,rt267,rt267,rt267,rt267,(60212932,4600927),(60212932,4600927),(233744221,1087162),(233744221,1087162),(170568999,1529461),rt458,rt458,rt458,(170568999,1529461),rt458,rt458,rt458,(170568999,1529461),rt458,rt458,(116825568,2303906),(116825568,2303906),(134186338,1991306),(138351457,1928545)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt5,rt2,rt5,rt0,rt1,(175142336,1491559),rt0,(108068938,2505146),rt0,rt0,rt1,rt1,rt0,rt2,rt2,rt13,rt1,rt0,rt0,(101619928,2670936),(78471619,3499212),rt5,(165682221,1584948),rt1142,rt1143] [rt32,rt32,rt32,rt32,rt32,rt32,rt1144,rt1144,(242631895,1036941),(242631895,1036941),(174080490,1500359),rt459,rt459,rt459,(174080490,1500359),rt459,rt459,rt459,(174080490,1500359),rt459,rt459,rt1145,rt1145,rt1142,rt1143]]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831908796215778,32302904507153104,27658900466956620,39887571492092544,22491572508619016,36212258647193280,34419255177257460,41897616630030304⟩,⟨13831907541596730,28904723338420488,23234261877700504,34843225487465988,19630789491866752,32107817183537960,28168279907370328,37181455411983264⟩,⟨10041411927834486,22059297736537476,19915783680482140,27244395719758740,17620510219532592,25260623960845948,23338769571753844,29698772903256088⟩,⟨10041410102952230,20815339310403504,19915781855599884,26485818262740836,17392650605459460,24469803345196168,23338767746871588,29040454944060440⟩,⟨7514585038330130,19327268904977072,19018109007162868,25085985684332760,15720626982361878,23136687294545068,22361533550897628,27598281226517752⟩,⟨7473348303212485,19327268676017688,16717403984436938,23934242099502240,14788121987035252,22703798612225684,20542903369163572,26390994016656832⟩,⟨5319662711278002,17121267640694016,16717401583514178,22591195834116656,13905990966695986,20914589301820128,20248631784800304,25094094892121684⟩,⟨5319661896867542,17121266826283556,15292683410074166,21907453995528368,13190462797667362,20598478348982492,19108874413289088,24349639055307252⟩,⟨121644963609460,15980983233369270,13867959143628962,21061595938969428,9872555510413758,19625350089489144,17323038746286046,23213278189666388⟩,⟨121644628535190,14194015205927698,13867958808554692,20251044979068064,9872555175339488,18526443322969760,17323038411211776,22549588903225320⟩,⟨121644489844396,14194015067236904,13867958669863898,20251044840377268,9872555036648694,18526443184278964,17323038272520982,22549588764534524⟩,⟨121642187094668,12451719264429056,13867956367114170,19460755678421124,9872552733898966,17455007110870252,17323035969771254,21902489734202168⟩,⟨121632109860328,12451709187194716,11576893926543248,18292572865521440,9150252986530974,17084383119084712,15747620556186720,20948739242889712⟩,⟨121631524451129,7403524870847885,6994788614460879,12287232185744462,5538804050453515,11263003153373650,10663119211533484,15010476405703564⟩,⟨1373282956,4350469502963507,3342766716109349,7693234845789900,4094224539332192,8493519567201031,7436989882158584,11836284910027422⟩]
private theorem credit : claim92 p_31_19_3_0_0 mn introIndices startCap (flat92 43093668454638584) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg 43093668454638584 ≤ 83328954756176586 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 vx1 83328954756176586 := approve _ lg mn tickets _ success 43093668454638584 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_19_3_0_0 83328954756176586 ≤ 86926239541442287 := by decide +kernel
end p_31_19_3_0_0_v
namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![2245164210167,166593466400,20674318576,0],
![0,0,1524998732,0],
vx0,
vx9,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,146158622767,0],
![13686868686680,692353448157,0,1938584332],
![0,548891400693,38949546781,0],
![29938890983030,0,0,0],
vx10] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209673,114029976536,17927272171,480101101]
  | some i => match i.val with
    | 1 => ![339162335895,51041107850,8669967010,546763034]
    | 3 => ![767009209253,58285707578,12759172952,270022592]
    | 4 => ![603370988663,54961492473,11187855210,351848656]
    | 5 => ![1614577591110,113686544529,15386828016,568760112]
    | 7 => ![1614577596639,113673906740,15573434386,562667710]
    | 9 => ![1696356030673,113546477848,16851865206,535083050]
    | 10 => ![1614577591110,113686544529,15386828016,568760112]
    | 12 => ![1730319041934,113518621684,16666463411,523865846]
    | 13 => ![1614577596639,113673906740,16578821642,562667710]
    | 15 => ![1832263010844,114632147296,20280977911,493614924]
    | 16 => ![2507213160154,124284930168,23893580336,365475806]
    | 17 => ![1614577596639,113673906740,15954821736,562667710]
    | 18 => ![1755286832673,113498128876,16910302306,515619462]
    | 23 => ![1840992849514,113835921608,17568336291,491201778]
    | 24 => ![1683267567182,113557225340,16041437834,542045496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt518,rt686,rt925,rt283,rt284,rt285,rt519,rt367,rt2,rt1,rt327,rt3,rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt286,rt287,rt1,(194955189,1327358),rt237,rt130] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt0,rt2,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt629,rt629,rt237,rt130],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1073,rt0,rt1,rt630,rt631,rt901,rt520,rt3,rt3,rt2,rt3,rt1,rt0,rt1,rt5,rt0,rt0,rt3,rt902,rt903,rt1,(199793552,1287260),rt632,rt633] [rt42,rt42,rt42,rt42,rt42,rt42,rt196,rt196,rt2,rt0,rt187,rt50,rt50,rt50,rt187,rt50,rt50,rt50,rt187,rt50,rt904,(118174631,2277988),(118429710,2273087),rt632,rt633],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt0,rt2,rt2,rt293,rt186,(187677337,1387674),rt368,rt0,rt3,rt634,rt0,rt1,rt2,rt2,rt0,rt0,rt1,rt0,rt635,rt636,rt5,(197943027,1302596),rt637,rt638] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,rt2,rt3,rt142,rt43,rt43,rt43,rt142,rt43,rt43,rt43,rt142,rt43,rt639,(117170594,2297277),(117332792,2294161),rt637,rt638],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt6,rt2,rt7,rt2,rt2,rt1,rt8,rt7,rt1,rt2,rt1,rt7,rt0,rt7,rt7,rt7,rt2,rt6,rt238,rt65,rt5,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt1,rt51,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt11,rt640,rt151,rt66,rt67],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt3,rt1,rt1,rt2,rt64,(233814105,1086767),rt369,rt0,rt2,rt2,rt5,rt0,rt5,rt0,rt0,rt0,rt5,rt0,rt641,rt65,rt1,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt0,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt905,rt151,rt66,rt67],
quote90 11937 113545695051 5017729913 142812342 1861327 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt0,(170220794,1533086),rt3,(123355272,2178457),rt1,rt1,rt1,rt5,rt2,rt5,rt5,rt0,rt1,rt2,rt5,(99253788,2739570),(81331678,3369632),rt5,rt1,rt973,rt974] [rt240,rt240,rt240,rt240,rt240,rt240,rt975,rt975,(228414956,1117276),(228414956,1117276),rt642,rt156,rt156,rt156,rt642,rt156,rt156,rt156,rt642,rt156,rt156,rt976,rt976,rt973,rt974],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt0,rt6,rt1,rt197,rt1,rt0,rt0,rt3,rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt238,rt65,rt2,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt2,rt3,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt2,rt18,rt11,rt640,rt151,rt66,rt67],
quote90 11937 113517828624 4837108916 141241144 1885002 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,(168348053,1554486),rt0,rt643,rt2,rt2,rt1,rt0,rt5,rt0,rt1,rt0,rt0,rt13,rt1,rt644,rt645,(297244938,827764),(203410302,1258567),rt646,rt647] [rt48,rt48,rt48,rt48,rt48,rt48,rt241,rt241,(227373375,1123161),rt648,rt157,rt39,rt39,rt39,rt0,rt39,rt39,rt39,rt157,rt39,rt39,(120227444,2238549),(120573577,2231899),rt646,rt647],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt3,rt3,rt7,rt3,rt3,rt3,rt7,rt3,rt0,rt6,rt3,rt0,rt6,rt2,rt8,rt8,rt1,rt2,rt649,rt65,rt2,rt0,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt6,rt6,rt8,rt11,rt11,rt11,rt7,rt11,rt11,rt11,rt3,rt11,rt11,rt151,rt151,rt66,rt67],
quote90 11937 114631286492 4731257644 171872622 1518657 0 0 0 0 0 0 [rt3,rt3,rt7,rt3,rt2,rt1,rt1,rt6,rt2,rt0,rt0,rt3,rt3,rt1,rt7,rt1,rt6,rt2,rt3,rt977,rt978,rt0,(204563149,1252053),rt979,rt980] [rt92,rt92,rt92,rt92,rt92,rt92,rt370,rt370,rt0,rt1,rt3,rt55,rt55,rt55,rt2,rt55,rt55,rt55,rt2,rt55,rt55,rt981,rt981,rt979,rt980],
quote90 11937 124284065660 1637314043 202487897 1264931 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt0,rt2,rt1,rt982,rt2,rt0,rt5,rt1,rt0,rt2,rt0,rt5,rt2,rt2,rt2,rt983,rt984,rt1,(212195915,1208923),rt985,rt986] [rt93,rt93,rt93,rt93,rt93,rt93,rt371,rt371,rt2,rt0,rt1,rt76,rt76,rt76,rt521,rt76,rt76,rt76,rt521,rt76,rt987,(124845410,2149828),(125781340,2131847),rt985,rt986],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt7,rt0,rt3,rt6,rt2,rt3,rt372,rt6,rt1,rt3,rt1,rt3,rt0,rt0,rt6,rt2,rt0,rt0,rt650,rt65,rt1,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt0,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt0,rt11,rt11,(119772721,2247285),rt151,rt66,rt67],
quote90 11937 113497342835 5405534197 143307573 1853865 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt1,rt3,(250524950,992341),rt988,rt1,rt1,rt0,rt1,rt1,rt13,rt5,rt5,rt0,rt0,rt1,rt989,rt990,rt5,(203692653,1256972),rt991,rt992] [rt94,rt94,rt94,rt94,rt94,rt94,rt373,rt373,rt1,rt651,rt242,rt56,rt56,rt56,rt242,rt56,rt56,rt56,rt242,rt56,rt56,(120383252,2235555),(120740943,2228683),rt991,rt992],
quote90 11937 113835122808 2797160270 148884129 1776896 0 0 0 0 0 0 [rt13,rt0,rt5,rt0,rt0,rt2,rt2,rt993,rt2,rt0,(221130636,1158437),rt0,rt0,rt0,rt0,rt1,rt0,rt3,rt2,rt994,rt995,rt5,(204661872,1251495),rt996,rt997] [rt95,rt95,rt95,rt95,rt95,rt95,rt374,rt374,rt0,rt0,rt288,rt77,rt77,rt77,rt288,rt77,rt77,rt77,rt288,rt77,rt998,(120803721,2227477),(121315458,2217646),rt996,rt997],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt5,rt1,rt1,rt421,rt282,rt0,rt652,rt1,rt0,rt0,rt1,rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt999,rt1000,rt5,(202878215,1261696),rt1001,rt1002] [rt21,rt21,rt21,rt21,rt21,rt21,rt243,rt243,rt1,rt0,rt289,rt78,rt78,rt78,rt289,rt78,rt78,rt78,rt289,rt78,rt1003,(119828067,2246222),(120258176,2237958),rt1001,rt1002],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt0,(181083492,1442321),rt1,(129993587,2054484),rt0,rt2,(222980823,1147982),rt2,rt1,rt2,rt0,rt0,rt1,rt0,rt0,(101784158,2666172),(84854575,3225863),rt1,(205116029,1248929),(143124322,1856626),(143662270,1848520)] [rt20,rt20,rt20,rt20,rt20,rt20,rt760,rt760,rt0,rt2,rt926,rt211,rt211,rt211,rt926,rt211,rt211,rt211,rt926,rt211,(88354670,3091559),(121033073,2223071),(121584664,2212474),(143124322,1856626),(143662270,1848520)]]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087880239078468,40558875950015792,35914871909819308,48143542934955232,30747543951481704,44468230090055968,42675226620120144,50153588072893008⟩,⟨22087879300580312,37160695097404072,31490233636684084,43099197246449568,27886761250850336,40363788942521544,36424251666353912,45437427170966840⟩,⟨20091697080669604,27682021987198812,28171755256491912,35500367295768508,25856552449031428,33516595536855720,31594741147763620,37954744479265864⟩,⟨12951902332494326,26896354626848852,28171753105765152,34741789512906100,23264676741007768,32723711733178724,31594738997036860,37296426194225712⟩,⟨10349568806949024,25095176878303044,26788128859118844,33107571680526204,21279011288238048,30867658345928168,30392626827744404,35805435338657684⟩,⟨8890552913187925,25095176446042884,23500416416424692,31505092287821388,20037028755831380,30211694110528764,27993825234042232,34441426414666380⟩,⟨8049164548787157,22079515526897664,23500414136801732,30015430597153752,18926340843545640,27838301467872648,27648176122294844,32993372411380016⟩,⟨8049164270640473,22079515248750980,21569007660153228,29023440935225056,18019909207502416,27358402361311388,26142201536458568,32071859321122408⟩,⟨2787404505230975,20694437335861520,19637599853602508,27846461511663204,13999322716259568,26018066070420712,23883981649447180,30636978422410608⟩,⟨2787403947340911,18676742937900408,19637599295712444,26921518795118416,13999322158369504,24663840909244880,23883981091557116,29876076819679592⟩,⟨2787403822153987,18676742812713484,19637599170525520,26921518669931492,13999322033182580,24663840784057956,23883980966370192,29876076694492668⟩,⟨2203830825187275,16709489856512550,19637597708393856,26019698603111468,13929633065906562,23343470333722672,23883979504238528,29134196713641080⟩,⟨2203830140398567,16709489171723842,16731969209737386,24467996460556276,13061054437360870,22852063687659140,21818035756024828,27894921002201056⟩,⟨2203829813410763,10041643760156614,10920713255014054,17088656856363674,8718164391588145,15614286397101112,15357431042948486,20504376266521992⟩,⟨7172782644,4922487631628140,5373618452976911,10296098911822406,6137868861866474,11110832518010658,11511480142060742,16484443798204924⟩]
private theorem credit : claim92 p_31_1_0_0_0 mn introIndices startCap (flat92 51349636352311744) qs92 = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg 51349636352311744 ≤ 95839495200775857 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 vx1 95839495200775857 := approve _ lg mn tickets _ success 51349636352311744 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_1_0_0_0 95839495200775857 ≤ 99618591245896926 := by decide +kernel
end p_31_1_0_0_0_v
namespace p_31_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![2245164210167,17614657700,21360014296,0],
![0,148897702871,0,0],
vx22,
vx9,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,688744738370,146158622767,0],
![13686868686680,0,0,1901239007],
![0,552581216310,38949546781,0],
![29938890983030,0,0,0],
vx10] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905132526,113495169780,16762258410,564665606]
  | some i => match i.val with
    | 1 => vx23
    | 3 => ![767009209253,58285707578,12759172952,270022592]
    | 4 => ![603370988663,54961492473,11187855209,351848656]
    | 5 => ![1614577591110,113767646812,15386828015,568760112]
    | 7 => ![1614577596639,113673995632,15573434385,562668666]
    | 9 => ![1691838339673,116364124937,17339548235,539016821]
    | 10 => ![1614577591110,113767646812,15386828015,568760112]
    | 12 => ![1730319041934,115552725468,16666463410,541669496]
    | 13 => ![1614577596639,113673995632,16578821642,562668666]
    | 15 => ![1992024158214,114826518804,20202778335,549787151]
    | 16 => ![2832757951810,128446832440,27433067222,397545516]
    | 17 => ![1614577596639,113673995632,15954821735,562668666]
    | 18 => ![1793519823264,113606618692,17339548235,563419866]
    | 23 => ![2091675373322,121618552548,20195530138,473869001]
    | 24 => ![1728392584734,115253104496,16492142130,545018596]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt518,rt686,rt0,rt283,rt284,rt285,rt519,rt367,rt3,rt0,rt327,rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt2,rt286,rt287,rt5,rt0,rt237,rt130] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt562,rt562,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt17,rt52,rt17,rt17,rt629,rt629,rt237,rt130],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt3,rt1,rt0,rt972,rt0,rt3,rt1,rt520,rt3,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt2,rt902,rt903,rt5,rt0,rt632,rt633] [rt42,rt42,rt42,rt42,rt42,rt42,rt196,rt196,rt1,rt1,rt187,rt50,rt50,rt50,rt187,rt50,rt50,rt50,rt187,rt50,rt904,(118174631,2277988),(118429710,2273087),rt632,rt633],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt0,rt0,rt1074,rt293,rt186,rt3,rt368,rt0,rt1,rt634,rt2,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt635,rt636,rt5,(197943027,1302596),rt637,rt638] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,rt0,rt0,rt142,rt43,rt43,rt43,rt142,rt43,rt43,rt43,rt142,rt43,rt639,(117170594,2297277),(117332792,2294161),rt637,rt638],
quote90 11937 113766848589 5122905645 130396771 2048409 0 0 0 0 0 0 [rt7,rt2,rt7,rt3,rt8,rt2,rt1,rt197,rt2,rt2,rt0,rt2,rt7,rt2,rt2,rt6,rt3,rt8,rt3,rt238,rt65,rt1,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt1,rt0,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt51,rt18,rt11,rt640,rt151,rt66,rt67],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt2,rt0,(235961072,1074636),rt0,rt64,rt2,rt369,rt0,rt0,rt0,rt5,rt0,rt5,rt5,rt0,rt2,rt0,rt2,rt641,rt65,rt5,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt0,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt11,rt51,rt11,rt11,rt905,rt151,rt66,rt67],
quote90 11937 116363342547 4914979061 146945252 1799051 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt3,(175146889,1491521),rt2,(126365663,2120621),rt0,rt1,rt0,rt5,rt0,rt1,rt1,rt0,rt5,rt2,rt5,(100401279,2706285),(81245553,3373147),rt5,rt1,(142560734,1865118),(143276700,1854330)] [rt798,rt798,rt798,rt798,rt798,rt798,(85285146,3208291),(85285146,3208291),(228173080,1118642),rt1,(180234153,1449360),rt460,rt460,rt460,(180234153,1449360),rt460,rt460,rt460,(180234153,1449360),rt460,rt460,(120315628,2236854),(120315628,2236854),(142560734,1865118),(143276700,1854330)],
quote90 11937 113766848589 5475164054 130396771 2048409 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt0,rt2,(231481517,1099948),rt197,rt0,rt6,rt2,rt3,rt0,rt0,rt0,rt1,rt1,rt1,rt2,rt238,rt65,rt3,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt1,rt2,rt2,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt11,rt640,rt151,rt66,rt67],
quote90 11937 115551824095 4759809317 141241144 1885002 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt0,rt2,rt2,rt643,rt0,rt0,rt906,rt1,rt5,rt0,rt1,rt1,rt1,rt5,rt1,rt644,rt645,rt5,(203410302,1258567),rt646,rt647] [rt48,rt48,rt48,rt48,rt48,rt48,rt241,rt241,rt1,rt1,rt157,rt39,rt39,rt39,rt157,rt39,rt39,rt39,rt157,rt39,rt39,(120227444,2238549),(120573577,2231899),rt646,rt647],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt3,rt8,rt3,rt7,rt85,rt6,rt6,rt3,rt0,rt6,rt7,rt2,rt8,rt1,rt7,rt6,rt0,rt2,rt649,rt65,rt0,rt0,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt2,rt6,rt6,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt3,rt11,rt11,rt905,rt151,rt66,rt67],
quote90 11937 114825595227 4723769683 171209915 1524149 0 0 0 0 0 0 [rt3,rt7,rt3,rt2,rt0,rt2,rt0,rt6,rt3,rt0,rt1,rt2,rt3,rt0,rt2,rt0,rt3,rt2,rt14,(107138291,2527350),(86968176,3139610),rt5,(206369830,1241844),(143454384,1851653),rt130] [rt799,rt799,rt799,rt799,rt799,rt799,(97980143,2776514),(97980143,2776514),rt0,rt0,rt0,rt461,rt461,rt461,(192929149,1344149),rt461,rt461,rt461,(192929149,1344149),rt461,rt461,(119957465,2243736),(122327867,2198195),(143454384,1851653),rt130],
quote90 11937 128445913723 1389079218 232483550 1094286 0 0 0 0 0 0 [rt1,rt0,rt2,rt1,rt0,rt2,rt0,(188671337,1379436),rt1,rt0,rt1,rt0,rt0,rt2,rt2,rt1,rt5,rt0,rt2,(124150735,2163174),(102995587,2631033),(314253791,767962),rt1,(145957238,1813939),(145600365,1819316)] [rt800,rt800,rt800,rt800,rt800,rt800,(133535158,2001118),(133535158,2001118),rt0,rt0,rt1,rt462,rt462,rt462,(228484165,1116885),rt462,rt462,rt462,(228484165,1116885),rt462,rt462,(125020891,2146457),(127963568,2089922),(145957238,1813939),(145600365,1819316)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt14,rt8,rt141,rt1,rt372,rt2,rt3,rt3,rt0,rt0,rt2,rt0,rt6,rt1,rt3,rt1,rt650,rt65,rt2,rt239,rt66,rt67] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt0,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt905,rt151,rt66,rt67],
quote90 11937 113605821972 5401932708 146945252 1799051 0 0 0 0 0 0 [rt2,rt1,rt3,rt5,rt1,rt2,rt1,(126365663,2120621),rt1,rt5,rt1,rt5,rt1,rt5,rt5,rt5,rt0,rt2,rt0,(100401279,2706285),(83183968,3294040),rt1,rt1,(142863439,1860557),(143483790,1851209)] [rt801,rt801,rt801,rt801,rt801,rt801,(89585303,3048908),(89585303,3048908),rt1,rt1,(184534309,1413722),rt463,rt463,rt463,(184534309,1413722),rt463,rt463,rt463,(184534309,1413722),rt463,rt463,(119504008,2252447),(120997230,2223759),(142863439,1860557),(143483790,1851209)],
quote90 11937 121617627414 2368212661 171148490 1524658 0 0 0 0 0 0 [rt5,rt0,rt1,rt2,rt2,rt2,rt0,(143995182,1843504),rt0,rt0,(234672876,1081915),rt0,rt3,rt0,rt3,rt1,rt0,rt1,rt0,(107121236,2527757),(88867888,3073772),rt5,(207496750,1235476),(143751044,1847182),(144091032,1842059)] [rt802,rt802,rt802,rt802,rt802,rt802,(102194440,2654272),(102194440,2654272),rt2,rt0,(197143447,1309223),rt464,rt464,rt464,(197143447,1309223),rt464,rt464,rt464,(197143447,1309223),rt464,rt464,(122482439,2195226),(122995861,2185362),(143751044,1847182),(144091032,1842059)],
quote90 11937 115252198127 1515781075 139763843 1907263 0 0 0 0 0 0 [rt1,rt5,rt5,(249880884,995980),(225919708,1131375),rt2,rt0,(121134761,2221117),rt13,rt0,rt1,rt2,rt2,rt1,rt0,rt5,rt2,rt0,rt0,(98407382,2764121),(81942409,3344708),(296969549,828732),(203388516,1258690),(142669556,1863479),(143351148,1853208)] [rt803,rt803,rt803,rt803,rt803,rt803,(86831043,3145203),(86831043,3145203),rt0,rt0,(181780050,1436548),rt566,rt566,rt566,(181780050,1436548),rt566,rt566,rt566,(181780050,1436548),rt566,(85322383,3206772),(120116057,2240689),(120560662,2232147),(142669556,1863479),(143351148,1853208)],
quote90 11937 113494373924 2752726924 142052965 1872770 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt2,rt1043,rt2,(122802146,2189083),rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt2,(99042950,2745685),(82524091,3320970),rt5,rt1,(142760391,1862110),(143413292,1852272)] [rt30,rt30,rt30,rt30,rt30,rt30,rt1075,rt1075,rt0,rt0,rt766,rt212,rt212,rt212,rt766,rt212,rt212,rt212,rt766,rt212,(85928058,3182054),(119462576,2253243),(120765198,2228217),(142760391,1862110),(143413292,1852272)]]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20217008153411384,38688003864348704,34043999824152220,46272670849288144,28876671865814616,42597358004388872,40804354534453064,48282715987225912⟩,⟨20217007214913224,35289823011736976,29619361551016996,41228325160782480,26015889165183244,38492916856854456,34553379580686824,43566555085299744⟩,⟨18217448397187532,25811148117292384,26300883170913752,33629495210190368,23985680363453256,31645723451277548,29723869062185456,36083872393687696⟩,⟨11074918541409998,25025131701745488,26300881287798760,32870917694939724,21391067763499136,30852839915212324,29723867179070464,35425554376259312⟩,⟨8478688123576619,23224296194930644,24916692541826636,31236592460943932,19408130604865644,28996354417359484,28521746144372004,33934516178449260⟩,⟨7018030862363127,23224295107770788,21629090571016764,29634132120581404,18166147417559280,28340437623105432,26122893383595628,32570433805152112⟩,⟨6171759506532092,20208329135020512,21629088572187624,28144402658492476,17052577707164796,25967115075995496,25777214245337348,31122387780830964⟩,⟨6171759228420724,20208328856909144,19696922160869344,27152393189947112,16145842579000702,25487215969469548,24270825046697308,30200846312559488⟩,⟨916381172934295,18234964070832312,17169239736551988,23389948141475616,12128299383962888,24146805878555080,22012465925129860,28765904746431392⟩,⟨916376882349399,16283570157949050,17169235445967092,22689018960195100,12128295093377992,22705916200325512,22012461634544964,28004949602742096⟩,⟨916375408058999,16283568683658650,17169233971676692,22689017485904700,12128293619087592,22705914726035112,22012460160254564,28004948128451696⟩,⟨332693381942796,14380953462582568,17169223632341520,22005605378141300,12058495622662084,21396294154411196,22012449820919392,27263010707339736⟩,⟨332690786424831,14380950867064604,14363132661757102,20734827463363548,11189915083387136,20876636692831852,19909727288857204,25874081682163052⟩,⟨332690607372907,8626454851611698,8750955732572266,14327398880596980,6847025185550288,13598140876352484,13353463629599256,18225101994463720⟩,⟨1039761102,4709767842086552,4444162677879522,9153929480204970,5109869128244195,9866838449683372,9554030766362614,14311000087801792⟩]
private theorem credit : claim92 p_31_1_1_0_0 mn introIndices startCap (flat92 49478764265637632) qs92 = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg 49478764265637632 ≤ 93954538652201613 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 vx1 93954538652201613 := approve _ lg mn tickets _ success 49478764265637632 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_1_1_0_0 93954538652201613 ≤ 97551823437467314 := by decide +kernel
end p_31_1_1_0_0_v
namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,18499329543,1885615040,323532803],
vx0,
![2296100504412,33201508796,20770660216,0],
![0,148626771526,0,0],
vx0,
![0,0,0,862230824],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,144779002132,0],
![10808518386433,627948060460,0,1896454014],
![0,9294070487,30962751827,0],
![30506618134902,463759810347,0,0],
![22856032845581,137629363924,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076815510,114304923665,18469751757,464365875]
  | some i => match i.val with
    | 1 => ![339162342397,51041091099,8669967106,546762994]
    | 3 => ![763680096960,58411093628,12815878874,268669756]
    | 4 => ![603370988662,54961492473,11187855178,351690387]
    | 5 => vx15
    | 7 => ![1614577631855,113673907443,15573434328,562667710]
    | 9 => ![1689598674743,113552035698,17590418440,537314992]
    | 10 => vx15
    | 12 => ![1716740538653,113529764430,17815305810,528350556]
    | 13 => ![1614577631855,113673906740,16578821782,562667710]
    | 15 => ![1832263078745,117450524837,20270213496,493614924]
    | 16 => ![2506456214993,125242979531,23886366490,360301200]
    | 17 => ![1614577631855,113673906740,15954821648,562667710]
    | 18 => ![1737445508159,113512793889,18006131157,521512152]
    | 23 => ![1834014754672,113802216734,17679172010,493130764]
    | 24 => ![1683267549150,113557225340,16041437834,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt518,rt2,rt925,rt283,rt284,rt285,(140627701,1894246),(69445749,3968841),rt1,rt2,(165056045,1592103),rt2,rt0,rt3,rt2,rt0,rt0,rt2,rt1,(75343201,3647702),(62504779,4426079),rt1,rt291,rt70,rt86] [rt22,rt22,rt22,rt22,rt22,rt22,rt1146,rt1146,rt2,rt0,rt804,rt175,rt175,rt175,rt804,rt175,rt175,rt175,rt804,rt175,rt175,rt80,rt80,rt70,rt86],
quote90 11937 58410308293 8100120899 251291681 989332 194179929 1333783 157785143 1675186 113414803 2377604 [rt0,rt1,rt1,(204704743,1251253),(185075526,1409237),(136469803,1956898),(192451599,1348107),(95037798,2861861),rt5,rt0,rt3,rt1,rt0,rt0,rt1,rt1,rt3,rt1,rt0,(85098287,3215917),(70597614,3902756),(265696049,938688),(164108504,1602930),rt1147,rt1148] [rt149,rt149,rt149,rt149,rt149,rt149,rt1149,rt1149,rt3,rt3,rt1150,rt176,rt176,rt176,rt2,rt176,rt176,rt176,rt1150,rt176,rt176,(115620235,2327063),(116375457,2312553),rt1147,rt1148],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt328,rt2,rt3,rt0,rt2,rt186,rt0,(84988269,3220407),rt5,rt0,(178034850,1467587),rt0,rt1,rt1,rt0,rt5,rt1,rt0,rt0,(81267643,3372246),(67541543,4087439),rt5,rt746,rt254,rt255] [rt9,rt9,rt9,rt9,rt9,rt9,rt1151,rt1151,rt3,(189686220,1371025),rt805,rt214,rt214,rt214,rt805,rt214,rt214,rt214,rt805,rt214,(70327508,3917510),rt563,rt747,rt254,rt255],
quote90 11937 113784549639 5122277068 130396771 2048409 0 0 0 0 0 0 [rt6,rt3,rt6,rt3,rt6,rt329,rt3,rt7,rt3,rt1,rt2,rt0,rt3,rt0,rt3,rt6,rt6,rt7,rt7,rt1152,rt317,rt5,rt81,rt70,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt465,rt465,rt2,rt0,rt932,rt83,rt83,rt83,rt932,rt83,rt83,rt83,rt932,rt83,rt34,rt256,rt71,rt70,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt1,rt2,rt2,(107771858,2512234),rt2,rt1,rt0,rt5,rt3,rt1,rt1,rt1,rt0,rt0,rt2,(89952211,3036192),rt317,rt5,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt1153,rt1153,rt0,(209373492,1224872),rt806,rt34,rt34,rt34,rt806,rt34,rt34,rt34,rt806,rt34,rt34,rt748,rt71,rt28,rt25],
quote90 11937 113551239399 5017527728 149071270 1774757 0 0 0 0 0 0 [rt1,rt5,rt0,rt0,rt0,(177680931,1470520),rt3,(120222376,2238646),rt0,rt5,rt2,rt5,rt2,rt5,rt5,rt1,rt5,rt0,rt5,rt8,(75981757,3617393),rt5,(167302409,1566434),(134860038,1981155),(138812358,1921600)] [rt807,rt807,rt807,rt807,rt807,rt807,(85592633,3195743),(85592633,3195743),(213390035,1202176),(213390035,1202176),(178082626,1467191),rt466,rt466,rt466,(178082626,1467191),rt466,rt466,rt466,rt0,rt466,rt466,(118227201,2276978),(118640374,2269040),(134860038,1981155),(138812358,1921600)],
quote90 11937 113784549639 5474588127 130396771 2048409 0 0 0 0 0 0 [rt7,rt0,rt0,rt1,rt0,rt3,rt2,(106619963,2539716),rt0,rt3,rt0,rt7,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt1152,rt317,rt2,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt465,rt465,rt2,rt2,rt3,rt83,rt83,rt83,rt2,rt83,rt83,rt83,rt7,rt83,rt34,rt256,rt71,rt28,rt25],
quote90 11937 113528969665 4836685514 150977093 1752980 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt0,rt1,(121610568,2211976),rt0,rt0,(208616358,1229150),rt3,rt5,rt0,rt1,rt2,rt0,rt1,rt0,(95227202,2856367),(76499179,3592834),rt5,(167609347,1562927),(134940839,1979937),(138867637,1920767)] [rt808,rt808,rt808,rt808,rt808,rt808,rt14,rt14,(214843184,1193965),(214843184,1193965),(179077702,1458944),rt467,rt467,rt467,(179077702,1458944),rt467,rt467,rt467,(179077702,1458944),rt467,rt467,(118370899,2274217),(118858035,2264858),(134940839,1979937),(138867637,1920767)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt5,rt3,rt3,rt7,rt6,rt85,rt6,(113977953,2364168),rt3,rt2,rt8,rt8,rt2,rt14,rt1,rt14,rt3,rt0,rt1,(92317829,2954207),rt317,rt0,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt1154,rt1154,rt3,rt6,rt0,rt34,rt34,rt34,rt2,rt34,rt34,rt34,rt2,rt34,rt34,rt750,rt71,rt28,rt25],
quote90 11937 117449736492 4622644698 171781399 1519413 0 0 0 0 0 0 [rt3,rt8,rt7,rt7,rt2,rt0,rt1,(136764322,1952460),rt0,rt1,rt2,rt1,rt3,rt2,rt3,rt1,rt6,rt7,rt6,(101003456,2688818),(78701455,3488302),rt5,(168915749,1547999),rt420,rt310] [rt268,rt268,rt268,rt268,rt268,rt268,rt1155,rt1155,rt0,rt0,rt2,rt177,rt177,rt177,rt0,rt177,rt177,rt177,(189940127,1368921),rt177,rt177,rt1156,rt1156,rt420,rt310],
quote90 11937 125242120668 1580170531 202426760 1265437 0 0 0 0 0 0 [rt5,rt0,rt2,rt0,rt0,rt2,rt2,(159086251,1660318),rt1,rt0,rt0,rt0,rt0,rt2,rt1,rt1,rt3,rt2,rt1,(109512051,2470716),(91554000,2980679),rt5,(176539953,1479976),(137291813,1944512),(140476019,1896531)] [rt809,rt809,rt809,rt809,rt809,rt809,(114035226,2362802),(114035226,2362802),rt5,rt5,rt0,rt567,rt567,rt567,rt1,rt567,rt567,rt567,(205940802,1244268),rt567,(95330434,2853372),(122250171,2199688),(125191061,2143187),(137291813,1944512),(140476019,1896531)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt7,rt0,rt6,rt6,rt3,rt1,(110126100,2456066),rt0,rt2,rt8,rt0,rt3,rt1,rt1,rt3,rt2,rt1,rt2,(90849593,3005092),rt317,rt0,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt1157,rt1157,rt0,rt0,rt3,rt34,rt34,rt34,(170845473,1527169),rt34,rt34,rt34,rt0,rt34,rt34,rt751,rt71,rt28,rt25],
quote90 11937 113511981392 5405048199 152594260 1734501 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,(248646780,1002953),(122788504,2189345),rt5,rt0,rt2,rt13,rt2,rt5,rt1,rt1,rt2,rt0,rt1,(95676204,2843343),(76893891,3574099),rt1,(167843492,1560251),rt1158,rt1159] [rt269,rt269,rt269,rt269,rt269,rt269,rt1160,rt1160,(215951706,1187701),(215951706,1187701),rt933,rt178,rt178,rt178,rt933,rt178,rt178,rt178,rt933,rt178,rt178,(118492832,2271874),(119024076,2261668),rt1158,rt1159],
quote90 11937 113801417261 2799018016 149823420 1766163 0 0 0 0 0 0 [rt5,rt1,rt13,rt0,rt2,rt2,rt2,(120770238,2228120),rt5,rt0,rt2,rt1,rt1,rt0,rt0,rt5,rt2,rt2,rt1,(94906888,2865658),(78734845,3486718),rt1,(168935556,1547772),rt1161,rt1162] [rt270,rt270,rt270,rt270,rt270,rt270,rt1163,rt1163,(221121911,1158486),rt0,rt0,rt179,rt179,rt179,rt1164,rt179,rt179,rt179,rt1164,rt179,rt179,(118283912,2275888),(119798500,2246790),rt1161,rt1162],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [rt5,rt1,rt1,rt1,rt1,rt282,rt2,(110660767,2443310),rt5,rt0,(199472709,1289919),rt0,rt0,rt0,rt2,rt1,rt2,rt0,rt0,(91053396,2998029),(75861064,3623122),(270751151,920914),rt752,rt257,rt258] [rt21,rt21,rt21,rt21,rt21,rt21,rt1165,rt1165,rt1,(213051078,1204091),rt810,rt215,rt215,rt215,rt810,rt215,rt215,rt215,rt810,rt215,(78990194,3474597),rt753,rt754,rt257,rt258],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt13,rt2,rt2,rt2,rt0,rt2,rt0,(125650360,2134363),rt1,rt0,(211989792,1210088),rt0,rt1,rt0,rt0,rt5,rt0,rt0,rt0,(96767076,2811700),(80718645,3394650),rt5,(170112358,1534325),rt755,rt756] [rt68,rt68,rt68,rt68,rt68,rt68,(90067906,3032183),(90067906,3032183),rt0,rt2,rt2,rt568,rt568,rt568,rt0,rt568,rt568,rt568,(181973482,1434945),rt568,(84048141,3258774),(118789075,2266183),(120633014,2230757),rt755,rt756]]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23749390196101436,42220385907038768,37576381866842272,49805052891978192,32409053908504672,46129740047078928,44336736577143120,51815098029915968⟩,⟨23749390063608480,38822205860432232,33151744399712248,44760708009477736,29548272013878504,42025299705549712,38085762429382080,47098937933995008⟩,⟨14616623448943044,30167045630355008,29833266022367228,37161878061643832,27518063214906752,35178106302731040,33256251913638948,39616255245141184⟩,⟨14616620141407460,28557437219831168,29833262714831644,36403299121972600,24922851815487804,34385221342245224,33256248606103364,38957935803292208⟩,⟨12011078135056688,26756686206410712,28449929841758020,34769084225822360,22940520616345716,32528790408576552,32054136155852072,37466910369905416⟩,⟨10550599817551808,26756685822231740,25162159116238804,33166604237761080,21698538132020284,31872869092333296,29655361124279456,36102844884858464⟩,⟨9714627372864974,23740751514643668,25162155612212240,31676984264931040,20584425963584456,29499537455618652,29309726696557452,34654820321979108⟩,⟨9714627144358834,23740751286137528,23231214353787692,30684954942638980,19678609185851696,29019638398697932,27803409749542852,33733288502466332⟩,⟨4448833392135812,22355617187700712,21300271421381296,29507961907246972,15660751603164404,27679245922259900,25545371110010592,32298387787697564⟩,⟨4448833193691588,20337951209474528,21300271222937072,28583151513212252,15660751404720180,26325049180819000,25545370911566368,31537484301626640⟩,⟨4448832995179380,20337951010962320,21300271024424864,28583151314700044,15660751206207972,26325048982306792,25545370713054160,31537484103114432⟩,⟨3865238010644055,18370725190378260,21300269339128216,27681459688702656,15591040251363342,25004705667588388,25545369027757512,30795601712381752⟩,⟨3865237796457899,18370724976192104,18394430570194700,26129670391462432,14722462093420202,24513299492127408,23479507836223368,29556320174734900⟩,⟨3865237339969587,12431883754087976,11248742163269894,18750376984786504,10379571918146968,17275592431597094,17019114651252940,22165892167617956⟩,⟨7688282164,5116568192581651,6085700293766527,11202260798066014,6891657092228682,12060228417281576,12977349697713042,18145921022765936⟩]
private theorem credit : claim92 p_31_20_0_0_0 mn introIndices startCap (flat92 53011142567640432) qs92 = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg 53011142567640432 ≤ 95261874125435964 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 vx1 95261874125435964 := approve _ lg mn tickets _ success 53011142567640432 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_20_0_0_0 95261874125435964 ≤ 99189957357706977 := by decide +kernel
end p_31_20_0_0_0_v
namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,18499329543,1885615040,323532803],
vx0,
![2296100504412,32282345987,20770660216,0],
![0,8121299710,0,0],
vx0,
![0,141424634625,0,862230824],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,144779002132,0],
![10808518386433,627127549482,0,1891140752],
![0,9011892333,30962751827,0],
![30506618134902,602491863403,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209672,114029911233,17927272170,480100472]
  | some i => match i.val with
    | 1 => ![339162342397,51041091099,8669967106,546762994]
    | 3 => ![763680096960,58411093628,12815878874,268669756]
    | 4 => ![603370988662,54961492473,11187855178,351690387]
    | 5 => vx15
    | 7 => ![1614577631855,113673907443,15573434328,562667710]
    | 9 => ![1684377103672,114523119321,18171501744,539039456]
    | 10 => vx15
    | 12 => ![1717221713012,113721682179,17774592432,528191602]
    | 13 => ![1614577631855,113673906740,16578821782,562667710]
    | 15 => ![1832263078745,118271035815,20270213412,493614924]
    | 16 => ![2499214680672,126162130698,23935219530,364675462]
    | 17 => ![1614577631855,113673906740,15954821648,562667710]
    | 18 => ![1737445508159,114189164853,18006131157,521512152]
    | 23 => ![1834014754672,113802216734,17679172010,493130764]
    | 24 => ![1683267549150,113557225340,16041437834,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt518,rt3,rt925,rt283,rt284,rt285,(140627701,1894246),(69445749,3968841),rt5,rt0,(165056045,1592103),rt0,rt2,rt1,rt0,rt1,rt1,rt0,rt3,(75343201,3647702),(62504779,4426079),rt5,rt291,rt70,rt86] [rt22,rt22,rt22,rt22,rt22,rt22,rt1146,rt1146,(175540781,1488257),rt2,rt804,rt175,rt175,rt175,rt804,rt175,rt175,rt175,rt804,rt175,rt175,rt80,rt80,rt70,rt86],
quote90 11937 58410308293 8100120899 250671290 991514 194179929 1333783 157785143 1675186 113414803 2377604 [rt0,(217911505,1176627),rt1,(204704743,1251253),(185075526,1409237),(136469803,1956898),(192451599,1348107),(95037798,2861861),rt0,rt1,rt2,rt1,rt2,rt2,rt1,rt5,rt0,rt1,rt2,(85098287,3215917),(70597614,3902756),rt5,(164108504,1602930),rt1147,rt1148] [rt149,rt149,rt149,rt149,rt149,rt149,rt1149,rt1149,rt3,(198269005,1299895),rt1150,rt176,rt176,rt176,rt3,rt176,rt176,rt176,rt1150,rt176,rt176,(115620235,2327063),(116375457,2312553),rt1147,rt1148],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt328,(191653059,1354725),rt2,rt0,rt293,rt186,rt0,(84988269,3220407),rt5,rt1,(178034850,1467587),rt0,rt1,rt1,rt0,rt5,rt2,rt0,rt0,(81267643,3372246),(67541543,4087439),rt5,rt746,rt254,rt255] [rt9,rt9,rt9,rt9,rt9,rt9,rt1151,rt1151,rt0,rt0,rt805,rt214,rt214,rt214,rt805,rt214,rt214,rt214,rt805,rt214,(70327508,3917510),rt563,rt747,rt254,rt255],
quote90 11937 113784549639 5122277068 130396771 2048409 0 0 0 0 0 0 [rt7,rt6,rt6,rt6,rt2,rt2,rt0,rt7,rt3,rt1,rt2,rt2,rt3,rt0,rt7,rt3,rt6,rt3,rt2,rt1152,rt317,rt5,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt465,rt465,rt2,rt0,rt932,rt83,rt83,rt83,rt932,rt83,rt83,rt83,rt3,rt83,rt34,rt256,rt71,rt28,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt5,rt0,rt0,rt0,rt64,rt2,(107771858,2512234),rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt1,(89952211,3036192),rt317,rt5,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt1153,rt1153,(209373492,1224872),(209373492,1224872),rt806,rt34,rt34,rt34,rt806,rt34,rt34,rt34,rt806,rt34,rt34,rt748,rt71,rt28,rt25],
quote90 11937 114522288692 4982116576 153995707 1718487 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt1,(183550461,1421876),rt1,(123809311,2169734),rt0,rt5,rt2,rt13,rt2,rt5,rt5,rt0,rt5,rt3,rt13,(96065311,2832056),(75882215,3622118),rt0,(167243360,1567109),(134844493,1981389),(138801724,1921760)] [rt811,rt811,rt811,rt811,rt811,rt811,(85328115,3206538),(85328115,3206538),rt1,(213110478,1203755),(180653792,1445882),rt468,rt468,rt468,(180653792,1445882),rt468,rt468,rt468,(180653792,1445882),rt468,rt468,(118598500,2269844),(118598500,2269844),(134844493,1981389),(138801724,1921760)],
quote90 11937 113784549639 5474588127 130396771 2048409 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt3,rt6,rt2,(106619963,2539716),rt2,rt3,(196098429,1317884),rt7,rt3,rt1,rt3,rt3,rt2,rt2,rt2,rt1152,rt317,rt2,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt465,rt465,rt0,rt2,rt6,rt83,rt83,rt83,rt6,rt83,rt83,rt83,rt3,rt83,rt34,rt256,rt71,rt28,rt25],
quote90 11937 113720787426 4829395706 150632068 1756923 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt0,rt0,rt0,(121359253,2216804),rt1,rt1,(208406497,1230336),rt1,rt1,rt2,rt2,rt1,rt1,rt1,rt0,(95131407,2859145),(76508353,3592398),rt1,(167614788,1562864),(134942271,1979916),(138868617,1920752)] [rt812,rt812,rt812,rt812,rt812,rt812,(86991980,3138785),(86991980,3138785),(214868947,1193819),rt1,(178897556,1460437),rt469,rt469,rt469,(178897556,1460437),rt469,rt469,rt469,(178897556,1460437),rt469,rt469,(118344884,2274717),(118861894,2264784),(134942271,1979916),(138868617,1920752)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt7,rt6,rt8,rt3,rt85,rt6,(113977953,2364168),rt6,rt0,rt7,rt7,rt2,rt7,rt2,rt7,rt3,rt2,rt1,(92317829,2954207),rt317,rt0,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt1154,rt1154,rt8,rt8,rt2,rt34,rt34,rt34,rt0,rt34,rt34,rt34,rt3,rt34,rt34,rt750,rt71,rt28,rt25],
quote90 11937 118270247470 4591025150 171781399 1519413 0 0 0 0 0 0 [rt6,rt7,rt3,rt8,rt2,rt1,rt2,rt6,rt0,rt2,rt0,rt3,rt6,rt0,rt6,rt2,rt6,rt3,rt6,(101003456,2688818),(78701455,3488302),rt5,(168915749,1547999),rt420,rt86] [rt268,rt268,rt268,rt268,rt268,rt268,rt1155,rt1155,rt2,rt1,rt0,rt177,rt177,rt177,rt0,rt177,rt177,rt177,(189940127,1368921),rt177,rt177,rt1156,rt1156,rt420,rt86],
quote90 11937 126161283477 1525346756 202840769 1262006 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt2,rt1,(159387813,1656872),rt5,rt0,rt0,rt2,rt3,rt1,rt1,rt1,rt2,rt1,rt1,(109626999,2467974),(91415950,2985464),rt5,(176458061,1480655),(137270255,1944837),(140461271,1896754)] [rt813,rt813,rt813,rt813,rt813,rt813,(114251390,2357644),(114251390,2357644),rt5,rt5,rt0,rt8,rt8,rt8,rt3,rt8,rt8,rt8,rt0,rt8,(95186690,2857542),(122281387,2199088),(125132988,2144303),(137270255,1944837),(140461271,1896754)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt2,rt7,rt6,rt141,rt2,(110126100,2456066),rt6,rt3,rt7,rt0,rt2,rt1,rt1,rt3,rt0,rt0,rt0,(90849593,3005092),rt317,rt0,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt1157,rt1157,rt2,rt0,rt3,rt34,rt34,rt34,rt2,rt34,rt34,rt34,rt2,rt34,rt34,rt751,rt71,rt28,rt25],
quote90 11937 114188346338 5382592996 152594260 1734501 0 0 0 0 0 0 [rt2,rt0,rt2,rt5,rt0,rt2,rt1,(122788504,2189345),rt5,rt13,rt0,rt1,rt3,rt5,rt0,rt2,rt0,rt0,rt1,(95676204,2843343),(76893891,3574099),rt1,(167843492,1560251),rt1158,rt1159] [rt269,rt269,rt269,rt269,rt269,rt269,rt1160,rt1160,rt1,(215951706,1187701),rt933,rt178,rt178,rt178,rt933,rt178,rt178,rt178,rt0,rt178,rt178,(118492832,2271874),(119024076,2261668),rt1158,rt1159],
quote90 11937 113801417261 2799018016 149823420 1766163 0 0 0 0 0 0 [rt5,rt1,rt13,rt0,rt1,rt2,rt1,(120770238,2228120),rt0,rt0,rt3,rt2,rt0,rt1,rt2,rt1,rt0,rt0,rt0,(94906888,2865658),(78734845,3486718),rt5,(168935556,1547772),rt1161,rt1162] [rt270,rt270,rt270,rt270,rt270,rt270,rt1163,rt1163,rt1,(221121911,1158486),rt1164,rt179,rt179,rt179,rt2,rt179,rt179,rt179,rt1164,rt179,rt179,(118283912,2275888),(119798500,2246790),rt1161,rt1162],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [rt5,rt5,rt1,rt1,rt421,rt282,rt3,(110660767,2443310),rt5,rt2,rt0,rt0,rt2,rt13,rt0,rt13,rt0,rt2,rt1,(91053396,2998029),(75861064,3623122),rt5,rt752,rt257,rt258] [rt21,rt21,rt21,rt21,rt21,rt21,rt1165,rt1165,(213051078,1204091),(213051078,1204091),rt810,rt215,rt215,rt215,rt810,rt215,rt215,rt215,rt810,rt215,(78990194,3474597),rt753,rt754,rt257,rt258],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt0,(181083492,1442321),rt0,(122301719,2198698),rt1,rt2,(209193504,1225889),rt1,rt1,rt0,rt2,rt5,rt1,rt0,rt2,(95490652,2848725),(79633473,3444064),rt5,(169468628,1541681),rt758,rt759] [rt20,rt20,rt20,rt20,rt20,rt20,(87667552,3115372),(87667552,3115372),rt1,rt0,(179573129,1454838),rt569,rt569,rt569,rt0,rt569,rt569,rt569,(179573129,1454838),rt569,(82918207,3304886),(118442443,2272842),(120176521,2239527),rt758,rt759]]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087908514953796,40558904225891136,35914900185694644,48143571210830560,30747572227357040,44468258365931296,42675254895995488,50153616348768336⟩,⟨22087908382460848,37160724179284608,31490262718564624,43099226328330112,27886790332730876,40363818024402088,36424280748234456,45437456252847384⟩,⟨20087619582667916,27682048898175152,28171784341219604,35500396380496216,25856581533759124,33516624621583416,31594770232491316,37954773563993560⟩,⟨12955138460259836,26895955538683548,28171781033684012,34741817440824976,23261370134340164,32723739661097588,31594766924955724,37296454122144584⟩,⟨10349596453909064,25095204525263084,26788448160610380,33107602544674724,21279038935198088,30867308727428920,30392654474704432,35805428688757792⟩,⟨8889118153920003,25095204158600024,23500677452607060,31505122574129340,20037056468388548,30211387428701564,27993879460647712,34441363221226704⟩,⟨8053145709233218,22079269851011924,23500673948580488,30015502601299296,18922944299952708,27838055791986912,27648245032925708,32993338658347348⟩,⟨8053145565399838,22079269707178544,21569732774828696,29023473363679992,18017127606892704,27358156819738948,26141928170583868,32071806923507352⟩,⟨2787351813176834,20694135608741732,19638789842422308,27846480328287980,13999270024205428,26017764343300928,23883889531051608,30636906208738600⟩,⟨2787351614737150,18676469630520088,19638789643982624,26921669934257796,13999269825765744,24663567601864564,23883889332611924,29876002722672212⟩,⟨2787351423681966,18676469439464904,19638789452927440,26921669743202612,13999269634710560,24663567410809380,23883889141556740,29876002531617028⟩,⟨2203756439146652,16709243618880846,19638787767630792,26019978117205232,13929558679865940,23343224096090972,23883887456260092,29134120140884348⟩,⟨2203756224960496,16709243404694690,16732948998697280,24468188819965012,13060980521922800,22851817920629992,21818026264725948,27894838603237500⟩,⟨2935388178,10770402182590604,10689137008314756,17088895413289094,8718090346649604,15614110860099724,15357633079755566,20504410596120568⟩,⟨2825846280,4922483284691776,5373614106040547,10296094564886042,6137864514930110,11110828171074294,11511475795124378,16484439451268560⟩]
private theorem credit : claim92 p_31_21_0_0_0 mn introIndices startCap (flat92 51349660886492800) qs92 = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg 51349660886492800 ≤ 93597533823101488 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 vx1 93597533823101488 := approve _ lg mn tickets _ success 51349660886492800 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_21_0_0_0 93597533823101488 ≤ 97376629868222557 := by decide +kernel
end p_31_21_0_0_0_v
namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![1460453045591,23232155435,19861661544,0],
vx0,
vx0,
![0,116434526320,0,966780775],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,31289751788,144441918100,0],
![11319351417995,626198636951,0,1921311478],
![0,9303451171,30962751827,0],
![30506618134902,601379793587,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076822722,114304923665,18469751800,464365874]
  | some i => match i.val with
    | 1 => ![339162325881,51041126939,8669967149,546763034]
    | 3 => ![767009209252,58285707578,12759173074,272305350]
    | 4 => ![603370988662,54961492473,11187855178,358134750]
    | 5 => ![1614577631855,113686544529,15386828015,571524999]
    | 7 => ![1614577631855,113673906740,15573434266,562668015]
    | 9 => ![1689375483672,113552214094,17626467494,537388684]
    | 10 => ![1614577607144,113686544529,15386828015,571524999]
    | 12 => ![1715379450323,113530871908,17930464770,528800006]
    | 13 => ![1614577631855,113673906740,16578821882,562667710]
    | 15 => ![1832262866672,117450632867,20292083375,493614924]
    | 16 => ![2507994251672,125272565831,23901023198,360019499]
    | 17 => ![1614577631855,113673906740,15954821726,562667710]
    | 18 => ![1734952235213,113677909571,18159276134,522335580]
    | 23 => ![1841104346879,113836445940,17569402055,491170806]
    | 24 => ![1683267556582,113557225340,16041437834,540454215]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt518,rt2,rt0,rt283,rt284,rt285,rt3,rt367,rt2,rt2,rt1017,rt1,rt2,rt0,rt2,rt1,rt2,rt0,rt1,rt907,rt908,rt5,rt291,rt70,rt86] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt2,(148191330,1784812),rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt80,rt80,rt70,rt86],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1073,rt2,rt1,rt630,rt631,rt901,rt520,rt1,rt0,rt0,rt1,rt1,rt1,rt0,rt13,rt0,rt0,rt0,(85758001,3188994),(60922762,4544774),rt1,rt1061,rt417,rt418] [rt42,rt42,rt42,rt42,rt42,rt42,rt196,rt196,rt3,rt0,rt814,rt216,rt216,rt216,rt814,rt216,rt216,rt216,rt814,rt216,(75934144,3619653),rt1062,rt1063,rt417,rt418],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt0,rt0,rt2,rt3,rt293,rt186,rt0,rt368,rt1,rt0,(179772397,1453187),rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt0,(82060782,3339878),(57803228,4796801),rt1,rt746,rt254,rt255] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,rt2,(162336769,1623175),rt815,rt217,rt217,rt217,rt815,rt217,rt217,rt217,rt815,rt217,(72045957,3823644),rt563,rt747,rt254,rt255],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt6,rt3,rt14,rt3,rt329,rt0,rt197,rt8,rt0,(197835976,1303484),rt2,rt7,rt2,rt3,rt7,rt2,rt14,rt7,rt1166,rt318,rt5,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt1167,rt110,rt84,rt84,rt84,rt110,rt84,rt84,rt84,rt3,rt84,rt319,rt256,rt71,rt28,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt0,rt64,rt2,rt369,rt1,rt2,rt0,rt5,rt1,rt5,rt1,rt0,rt2,rt1,rt2,(90745350,3008705),rt318,rt1,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt2,rt2,rt110,rt218,rt218,rt218,rt110,rt218,rt218,rt218,rt110,rt218,rt319,rt748,rt71,rt28,rt25],
quote90 11937 113551422590 5017521047 149376771 1771267 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,(178045063,1467502),rt0,(128136770,2086594),rt1,rt5,rt0,rt5,rt1,rt5,rt1,rt0,rt5,rt0,rt5,(95576016,2846249),(66239186,4168553),rt5,(167299884,1566463),rt1168,rt1169] [rt271,rt271,rt271,rt271,rt271,rt271,rt1170,rt1170,rt1171,rt1171,rt816,rt180,rt180,rt180,rt816,rt180,rt180,rt180,rt816,rt180,rt180,(118250235,2276535),(118638583,2269074),rt1168,rt1169],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt6,rt1,rt197,rt1,rt6,(197835976,1303484),rt3,rt2,rt0,rt0,rt0,rt3,rt1,rt0,rt1166,rt318,rt0,rt2,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt0,rt0,rt110,rt84,rt84,rt84,rt110,rt84,rt84,rt84,rt110,rt84,rt319,rt256,rt71,rt28,rt25],
quote90 11937 113530086433 4836643073 151953016 1741828 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt2,rt0,rt0,(130013294,2054187),rt0,rt0,rt1,rt0,rt5,rt2,rt3,rt0,rt1,rt13,rt1,(96291303,2825501),(66734917,4137678),rt5,(167593955,1563103),rt1172,rt1173] [rt272,rt272,rt272,rt272,rt272,rt272,rt1174,rt1174,rt1175,rt1175,rt817,rt181,rt181,rt181,rt817,rt181,rt181,rt181,rt817,rt181,rt181,(118444483,2272803),(118847120,2265068),rt1172,rt1173],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt3,rt6,rt6,rt85,rt7,rt7,rt7,rt0,rt3,rt3,rt3,rt14,rt2,rt7,rt6,rt0,rt0,(93110968,2926719),rt318,rt0,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt3,rt6,rt3,rt219,rt219,rt219,rt3,rt219,rt219,rt219,rt3,rt219,rt319,rt750,rt71,rt28,rt25],
quote90 11937 117449727331 4622645051 171966737 1517877 0 0 0 0 0 0 [rt6,rt6,rt7,rt3,rt0,rt0,rt0,rt3,rt1,rt0,rt0,rt0,rt6,rt0,rt7,rt1,rt2,rt14,rt2,(101848054,2664319),(68963133,3998899),rt5,(168915745,1547999),rt1176,rt310] [rt273,rt273,rt273,rt273,rt273,rt273,rt1177,rt1177,(193678667,1337938),rt0,rt934,rt182,rt182,rt182,rt934,rt182,rt182,rt182,rt934,rt182,rt182,rt1178,rt1178,rt1176,rt310],
quote90 11937 125271718549 1578405155 202550972 1264408 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt2,rt1,rt0,(166868595,1571391),rt0,rt5,rt1,rt1,rt0,rt2,rt5,rt5,rt1,rt2,rt1,(110339677,2450971),(81845005,3348683),rt5,(176557346,1479832),rt1179,rt1180] [rt274,rt274,rt274,rt274,rt274,rt274,rt1181,rt1181,rt1,rt0,rt935,rt220,rt220,rt220,rt935,rt220,rt220,rt220,rt0,rt220,(102011633,2659574),(122259536,2199508),(125203395,2142950),rt1179,rt1180],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt0,rt2,rt6,rt2,rt1,rt372,rt7,rt1,rt3,rt3,rt2,rt2,rt0,rt3,rt0,rt3,rt0,(91642732,2977604),rt318,rt1,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt2,rt1167,rt110,rt221,rt221,rt221,rt110,rt221,rt221,rt221,rt110,rt221,rt319,rt751,rt71,rt28,rt25],
quote90 11937 113677089693 5399566631 153892100 1719671 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt5,(131425713,2032904),rt1,rt0,rt1,rt1,rt2,rt13,rt13,rt1,rt0,rt2,rt0,(96829684,2809884),(67108044,4114439),rt1,(167815295,1560573),rt1182,rt1183] [rt275,rt275,rt275,rt275,rt275,rt275,rt1184,rt1184,rt1185,rt1185,rt818,rt183,rt183,rt183,rt818,rt183,rt183,rt183,rt818,rt183,rt183,(118590688,2269994),(119004081,2262052),rt1182,rt1183],
quote90 11937 113835661526 2797130578 148893163 1776793 0 0 0 0 0 0 [rt5,rt1,rt5,rt3,rt1,(177468641,1472279),rt0,(127784512,2093362),rt1,rt1,(209086359,1226494),rt0,rt2,rt0,rt0,rt5,rt0,rt0,rt2,(95441744,2850144),(69131686,3988402),rt5,(169015732,1546856),rt1186,rt1187] [rt276,rt276,rt276,rt276,rt276,rt276,rt1188,rt1188,rt0,rt0,rt819,rt222,rt222,rt222,rt819,rt222,rt222,rt222,rt819,rt222,(86165750,3172354),(118213772,2277236),(119855355,2245697),rt1186,rt1187],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt1,rt5,rt1,rt421,rt282,rt2,rt652,rt5,rt0,rt2,rt0,rt0,rt1,rt1,rt5,rt0,rt0,rt2,(91846535,2970541),(66122750,4175805),rt5,rt752,rt257,rt258] [rt21,rt21,rt21,rt21,rt21,rt21,rt243,rt243,rt0,rt0,rt820,rt223,rt223,rt223,rt820,rt223,rt223,rt223,rt820,rt223,(82415411,3325405),rt753,rt754,rt257,rt258],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt5,rt1,rt2,rt3,rt1,(186563087,1396908),rt0,(133342229,2004026),rt0,rt2,(213727339,1200270),rt0,rt2,rt0,rt1,rt1,rt2,rt0,rt2,(97560215,2788694),(70980331,3881851),rt5,(170112358,1534325),rt755,rt756] [rt68,rt68,rt68,rt68,rt68,rt68,rt653,rt653,(199343841,1290987),(199343841,1290987),(157461907,1678879),rt570,rt570,rt570,(157461907,1678879),rt570,rt570,rt570,(157461907,1678879),rt570,(88469901,3087565),(118789075,2266183),(120633014,2230757),rt755,rt756]]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23749601966878328,42220597677815664,37576593637619168,49805264662755104,32409265679281572,46129951817855824,44336948347920016,51815309800692864⟩,⟨23749600987475876,38822416784299632,33151955323579652,44760918933345136,29548482937745908,42025510629417120,38085973353249488,47099148857862416⟩,⟨21753415618358072,29343743676941536,29833476946234632,37162088985511256,27518274138774156,35178317226598436,33256462837506340,39616466169008592⟩,⟨14608788639644890,28558075858988984,29833474664170544,36403511071311520,24926398299413164,34385433291584116,33256460555442252,38958147752631112⟩,⟨12011289606784992,26756897678139016,28449410090658912,34769236540699156,22940732088074020,32529316356346440,32054347627580360,37467150430364768⟩,⟨10552030113452990,26756897049863544,25161785365608656,33166768139911656,21698749359652068,31873359060092852,29655505877108740,36103126754629496⟩,⟨9705483362117726,23741190870100956,25161783122442616,31677049371482952,20588021523069064,29499976811075940,29309832825365768,34655063127116792⟩,⟨9705483111710266,23741190619693496,23229745401994544,30685066808402740,19681143092582328,29020077732253900,27803784432156500,33733542897304116⟩,⟨4449087745621292,22356102641296656,21297705988113648,29508060478858824,15661005956649886,27679731375855848,25545410545016156,32298642688029252⟩,⟨4449087059046088,20338410135490428,21297705301538444,28582949427129236,15661005270074682,26325508106834900,25545409858440952,31537714436044124⟩,⟨4449086879337368,20338409955781708,21297705121829724,28582949247420516,15661005090365962,26325507927126180,25545409678732232,31537714256335404⟩,⟨3865468135617248,18371158718487028,21297703408285296,27680964927850564,15591270376336536,25005139195697156,25545407965187804,30795808166516300⟩,⟨3865467662819044,18371158245688824,18392330390042420,26129330086825104,14722691959781346,24513732761624128,23479417585294240,29556520931044056⟩,⟨1201901121553512,12432233972277072,12581585068727856,18749880707671540,10379802010571214,17275942649786190,17018670290289464,22165807170854932⟩,⟨7719361700,5116568223661187,6085700324846063,11202260829145550,6891657123308218,12060228448361112,12977349728792578,18145921053845472⟩]
private theorem credit : claim92 p_31_24_0_0_0 mn introIndices startCap (flat92 53011362295360608) qs92 = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg 53011362295360608 ≤ 94940009817258958 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 vx1 94940009817258958 := approve _ lg mn tickets _ success 53011362295360608 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_24_0_0_0 94940009817258958 ≤ 98868093049529971 := by decide +kernel
end p_31_24_0_0_0_v
namespace p_31_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316281774105,31192869097,3048864158,197756172],
vx0,
![666013947592,0,6312343599,0],
![0,103307841694,11226040041,0],
vx0,
![0,0,0,1087110725],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,678664792275,9189585157,124368312],
![11031341591429,0,167449769876,1904512674],
vx0,
![31297819838112,487482201320,0,0],
![22909134300221,138311210695,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076857390,114304837573,18469751748,464364863]
  | some i => match i.val with
    | 1 => ![339162358798,51041102225,8669967114,546763224]
    | 3 => ![767009209252,58285707578,12759173039,270022592]
    | 4 => ![649613274801,55817115410,11628541545,332517888]
    | 5 => ![1614577610010,113674024731,15386827398,567558638]
    | 7 => ![1614577610520,113673906740,15573434310,562667710]
    | 9 => ![1663988348541,115989832198,20114662790,546435028]
    | 10 => vx16
    | 12 => ![1685629664541,116288571127,20447523800,539954363]
    | 13 => ![1614577610010,113673913053,16578821740,562667710]
    | 15 => ![1832263029042,116137038089,20278682190,496049853]
    | 16 => ![2507051801622,122012957458,23892041730,354350038]
    | 17 => ![1614577610010,113673906740,15954821718,562667710]
    | 18 => ![1732410180541,114658921842,18315406782,525947613]
    | 23 => ![1840853422541,114311660032,17568284246,493476993]
    | 24 => ![1683267571446,113673706874,16041437826,540661743]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478317,1463912),rt939,rt3,rt940,rt941,rt942,(149659736,1768033),(73906013,3722043),rt0,rt0,rt669,rt0,rt1,rt0,rt2,rt1,rt3,rt0,rt1,rt512,rt513,(237102148,1068188),rt1189,rt108,rt109] [rt12,rt12,rt12,rt12,rt12,rt12,rt943,rt943,rt362,rt362,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt470,rt470,rt108,rt109],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,rt1,rt0,rt944,rt945,rt3,rt0,(99148025,2742637),rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt5,rt1,rt2,rt0,rt946,rt947,rt1,(151285699,1749454),rt612,rt613] [rt90,rt90,rt90,rt90,rt90,rt90,rt948,rt948,rt363,rt363,rt230,rt73,rt73,rt73,rt230,rt73,rt73,rt73,rt230,rt73,rt949,rt1190,rt1190,rt612,rt613],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt328,rt0,rt0,rt0,rt293,rt186,rt0,(92168819,2959371),rt0,rt2,rt514,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt2,rt515,rt950,(242786187,1036069),(149958112,1764624),rt614,rt615] [rt9,rt9,rt9,rt9,rt9,rt9,rt951,rt951,rt364,rt364,rt231,rt37,rt37,rt37,rt231,rt37,rt37,rt37,rt231,rt37,rt952,rt1191,rt1191,rt614,rt615],
quote90 11937 113673213661 5126230689 130396771 2048409 0 0 0 0 0 0 [rt0,rt6,rt2,rt2,rt2,rt329,rt2,(113800513,2368402),rt3,rt0,rt3,rt1,rt3,rt0,rt2,rt2,rt7,rt6,rt6,rt192,rt128,rt1,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt365,rt365,rt63,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,rt139,rt139,rt61,rt62],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt3,rt64,rt2,(114952408,2340919),rt1,rt0,rt0,rt13,rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt953,rt128,(249518746,998026),rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt232,rt232,rt3,rt63,rt26,rt74,rt74,rt74,rt26,rt74,rt74,rt74,rt26,rt74,rt129,rt139,rt139,rt61,rt62],
quote90 11937 115989040049 4928628711 170463172 1530338 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt2,(203178349,1259878),rt2,(142984681,1858730),rt0,rt5,rt0,rt0,rt0,rt5,rt1,rt0,rt5,rt1,rt5,(95769155,2840646),(50447687,5515438),(250423403,992914),(154675277,1710722),rt616,rt617] [rt233,rt233,rt233,rt233,rt233,rt233,rt954,rt954,rt955,rt955,rt618,rt153,rt153,rt153,rt618,rt153,rt153,rt153,rt618,rt153,rt153,(109686004,2466566),(109686004,2466566),rt616,rt617],
quote90 11937 113673213661 5478210593 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt1,rt0,rt0,rt2,rt3,(113800513,2368402),rt1,rt6,rt0,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt192,rt128,rt1,rt2,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt365,rt365,rt63,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,rt139,rt139,rt61,rt62],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt2,rt1,rt3,(145039380,1827769),rt0,rt3,rt956,rt1,rt1,rt5,rt0,rt0,rt0,rt13,rt2,rt957,rt958,(250819635,990992),(154920012,1707925),rt619,rt620] [rt91,rt91,rt91,rt91,rt91,rt91,rt959,rt959,rt366,rt366,rt234,rt53,rt53,rt53,rt234,rt53,rt53,rt53,rt234,rt53,rt53,rt1192,rt1192,rt619,rt620],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt3,rt6,rt3,rt6,rt85,rt7,(121158503,2220661),rt6,rt1,rt7,rt7,rt0,rt6,rt2,rt3,rt2,rt2,rt1,rt960,rt128,rt0,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt232,rt232,rt6,rt7,rt26,rt112,rt112,rt112,rt26,rt112,rt112,rt112,rt26,rt112,rt129,rt139,rt139,rt61,rt62],
quote90 11937 116136247636 4673261844 171853167 1518818 0 0 0 0 0 0 [rt3,rt2,rt3,rt3,rt1,rt0,rt1,rt6,rt1,rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt8,rt6,rt6,(96155083,2829452),(53655608,5179248),rt5,(156578235,1688977),rt621,rt622] [rt140,rt140,rt140,rt140,rt140,rt140,rt961,rt961,rt3,rt962,rt325,rt193,rt193,rt193,rt325,rt193,rt193,rt193,rt325,rt193,(87987952,3104268),rt1193,rt1193,rt621,rt622],
quote90 11937 122012092783 1772826629 170456489 1530393 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt1,rt0,(166301836,1577867),rt0,rt2,(229274650,1112418),rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt0,(104657105,2586546),(66519509,4151094),rt5,(164209175,1601780),rt963,rt964] [rt235,rt235,rt235,rt235,rt235,rt235,rt965,rt965,rt2,rt0,rt623,rt194,rt194,rt194,rt623,rt194,rt194,rt194,rt623,rt194,(109083012,2480952),(116446847,2311182),(116446847,2311182),rt963,rt964],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt0,rt6,rt6,rt141,rt2,(117306650,2294663),rt3,rt0,rt6,rt0,rt1,rt2,rt0,rt8,rt0,rt1,rt0,rt966,rt128,rt0,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt232,rt232,rt63,rt63,rt26,rt75,rt75,rt75,rt26,rt75,rt75,rt75,rt26,rt75,rt129,rt139,rt139,rt61,rt62],
quote90 11937 114658119352 5366996610 155215241 1704552 0 0 0 0 0 0 [rt1,rt3,rt0,rt5,rt1,rt2,rt1,(131878164,2026086),rt5,rt1,rt0,rt5,rt0,rt1,rt5,rt1,rt2,rt1,rt2,(91535611,2981316),(51752056,5374416),rt1,(155449036,1701880),(134095046,1992682),(138397151,1927856)] [rt821,rt821,rt821,rt821,rt821,rt821,(86640104,3152996),(86640104,3152996),(145342428,1823203),(145342428,1823203),(114806135,2344409),rt571,rt571,rt571,(114806135,2344409),rt571,rt571,rt571,(114806135,2344409),rt571,(84866383,3225381),(110234706,2453475),(110234706,2453475),(134095046,1992682),(138397151,1927856)],
quote90 11937 114310851750 2770939561 148883694 1776901 0 0 0 0 0 0 [rt5,rt1,rt5,rt2,rt0,(177457354,1472373),rt1,(127266296,2103318),rt2,rt2,(196677963,1313081),rt3,rt2,rt1,rt1,rt5,rt1,rt2,rt1,(89777676,3042241),(53819372,5163209),rt5,(156675380,1687867),rt967,rt968] [rt236,rt236,rt236,rt236,rt236,rt236,rt969,rt969,(151148357,1751023),rt2,rt625,rt195,rt195,rt195,rt625,rt195,rt195,rt195,rt625,rt195,(88256503,3094961),(111104352,2432727),(111104352,2432727),rt967,rt968],
quote90 11937 113672857950 1618676959 135944316 1964816 0 0 0 0 0 0 [rt5,rt1,rt1,rt1,rt421,rt282,rt3,(117841317,2284391),rt1,rt2,rt0,rt1,rt1,rt1,rt2,rt1,rt0,rt0,rt2,(86185096,3171564),(50815221,5475702),rt1,(154893300,1708230),rt626,rt627] [rt21,rt21,rt21,rt21,rt21,rt21,rt971,rt971,rt900,rt3,rt326,rt113,rt113,rt113,rt326,rt113,rt113,rt113,rt326,rt113,(83330100,3288077),rt1194,rt1194,rt626,rt627],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt5,rt0,rt2,rt1,rt2,rt0,rt2,(132830910,2011730),rt2,rt1,(201324702,1274571),rt2,rt2,rt0,rt2,rt0,rt0,rt2,rt2,(91898776,2968730),(55672802,4984865),(255441687,974741),(157774846,1675304),(134707313,1983456),(138816024,1921545)] [rt68,rt68,rt68,rt68,rt68,rt68,(95215009,2856720),(95215009,2856720),(156353599,1691544),rt2,(123503870,2175602),rt572,rt572,rt572,(123503870,2175602),rt572,rt572,rt572,(123503870,2175602),rt572,(91295877,2989625),(111884024,2414125),(111884024,2414125),(134707313,1983456),(138816024,1921545)]]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23752146311759416,42223142022696752,37579137982500264,49807809007636184,32411810024162660,46132496162736912,44339492692801104,51817854145573960⟩,⟨23752145344093444,38824961140917200,33154499680197220,44763463289962704,29551027294363468,42028054986034672,38088517709867056,47101693214479984⟩,⟨14619216420287708,30170356771735608,29836021430491812,37164633469768408,27402280900623552,35180861710855612,33259007321763520,39619010653265760⟩,⟨14619213150642092,28560674062203280,29836018160846196,36406054567987144,24929364628088852,34375707094185976,33259004052117904,38960691249306752⟩,⟨12013833792472822,26759441863826844,28452670732194112,34771876201399808,22943276273761848,32522399786742604,32056891813268200,37468834547389728⟩,⟨10517899660768614,26759441272059640,25164902752482700,33169388742118012,21701293581848164,31867517612825876,29658115231654604,36103392655609568⟩,⟨9714459293704468,23736908782027856,25164899306704628,31679761222035612,20591067090873040,29495694723002840,29312480056709464,34655918634319924⟩,⟨9714458946510144,23736908434833532,23233593957885284,30686904319840316,19684682760581336,29015795547393932,27806577327877228,33733891466680076⟩,⟨4449435953776564,22351992477648160,21302286651199288,29509103116889584,15661354164805156,27675621212207348,25548395017728924,32298633826345348⟩,⟨4449435460402564,20334802516795672,21302286157825288,28584390909071604,15661353671431156,26321900488140144,25548394524354924,31538043044676540⟩,⟨4449435283853216,20334802340246324,21302285981275940,28584390732522256,15661353494881808,26321900311590796,25548394347805576,31538042868127192⟩,⟨3865796908507734,18368041057009068,21302284428830212,27682795258493652,15591599149227022,25002021534219192,25548392795359848,30796465784594024⟩,⟨3865793534317394,18368037682818728,18396199801252792,26130332850722548,14723017831279698,24510612198754028,23482055368130488,29556618824134888⟩,⟨3865793216897806,11701215143185278,12584036977059044,18750502668075096,10380127795075188,17274233040079812,17020678812405966,22166055216544036⟩,⟨900787844,5116561405087331,6085693506272207,11202254010571694,6891650304734362,12060221629787256,12977342910218722,18145914235271616⟩]
private theorem credit : claim92 p_31_24_8_0_0 mn introIndices startCap (flat92 53013902738872624) qs92 = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg 53013902738872624 ≤ 92771991097781013 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 vx1 92771991097781013 := approve _ lg mn tickets _ success 53013902738872624 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_24_8_0_0 92771991097781013 ≤ 96700074330052026 := by decide +kernel
end p_31_24_8_0_0_v
namespace p_31_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx7,
vx0,
![1460453045591,0,13881773194,0],
![0,0,5979888351,0],
![0,139666681755,0,0],
![0,0,0,966780775],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,656667877761,3295383678,0],
![11319351417995,0,141146534422,1915998216],
![0,9303451171,4607138654,0],
![30506618134902,464460747729,26355613174,0],
![22856032845581,137739556836,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209672,114029911233,17927272169,480100471]
  | some i => match i.val with
    | 1 => ![339162325881,51041107850,8669967148,546763034]
    | 3 => ![767009209252,58285707578,12759173073,272305350]
    | 4 => ![603370988662,54961492473,11187855177,358134750]
    | 5 => ![1614577631855,113686544529,15386828014,571524999]
    | 7 => ![1614577631855,113673906740,15573434325,562668015]
    | 9 => ![1689375483672,113552458847,17626467493,537388684]
    | 10 => ![1614577631855,113686544529,15386828014,571524999]
    | 12 => ![1715379450323,114036382251,17930464769,528800006]
    | 13 => ![1614577631855,113673906740,16578821881,562667710]
    | 15 => ![1832262866672,118271143845,20292083374,493614924]
    | 16 => ![2507994251672,126093076809,23901023395,365332761]
    | 17 => ![1614577631855,113673906740,15954821725,562667710]
    | 18 => ![1734952235213,114498420549,18159276134,522335580]
    | 23 => ![1841104346879,113836445940,17569402054,491170806]
    | 24 => ![1683267556582,113557225340,16041437833,540454215]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt518,rt686,rt925,rt283,rt284,rt285,rt519,rt367,rt1,rt0,rt1017,rt0,rt1,rt1,rt1,rt2,rt2,rt0,rt3,rt907,rt908,rt5,rt291,rt70,rt86] [rt22,rt22,rt22,rt22,rt22,rt22,rt154,rt154,rt2,(148191330,1784812),rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt80,rt80,rt70,rt86],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1073,rt0,rt972,rt630,rt631,rt901,rt520,rt0,rt1,rt2,rt1,rt2,rt1,rt0,rt13,rt0,rt1,rt1,(85758001,3188994),(60922762,4544774),rt5,rt1061,rt417,rt418] [rt42,rt42,rt42,rt42,rt42,rt42,rt196,rt196,rt0,(171097784,1525078),rt814,rt216,rt216,rt216,rt814,rt216,rt216,rt216,rt814,rt216,(75934144,3619653),rt1062,rt1063,rt417,rt418],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt328,rt0,rt0,rt0,rt293,rt186,rt2,rt368,rt1,rt2,(179772397,1453187),rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt0,(82060782,3339878),(57803228,4796801),rt1,rt746,rt254,rt255] [rt9,rt9,rt9,rt9,rt9,rt9,rt155,rt155,(162336769,1623175),(162336769,1623175),rt815,rt217,rt217,rt217,rt815,rt217,rt217,rt217,rt815,rt217,(72045957,3823644),rt563,rt747,rt254,rt255],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt3,rt6,rt8,rt3,rt2,rt2,rt1,rt197,rt2,rt0,rt0,rt1,rt14,rt5,rt2,rt3,rt2,rt8,rt6,rt1166,rt318,rt5,rt81,rt70,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt1167,rt2,rt110,rt84,rt84,rt84,rt110,rt84,rt84,rt84,rt110,rt84,rt319,rt256,rt71,rt70,rt25],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt0,rt64,rt0,rt369,rt2,rt2,(198797868,1295512),rt5,rt2,rt5,rt1,rt1,rt2,rt2,rt2,(90745350,3008705),rt318,rt5,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt0,rt110,rt218,rt218,rt218,rt110,rt218,rt218,rt218,rt110,rt218,rt319,rt748,rt71,rt28,rt25],
quote90 11937 113551422590 5017521047 149376771 1771267 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt0,(178045063,1467502),rt0,(128136770,2086594),rt0,rt5,rt1,rt1,rt1,rt5,rt5,rt2,rt5,rt3,rt1,(95576016,2846249),(66239186,4168553),rt1,(167299884,1566463),rt1168,rt1169] [rt271,rt271,rt271,rt271,rt271,rt271,rt1170,rt1170,rt1171,rt1171,rt816,rt180,rt180,rt180,rt816,rt180,rt180,rt180,rt816,rt180,rt180,(118250235,2276535),(118638583,2269074),rt1168,rt1169],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt7,rt0,rt0,rt1,rt1,rt3,rt1,rt197,rt0,rt3,rt0,rt7,rt0,rt0,rt1,rt2,rt0,rt0,rt0,rt1166,rt318,rt3,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt54,rt54,rt1167,rt0,rt110,rt84,rt84,rt84,rt3,rt84,rt84,rt84,rt110,rt84,rt319,rt256,rt71,rt28,rt25],
quote90 11937 114035548160 4817433596 151953016 1741828 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt3,(130013294,2054187),rt3,rt2,(210947507,1215978),rt1,rt5,rt0,rt0,rt0,rt1,rt5,rt2,(96291303,2825501),(66734917,4137678),rt5,(167593955,1563103),rt1172,rt1173] [rt272,rt272,rt272,rt272,rt272,rt272,rt1174,rt1174,rt1175,rt1175,rt817,rt181,rt181,rt181,rt817,rt181,rt181,rt181,rt817,rt181,rt181,(118444483,2272803),(118847120,2265068),rt1172,rt1173],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt2,rt6,rt2,rt2,rt7,(121669821,2210838),rt6,rt0,rt7,rt6,rt0,rt3,rt2,rt2,rt2,rt0,rt0,(93110968,2926719),rt318,rt1,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt3,rt3,rt8,rt219,rt219,rt219,rt6,rt219,rt219,rt219,rt7,rt219,rt319,rt750,rt71,rt28,rt25],
quote90 11937 118270238309 4591025503 171966737 1517877 0 0 0 0 0 0 [rt7,rt3,rt7,rt3,rt2,rt0,rt0,(144591189,1834523),rt0,rt0,rt0,rt0,rt8,rt0,rt2,rt0,rt7,rt6,rt6,(101848054,2664319),(68963133,3998899),rt5,(168915745,1547999),rt1176,rt310] [rt273,rt273,rt273,rt273,rt273,rt273,rt1177,rt1177,rt0,rt0,rt934,rt182,rt182,rt182,rt934,rt182,rt182,rt182,rt2,rt182,rt182,rt1178,rt1178,rt1176,rt310],
quote90 11937 126092229527 1529465502 202550972 1264408 0 0 0 0 0 0 [rt5,rt1,rt2,rt2,rt0,rt2,rt3,(166868595,1571391),rt0,rt1,(241723583,1042074),rt1,rt0,rt2,rt0,rt5,rt0,rt3,rt1,(110339677,2450971),(81845005,3348683),rt5,(176557346,1479832),rt1179,rt1180] [rt274,rt274,rt274,rt274,rt274,rt274,rt1181,rt1181,rt2,rt1,rt935,rt220,rt220,rt220,rt935,rt220,rt220,rt220,rt935,rt220,(102011633,2659574),(122259536,2199508),(125203395,2142950),rt1179,rt1180],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt7,rt0,rt8,rt7,rt3,rt0,rt372,rt3,rt1,rt3,rt3,rt0,rt2,rt2,rt2,rt0,rt0,rt1,(91642732,2977604),rt318,rt2,rt81,rt28,rt25] [rt4,rt4,rt4,rt4,rt4,rt4,rt38,rt38,rt0,rt3,rt110,rt221,rt221,rt221,rt110,rt221,rt221,rt221,rt110,rt221,rt319,rt751,rt71,rt28,rt25],
quote90 11937 114497600672 5372325804 153892100 1719671 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt1,rt2,rt1,(131425713,2032904),rt5,rt5,rt1,rt1,rt0,rt1,rt5,rt5,rt1,rt0,rt3,(96829684,2809884),(67108044,4114439),rt1,(167815295,1560573),rt1182,rt1183] [rt275,rt275,rt275,rt275,rt275,rt275,rt1184,rt1184,rt1185,rt1185,rt818,rt183,rt183,rt183,rt818,rt183,rt183,rt183,rt818,rt183,rt183,(118590688,2269994),(119004081,2262052),rt1182,rt1183],
quote90 11937 113835661526 2797130578 148893163 1776793 0 0 0 0 0 0 [rt5,rt1,rt5,rt0,rt0,(177468641,1472279),rt1,(127784512,2093362),rt0,rt1,(209086359,1226494),rt0,rt1,rt3,rt0,rt5,rt0,rt0,rt1,(95441744,2850144),(69131686,3988402),rt5,(169015732,1546856),rt1186,rt1187] [rt276,rt276,rt276,rt276,rt276,rt276,rt1188,rt1188,rt0,rt0,rt819,rt222,rt222,rt222,rt819,rt222,rt222,rt222,rt819,rt222,(86165750,3172354),(118213772,2277236),(119855355,2245697),rt1186,rt1187],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [rt1,rt5,rt5,rt1,rt421,rt282,rt0,rt652,rt5,rt0,rt2,rt2,rt1,rt3,rt0,rt5,rt3,rt1,rt1,(91846535,2970541),(66122750,4175805),rt5,rt752,rt257,rt258] [rt21,rt21,rt21,rt21,rt21,rt21,rt243,rt243,rt2,rt0,rt820,rt223,rt223,rt223,rt820,rt223,rt223,rt223,rt820,rt223,(82415411,3325405),rt753,rt754,rt257,rt258],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt0,rt3,rt2,(129993587,2054484),rt1,rt0,(210931051,1216071),rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt2,(96283791,2825719),(69895158,3941126),rt1,(169468628,1541681),rt758,rt759] [rt20,rt20,rt20,rt20,rt20,rt20,rt760,rt760,rt0,rt0,(155054573,1706388),rt573,rt573,rt573,(155054573,1706388),rt573,rt573,rt573,(155054573,1706388),rt573,(87117341,3134441),(118442443,2272842),(120176521,2239527),rt758,rt759]]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22088120564706720,40559116275644064,35915112235447568,48143783260583488,30747784277109968,44468470415684224,42675466945748416,50153828398521264⟩,⟨22088119585639600,37160935382463360,31490473921743380,43099437531508864,27887001535909628,40364029227580848,36424491951413200,45437667456026144⟩,⟨12947309519961600,28507179803770076,28171995544487284,35500607583763892,25856792737026796,33516835824851088,31594981435758996,37954984767261208⟩,⟨12947307238233656,26896594457577752,28171993262759340,34742029669900300,23264916898001960,32723951890172908,31594979154031052,37296666351219880⟩,⟨10349808184295478,25095416255649500,26787928668169412,33107755118209648,21279250665584504,30867834933856952,30392866205090872,35805669007875260⟩,⟨8890548690991821,25095415627402128,23500303943147256,31505286717450244,20037267937190648,30211877637631456,27994024454647344,34441645332168108⟩,⟨8044001777004757,22079709284987968,23500301537329632,30015567786369956,18926539937956088,27838495225962956,27648351240252792,32993581542003816⟩,⟨8044001526632617,22079709034615828,21568263816916880,29023585223325068,18019661507504668,27358596147176232,26142302847078832,32072061312226456⟩,⟨2787606160957155,20694621056632520,19636224403449508,27846578894194676,13999524371985746,26018249791191704,23883928960352016,30637161103365104⟩,⟨2787605474382003,18676928550826344,19636223716874356,26921467842465140,13999523685410594,24664026522170812,23883928273776864,29876232851380028⟩,⟨2787605274173855,18676928350618196,19636223516666208,26921467642256992,13999523485202446,24664026321962664,23883928073568716,29876232651171880⟩,⟨2203986530815875,16709677113685666,19636221803483932,26019483323049188,13929788771535162,23343657590895788,23883926360386440,29134326561714928⟩,⟨2203986058017667,16709676640887458,16730848785241048,24467848482023724,13061210354979974,22852251156822756,21817935980492868,27895039326242684⟩,⟨2203985827712165,10042433454475132,10920103464046194,17088399102989860,8718320405889548,15614461045104530,15357188685607800,20504325566173272⟩,⟨2823769742,4922483282615238,5373614103964009,10296094562809504,6137864512853572,11110828168997756,11511475793047840,16484439449192022⟩]
private theorem credit : claim92 p_31_25_0_0_0 mn introIndices startCap (flat92 51349876635907640) qs92 = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg 51349876635907640 ≤ 93276531916679194 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 vx1 93276531916679194 := approve _ lg mn tickets _ success 51349876635907640 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_25_0_0_0 93276531916679194 ≤ 97055627961800263 := by decide +kernel
end p_31_25_0_0_0_v
namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316517244472,31177792635,3051114699,197535745],
vx0,
![665778477226,103322918157,6310093058,0],
![0,0,11226040041,0],
vx0,
![0,0,0,1087331152],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,569264999205,6435779693,2346722373],
![7026418536881,0,115948055345,0],
![0,8565220280,3121836660,0],
![33804119729130,586009681447,44151618942,0],
![23136688578751,140618303358,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905128878,113936999703,16762258284,558403306]
  | some i => match i.val with
    | 1 => ![339162328556,51041099034,8669967114,546763224]
    | 3 => ![767009209251,58285707578,12759173039,270022592]
    | 4 => ![649613274800,55817115410,11628541545,332517888]
    | 5 => ![1614577620965,113687461145,15386827398,568081266]
    | 7 => ![1614577620965,113674039074,15573434273,562667931]
    | 9 => ![1663965271540,115989532250,20114307798,545781206]
    | 10 => ![1614577620965,113687461145,15386827398,568081266]
    | 12 => ![1685629664540,116288571126,20447523800,538625784]
    | 13 => ![1614577620965,113674039074,16578821740,562667931]
    | 15 => ![1973718219038,120125440383,23945085866,458096196]
    | 16 => ![2687323386605,140972513547,35854342770,328463142]
    | 17 => ![1614577620965,113674039074,15954821718,562667931]
    | 18 => ![1766271995540,114364767771,17682525618,551470356]
    | 23 => ![2041618412540,120677607651,19487124402,449145961]
    | 24 => ![1768770328571,116003512491,16875198738,524909176]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt939,rt2,rt940,rt941,rt942,(149687868,1767712),(73919905,3721284),rt0,rt5,rt669,rt13,rt0,rt5,rt898,rt0,(194152371,1334012),rt2,rt1,rt512,rt513,rt1195,rt1196,rt137,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,(52986766,5244757),(52986766,5244757),rt362,rt362,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt471,rt471,rt137,rt87],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,(209889050,1221958),rt2,rt944,rt945,(131445639,2032604),(200802942,1278895),(99161917,2742234),rt2,rt3,(173197757,1507675),rt0,rt1,rt1,rt1,rt5,rt2,rt0,rt0,rt946,rt947,(171609521,1520837),(105995485,2554615),(128537669,2078892),(135058608,1978163)] [rt90,rt90,rt90,rt90,rt90,rt90,(71080598,3876374),(71080598,3876374),rt363,rt363,rt230,rt73,rt73,rt73,rt230,rt73,rt73,rt73,rt230,rt73,rt949,(98671138,2756470),(98671138,2756470),(128537669,2078892),(135058608,1978163)],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt0,rt1074,rt293,rt186,(186670049,1396022),(92182711,2958890),rt2,rt1,rt514,rt3,rt2,rt2,rt0,rt1,rt0,rt3,rt0,rt515,rt950,(169460122,1541778),(104667898,2586289),(128188182,2085606),(134819513,1981765)] [rt9,rt9,rt9,rt9,rt9,rt9,(66077804,4178604),(66077804,4178604),rt364,rt364,rt231,rt37,rt37,rt37,rt231,rt37,rt37,rt37,rt231,rt37,rt952,(97435288,2792318),(97435288,2792318),(128188182,2085606),(134819513,1981765)],
quote90 11937 113686667017 5125752951 130396771 2048409 0 0 0 0 0 0 [rt7,rt3,rt3,rt8,rt3,rt329,rt0,(113814405,2368070),rt8,rt3,(185433339,1406271),rt0,rt7,rt1,rt0,rt8,rt6,rt7,rt6,rt192,rt128,(176192680,1482854),rt936,rt320,rt321] [rt4,rt4,rt4,rt4,rt4,rt4,rt1197,rt1197,rt63,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,(101187101,2683491),rt472,rt320,rt321],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt1,rt64,rt0,(114966300,2340588),rt1,rt1,rt0,rt5,rt2,rt5,rt0,rt0,rt0,rt0,rt2,rt953,rt128,(176192680,1482854),rt936,rt320,rt321] [rt4,rt4,rt4,rt4,rt4,rt4,rt822,rt822,rt63,rt63,rt26,rt74,rt74,rt74,rt26,rt74,rt74,rt74,rt26,rt74,rt129,rt472,rt472,rt320,rt321],
quote90 11937 115988721458 4928640329 170460163 1530363 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt0,(203174763,1259898),rt2,(142996382,1858554),rt0,rt5,rt2,rt5,rt0,rt5,rt5,rt0,rt5,rt0,rt1,(95768319,2840671),(50447247,5515486),(177096915,1475360),(109384802,2473752),(129429903,2062978),(135669017,1968965)] [rt823,rt823,rt823,rt823,rt823,rt823,(83755491,3270717),(83755491,3270717),(141677954,1878420),(141677954,1878420),(111911563,2413468),rt473,rt473,rt473,(111911563,2413468),rt473,rt473,rt473,(111911563,2413468),rt473,rt473,(101826251,2664951),(101826251,2664951),(129429903,2062978),(135669017,1968965)],
quote90 11937 113686667017 5477772869 130396771 2048409 0 0 0 0 0 0 [rt6,rt1,rt2,rt3,rt1,rt2,rt0,(113814405,2368070),rt0,rt7,rt0,rt3,rt2,rt0,rt1,rt1,rt2,rt0,rt2,rt192,rt128,rt0,rt936,rt320,rt321] [rt4,rt4,rt4,rt4,rt4,rt4,rt1197,rt1197,rt63,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,(101187101,2683491),rt472,rt320,rt321],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt0,rt0,rt2,(145053272,1827560),rt2,rt0,rt956,rt0,rt5,rt3,rt1,rt2,rt1,rt0,rt1,rt957,rt958,(177493570,1472073),(109629798,2467907),(129494398,2062006),(135713140,1968300)] [rt91,rt91,rt91,rt91,rt91,rt91,(84671691,3233326),(84671691,3233326),rt366,rt366,rt234,rt53,rt53,rt53,rt234,rt53,rt53,rt53,rt234,rt53,rt53,(102054318,2658336),(102054318,2658336),(129494398,2062006),(135713140,1968300)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt3,rt6,rt6,rt7,rt7,rt85,rt2,rt7,rt8,rt1,rt14,rt14,rt2,rt7,rt2,rt6,rt3,rt2,rt0,rt960,rt128,rt0,rt936,rt320,rt321] [rt4,rt4,rt4,rt4,rt4,rt4,rt822,rt822,rt7,rt63,rt26,rt112,rt112,rt112,rt26,rt112,rt112,rt112,rt26,rt112,rt129,rt472,rt472,rt320,rt321],
quote90 11937 120124609846 4519564680 202924386 1261313 0 0 0 0 0 0 [rt6,rt6,rt6,rt3,rt1,rt1,rt0,rt2,rt2,rt2,rt2,rt1,rt3,rt2,rt3,rt0,rt8,rt8,rt6,(104781915,2583569),(56352255,4924886),(182768179,1428359),(112887687,2390180),(130352034,2049083),rt87] [rt824,rt824,rt824,rt824,rt824,rt824,(96855089,2809147),(96855089,2809147),(158261801,1669739),rt2,(125011161,2146644),rt574,rt574,rt574,(125011161,2146644),rt574,rt574,rt574,(125011161,2146644),rt574,(92410088,2951010),(103609938,2613213),(105087085,2576288),(130352034,2049083),rt87],
quote90 11937 140971669186 641976327 250671290 991514 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt2,rt0,rt2,rt1,rt2,rt2,rt1,rt2,rt0,rt2,rt1,rt1,rt0,rt0,rt2,(132803696,2012140),(69956135,3937795),(195833563,1320079),(120957587,2224521),(132476428,2017072),(137753249,1937559)] [rt825,rt825,rt825,rt825,rt825,rt825,(127033772,2107785),(127033772,2107785),(196467451,1314825),rt3,(155189844,1704842),rt474,rt474,rt474,(155189844,1704842),rt474,rt474,rt474,(155189844,1704842),rt474,rt474,(109995677,2459178),(112599351,2397059),(132476428,2017072),(137753249,1937559)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt3,rt2,rt6,rt6,rt2,rt0,(117320543,2294396),rt6,rt0,rt6,rt2,rt0,rt1,rt0,rt6,rt0,rt1,rt2,rt966,rt128,rt2,rt936,rt320,rt321] [rt4,rt4,rt4,rt4,rt4,rt4,rt822,rt822,rt63,rt63,rt26,rt75,rt75,rt75,rt26,rt75,rt75,rt75,rt26,rt75,rt129,rt472,rt472,rt320,rt321],
quote90 11937 114363951941 5376762919 149851841 1765838 0 0 0 0 0 0 [rt1,rt2,rt1,(267917002,930879),rt0,rt0,rt5,(127985382,2089503),rt1,rt5,(197266836,1308200),rt1,rt2,rt13,rt5,rt5,rt1,rt0,rt3,(90046479,3032925),(52397583,5304625),(178970049,1459836),(110541753,2446149),(129734469,2058388),(135877381,1965825)] [rt826,rt826,rt826,rt826,rt826,rt826,(88082092,3101005),(88082092,3101005),(147155351,1796650),(147155351,1796650),(116238164,2315191),rt575,rt575,rt575,(116238164,2315191),rt575,rt575,rt575,(116238164,2315191),rt575,(85924960,3182181),(101553013,2672877),(102903256,2633711),(129734469,2058388),(135877381,1965825)],
quote90 11937 120676782973 2420069099 165145050 1591086 0 0 0 0 0 0 [rt5,rt0,rt1,rt0,rt0,rt3,rt2,(139124880,1916891),rt2,rt1,(206568891,1240719),rt1,rt0,rt0,rt0,rt5,rt0,rt0,rt2,(94292594,2885767),(57646675,4810621),(184011361,1418056),(113655545,2371860),(130554172,2046037),(136438168,1957375)] [rt827,rt827,rt827,rt827,rt827,rt827,(99726615,2725855),(99726615,2725855),(161897099,1628199),(161897099,1628199),(127882687,2091476),rt576,rt576,rt576,(127882687,2091476),rt576,rt576,rt576,(127882687,2091476),rt576,(94532763,2877444),(103807099,2607494),(105801883,2559234),(130554172,2046037),(136438168,1957375)],
quote90 11937 116002660160 1466887585 143010086 1858347 0 0 0 0 0 0 [rt5,rt1,rt1,rt5,(231167060,1101725),rt0,rt0,(123001882,2185246),rt0,rt0,rt6,rt2,rt0,rt0,rt1,rt5,rt0,rt0,rt0,(88146886,3098760),(52445211,5299476),(179015792,1459457),(110570006,2445475),(129741907,2058276),(135882469,1965748)] [rt8,rt8,rt8,rt8,rt8,rt8,(88169422,3097979),(88169422,3097979),rt2,(147289111,1795122),(116343822,2313161),rt577,rt577,rt577,(116343822,2313161),rt577,rt577,rt577,(116343822,2313161),rt577,(86003064,3178993),(102138137,2655905),(102929557,2632948),(129741907,2058276),(135882469,1965748)],
quote90 11937 113936205460 2728138157 142052965 1872770 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt3,rt1043,rt3,(122304719,2198640),rt0,rt1,(192523190,1347514),rt3,rt0,rt0,rt0,rt0,rt0,rt0,rt2,(87881144,3107970),(52257145,5319809),(178835170,1460954),(110458444,2448137),(129712538,2058719),(135862377,1966051)] [rt30,rt30,rt30,rt30,rt30,rt30,(87669686,3115298),(87669686,3115298),(146760939,1801828),(146760939,1801828),(115926618,2321177),rt207,rt207,rt207,(115926618,2321177),rt207,rt207,rt207,(115926618,2321177),rt207,(85694661,3191579),(101400280,2677307),(102825704,2635961),(129712538,2058719),(135862377,1966051)]]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20219137040511040,38690132751448368,34046128711251880,46274799736387800,28878800752914276,42599486891488536,40806483421552720,48284844874325568⟩,⟨20219136072850772,35291951869674524,29621490408954548,41230454018720032,26018018023120796,38495045714792000,34555508438624376,43568683943237296⟩,⟨11084280116307036,26637504962819168,26303012159250860,33631624198527464,23869271629382596,31647852439614660,29725998050522564,36086001382024808⟩,⟨11084277317499840,25027606960601068,26303009360443664,32873045767584620,21395901803819220,30842698293783444,29725995251715368,35427682448904220⟩,⟨8480813925921997,23226421997276020,24919475680848820,31238829425141972,19410256407211024,28989297855988916,28523871946717376,33935807220456820⟩,⟨6984561665524706,23226421399192500,21631742731779936,29636347341485264,18168273708981020,28334425001233472,26125079432897060,32570350498571260⟩,⟨6179337457150044,20203830125031460,21631739704018956,28146698164384504,17057562026558790,25962616066006444,25779435120434764,31122876347651020⟩,⟨6179337109958708,20203829777840124,19700189075969008,27153839312274036,16151042965250058,25482716890400528,24273449673130604,30200843119172440⟩,⟨916375678674582,18206744890639148,16397772833222570,25281278126614660,12128293889703174,24142518260934464,22015205030448016,28765561616840664⟩,⟨916370870340878,16258529466872820,16397768024888866,24280314975363536,12128289081369470,22788798030490192,22015200222114312,28004953249476800⟩,⟨916370007203042,16258528603734984,16397767161751030,24280314112225700,12128288218231634,22788797167352356,22015199358976476,28004952386338964⟩,⟨332695228509452,14359010503032388,16397754411095246,23304366977225436,12058497469228740,21468911880138768,22015186608320692,27263351165628776⟩,⟨332690789426487,14359006063949424,13720240108247986,21813469792443628,11189915086388792,20942248079788664,19864215914860100,25965448545394720⟩,⟨332690484569773,8366517164649528,7961014388072832,14546501304171486,6847025062747154,13616205941926150,13182785197513984,18334759998480896⟩,⟨971064490,4710238885446699,4453630175351041,9163868089733250,5109869059547583,9867309493043520,9563498263834134,14320938697330072⟩]
private theorem credit : claim92 p_31_25_25_0_0 mn introIndices startCap (flat92 49480892209502832) qs92 = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg 49480892209502832 ≤ 88911408704420160 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 vx1 88911408704420160 := approve _ lg mn tickets _ success 49480892209502832 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_25_25_0_0 88911408704420160 ≤ 92508693489685861 := by decide +kernel
end p_31_25_25_0_0_v
namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316279999311,31192982732,3048847195,197757833],
vx0,
![666015722386,7538393150,6312360562,0],
![0,0,1804392587,0],
![0,0,9421647455,0],
![0,95836890183,0,1087109063],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,678597230498,9189579370,2030190103],
![11031341591428,0,128570569691,0],
![0,487549763097,38879205973,0],
![31297819838112,0,0,0],
![22909134300221,138243655422,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229542,114029897424,17927271939,480100274]
  | some i => match i.val with
    | 1 => ![339162358799,51041099034,8669967113,546763225]
    | 3 => ![767009209253,58285707578,12759173038,270022592]
    | 4 => ![649613274802,55817115410,11628541544,332517889]
    | 5 => ![1614577610011,113673906740,15386827397,567558639]
    | 7 => ![1614577610011,113673906740,15573434266,562667710]
    | 9 => ![1663988387761,115922285659,20114664989,545773552]
    | 10 => ![1614577610011,113673906740,15386827397,567558639]
    | 12 => ![1685629664542,116221015853,20447523799,538645247]
    | 13 => ![1614577610011,113673906740,16578821739,562667710]
    | 15 => ![1832263029043,116069464140,20278668164,494740737]
    | 16 => ![2507050793893,122012919513,23892032438,354350216]
    | 17 => ![1614577610011,113673906740,15954821717,562667710]
    | 18 => ![1731983010542,114603546908,18341656289,524766827]
    | 23 => ![1822281943519,114384725760,17870822164,497728322]
    | 24 => ![1683267571447,113606151600,16041437825,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478317,1463912),rt939,rt0,rt940,rt941,rt942,rt2,(73905908,3722049),rt0,rt1,rt669,rt1,rt2,rt2,rt1,rt0,rt0,rt0,rt2,rt512,rt513,(237102148,1068188),rt1189,rt108,rt109] [rt12,rt12,rt12,rt12,rt12,rt12,(52976733,5245740),(52976733,5245740),rt362,rt362,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt470,rt470,rt108,rt109],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,(209889050,1221958),rt0,rt944,rt945,(131445639,2032604),(200774598,1279130),(99147921,2742640),rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt1,rt2,rt0,rt2,rt946,rt947,(244935586,1023924),(151285699,1749454),rt612,rt613] [rt90,rt90,rt90,rt90,rt90,rt90,(71070565,3876922),(71070565,3876922),rt363,rt363,rt230,rt73,rt73,rt73,rt230,rt73,rt73,rt73,rt230,rt73,rt949,rt1190,rt1190,rt612,rt613],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt328,rt0,rt0,rt1074,rt2,rt186,(186641705,1396257),(92168714,2959375),rt1,rt1,rt514,rt1,rt3,rt1,rt1,rt2,rt0,rt1,rt2,rt515,rt950,rt1,(149958112,1764624),rt614,rt615] [rt9,rt9,rt9,rt9,rt9,rt9,(66067771,4179229),(66067771,4179229),rt364,rt364,rt231,rt37,rt37,rt37,rt231,rt37,rt37,rt37,rt231,rt37,rt952,rt1191,rt1191,rt614,rt615],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt8,rt2,rt3,rt6,rt0,rt329,rt1,rt7,rt3,rt2,rt2,rt0,rt6,rt0,rt7,rt7,rt2,rt7,rt6,rt192,rt128,rt0,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt1198,rt1198,rt3,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,rt139,rt139,rt61,rt62],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt3,rt2,rt2,rt0,rt64,rt0,(114952303,2340922),rt0,rt0,rt0,rt5,rt0,rt5,rt0,rt0,rt3,rt3,rt1,rt953,rt128,rt1,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt828,rt828,rt63,rt63,rt26,rt74,rt74,rt74,rt26,rt74,rt74,rt74,rt26,rt74,rt129,rt139,rt139,rt61,rt62],
quote90 11937 115921486830 4931092167 170463191 1530337 0 0 0 0 0 0 [rt1,rt0,rt2,rt1,rt1,rt1,rt0,(142984591,1858732),rt0,rt5,rt2,rt1,rt0,rt1,rt1,rt0,rt5,rt1,rt5,(95769160,2840646),(50447690,5515438),(250423406,992914),(154675279,1710722),rt616,rt617] [rt829,rt829,rt829,rt829,rt829,rt829,(83746440,3271086),(83746440,3271086),(141679197,1878402),(141679197,1878402),(111912545,2413445),rt475,rt475,rt475,(111912545,2413445),rt475,rt475,rt475,(111912545,2413445),rt475,rt475,(109686006,2466566),(109686006,2466566),rt616,rt617],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt2,rt0,rt0,rt3,rt0,(113800408,2368404),rt2,rt6,rt0,rt6,rt0,rt0,rt5,rt3,rt2,rt1,rt1,rt192,rt128,rt1,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt1198,rt1198,rt63,rt63,rt26,rt15,rt15,rt15,rt26,rt15,rt15,rt15,rt26,rt15,rt129,rt139,rt139,rt61,rt62],
quote90 11937 116220227920 4734407419 173284029 1506960 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,rt0,rt0,(145039275,1827771),rt2,rt2,rt956,rt0,rt5,rt1,rt2,rt2,rt0,rt1,rt1,rt957,rt958,rt0,(154920012,1707925),rt619,rt620] [rt91,rt91,rt91,rt91,rt91,rt91,(84661658,3233736),(84661658,3233736),rt366,rt366,rt234,rt53,rt53,rt53,rt234,rt53,rt53,rt53,rt234,rt53,rt53,rt1192,rt1192,rt619,rt620],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt7,rt3,rt2,rt85,rt7,rt6,rt7,rt1,rt0,rt6,rt0,rt6,rt0,rt8,rt6,rt0,rt0,rt960,rt128,rt2,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt828,rt828,rt7,rt7,rt26,rt578,rt578,rt578,rt26,rt578,rt578,rt578,rt26,rt578,rt129,rt139,rt139,rt61,rt62],
quote90 11937 116068679739 4675865668 171853048 1518819 0 0 0 0 0 0 [rt6,rt3,rt3,rt8,rt1,rt2,rt1,rt14,rt1,rt2,rt0,rt0,rt3,rt0,rt3,rt2,rt3,rt3,rt3,(96155050,2829453),(53655608,5179248),rt5,(156578235,1688977),rt621,rt622] [rt140,rt140,rt140,rt140,rt140,rt140,(90862847,3004632),(90862847,3004632),rt962,rt962,rt325,rt579,rt579,rt579,rt325,rt579,rt579,rt579,rt325,rt579,(87987952,3104268),rt1193,rt1193,rt621,rt622],
quote90 11937 122012074218 1772827736 202474779 1265039 0 0 0 0 0 0 [rt0,rt3,rt2,rt2,rt2,rt0,rt1,(166301673,1577869),rt0,rt0,(229274602,1112418),rt0,rt2,rt1,rt0,rt13,rt1,rt0,rt0,(104657083,2586547),(66519490,4151095),rt5,(164209164,1601780),(136401142,1957933),(139974830,1904083)] [rt830,rt830,rt830,rt830,rt830,rt830,(119207325,2258147),(119207325,2258147),(186815849,1394814),rt2,(147566033,1791958),rt580,rt580,rt580,(147566033,1791958),rt580,rt580,rt580,(147566033,1791958),rt580,(109082981,2480953),(116446839,2311182),(116446839,2311182),(136401142,1957933),(139974830,1904083)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt1,rt8,rt3,rt141,rt2,(117306546,2294665),rt6,rt5,rt3,rt0,rt2,rt0,rt0,rt6,rt1,rt0,rt2,rt966,rt128,rt2,rt359,rt61,rt62] [rt4,rt4,rt4,rt4,rt4,rt4,rt828,rt828,rt63,rt63,rt26,rt75,rt75,rt75,rt26,rt75,rt75,rt75,rt26,rt75,rt129,rt139,rt139,rt61,rt62],
quote90 11937 114602764968 5368834367 155437693 1702010 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt1,rt2,rt5,(132040092,2023647),rt1,rt5,rt3,rt1,rt2,rt1,rt5,rt5,rt1,rt0,rt1,(91597375,2979176),(51743908,5375297),rt5,(155444203,1701935),(134093774,1992701),(138396281,1927870)] [rt831,rt831,rt831,rt831,rt831,rt831,(86621956,3153736),(86621956,3153736),(145319547,1823548),(145319547,1823548),(114788061,2344840),rt581,rt581,rt581,(114788061,2344840),rt581,rt581,rt581,(114788061,2344840),rt581,(84853022,3225926),(110231279,2453557),(110231279,2453557),(134093774,1992701),(138396281,1927870)],
quote90 11937 114383918084 2766912370 151447573 1747604 0 0 0 0 0 0 [rt5,rt2,rt5,rt1,rt0,rt2,rt0,rt3,rt2,rt0,(198237436,1300156),rt2,rt0,rt0,rt2,rt1,rt0,rt2,rt0,(90489530,3017571),(53465335,5197885),rt5,(156465363,1690267),(134362593,1988650),(138580189,1925098)] [rt832,rt832,rt832,rt832,rt832,rt832,(90440747,3019261),(90440747,3019261),rt2,rt3,(118606852,2269684),rt582,rt582,rt582,(118606852,2269684),rt582,rt582,rt582,(118606852,2269684),rt582,(87675929,3115082),(110955421,2436280),(110955421,2436280),(134362593,1988650),(138580189,1925098)],
quote90 11937 113605302677 1623078265 135944316 1964816 0 0 0 0 0 0 [rt5,rt1,rt1,rt970,rt421,rt282,rt1,(117841212,2284393),rt1,rt0,rt2,rt0,rt0,rt0,rt3,rt5,rt3,rt5,rt2,(86185096,3171564),(50815221,5475702),rt1,(154893300,1708230),rt626,rt627] [rt21,rt21,rt21,rt21,rt21,rt21,(84470181,3241550),(84470181,3241550),rt900,rt900,rt326,rt113,rt113,rt113,rt326,rt113,rt113,rt113,rt326,rt113,(83330100,3288077),rt1194,rt1194,rt626,rt627],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt0,rt0,rt0,(129482164,2062190),rt2,rt0,(198528414,1297745),rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt3,(90622353,3012967),(54587629,5087963),rt1,(157131115,1682659),(134537852,1986010),(138700090,1923292)] [rt20,rt20,rt20,rt20,rt20,rt20,(92814580,2936991),(92814580,2936991),rt2,rt2,(121096536,2221852),rt583,rt583,rt583,(121096536,2221852),rt583,rt583,rt583,(121096536,2221852),rt583,(89516340,3051299),(111427530,2425016),(111427530,2425016),(134537852,1986010),(138700090,1923292)]]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22090666606904200,40561662317841536,35917658277645052,48146329302780976,30750330319307448,44471016457881704,42678012987945896,50156374440718744⟩,⟨22090665639567848,37163481436391608,31493019975671628,43101983585437112,27889547589837876,40366575281509096,36427038005341456,45440213509954384⟩,⟨20095010753176396,27684808734631312,28174541726053432,35503153765329964,25740801196185164,33519382006417232,31597527617325140,37957530948827392⟩,⟨12957742336350530,26899196045500204,28174539705178184,34744576112319072,23267889594501736,32714228638517964,31597525596449892,37299212793638752⟩,⟨10352355356070424,25097963427424444,26791192990462340,33110397888190352,21281797837359448,30860921879494336,30395413376865792,35807356159092244⟩,⟨8856423620535938,25097963180557764,23503425216717280,31507910749170488,20039815490346288,30206039990346992,27996637203304600,34441914703222404⟩,⟨8052990638943027,22075432352518804,23503423051193592,30018284594423452,18929593882889076,27834218293493788,27651003346504960,32994441952562660⟩,⟨8052990291781031,22075432005356808,21572118652500272,29025427717023376,18023209932064908,27354319117917212,26145101136066756,32072414820434224⟩,⟨2787959874611340,20690516694612068,19640812862988604,27847627154902660,13999878085639932,26014145429171260,23886919554167348,30637157810121344⟩,⟨2787959381991480,18673326701147056,19640812370368744,26922915192771360,13999877593020072,24660424672491532,23886919061547488,29876567091478504⟩,⟨2787959204423936,18673326523579512,19640812192801200,26922915015203816,13999877415452528,24660424494923988,23886918883979944,29876566913910960⟩,⟨2204320954646413,16706565208164676,19640810640710384,26021319780339344,13930123195365700,23340545685374800,23886917331889128,29134989891447728⟩,⟨2204317257078953,16706561510597216,16734725328798930,24468856987409440,13061541554041260,22849136026532516,21820579602967600,27895142640611916⟩,⟨1906691952,10769048311638972,10691124133280286,17089027169953648,8718651682122600,15612756989148092,15359203316948878,20504579459809124⟩,⟨1788039226,4922482246884722,5373613068233493,10296093527078988,6137863477123056,11110827133267240,11511474757317324,16484438413461506⟩]
private theorem credit : claim92 p_31_25_8_0_0 mn introIndices startCap (flat92 51352422327054248) qs92 = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg 51352422327054248 ≤ 91111137487180257 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 vx1 91111137487180257 := approve _ lg mn tickets _ success 51352422327054248 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_25_8_0_0 91111137487180257 ≤ 94890233532301326 := by decide +kernel
end p_31_25_8_0_0_v
namespace p_31_27_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![733228679113,0,18180797973,0],
vx0,
![0,91019527762,0,0],
vx19,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,179287284992,5045426331,124368312],
![7026418536881,389968432591,115980305026,2276038779],
![0,6883759236,48631559281,0],
![33804119729130,718538440927,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187244,105684848617,17927269224,480101138]
  | some i => match i.val with
    | 1 => ![339162325804,51041128462,8669967115,546763224]
    | 3 => ![738978235258,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541546,332517888]
    | 5 => vx14
    | 7 => ![1347123775873,103893628685,15573434493,562668973]
    | 9 => ![1374234340873,104752391415,18043814994,551361150]
    | 10 => vx14
    | 12 => ![1391829816873,104878185519,18314448360,544395832]
    | 13 => ![1347123775873,103893624761,16578821642,562668973]
    | 15 => ![1514378054184,106040377212,19926149247,498376424]
    | 16 => ![2055777326747,116383678813,23481045174,360543014]
    | 17 => ![1347123775873,103893618040,15954821747,562668973]
    | 18 => ![1427731245873,104710965792,17954719172,530184312]
    | 23 => ![1522839418873,105145484416,17393840944,495574293]
    | 24 => ![1342911486873,103894683752,15338711997,570186410]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),rt294,rt914,rt298,rt244,rt245,rt375,rt330,rt1,rt5,rt669,rt1,rt0,rt5,rt898,rt1,rt0,rt1,rt1,rt512,rt513,rt1195,rt1196,rt137,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt670,rt670,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt27,rt111,rt27,rt27,rt471,rt471,rt137,rt87],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt1,rt1,rt522,rt331,rt332,rt333,rt334,rt1,rt2,rt2,rt2,rt2,rt5,rt1,rt1,(224196355,1141113),rt0,rt0,(80183134,3417974),(44199318,6314418),(171096304,1525090),(105678494,2562178),rt775,rt776] [rt29,rt29,rt29,rt29,rt29,rt29,rt143,rt143,(148775632,1778136),(148775632,1778136),rt340,rt114,rt114,rt114,rt340,rt114,rt114,rt114,rt340,rt114,(72480912,3799885),(98376052,2765030),(98376052,2765030),rt775,rt776],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,(191653009,1354725),rt0,rt0,rt2,rt246,(178611738,1462806),rt336,rt1,rt0,rt514,rt2,rt2,rt2,rt1,rt1,rt3,rt0,rt1,rt515,(41515334,6732604),(168518564,1552537),(104086340,2600164),rt313,rt314] [rt9,rt9,rt9,rt9,rt9,rt9,rt144,rt144,rt671,rt671,rt341,rt37,rt37,rt37,rt341,rt37,rt37,rt37,rt341,rt37,(68079543,4053932),(96893916,2808021),(96893916,2808021),rt313,rt314],
quote90 11937 103892927116 5473535719 130396745 2048409 0 0 0 0 0 0 [rt6,rt2,rt6,rt3,rt14,rt290,rt0,rt158,rt7,rt1,rt0,rt0,rt2,rt1,rt2,rt3,rt8,rt6,rt3,rt192,rt189,(174135878,1499900),rt937,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt247,rt2,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt190,rt322,rt322,rt35,rt36],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt1,rt64,rt2,rt338,rt0,rt0,rt3,rt5,rt2,rt0,rt1,rt1,rt0,rt0,rt0,(85083919,3216503),rt189,(174135878,1499900),rt937,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt247,rt247,rt40,rt115,rt115,rt115,rt40,rt115,rt115,rt115,rt40,rt115,rt190,rt322,rt322,rt35,rt36],
quote90 11937 104751596542 5338423367 152913615 1730852 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt3,(182260696,1432565),rt0,(126236170,2123109),rt0,rt1,rt2,rt5,rt1,rt5,rt1,rt5,rt1,rt0,rt5,(90896579,3003463),(47880992,5816987),(174632243,1495786),(107862485,2510072),(129029154,2069449),(135394851,1973096)] [rt147,rt147,rt147,rt147,rt147,rt147,rt672,rt672,rt673,rt673,rt343,rt96,rt96,rt96,rt343,rt96,rt96,rt96,rt343,rt96,rt96,(100409127,2706057),(100409127,2706057),(129029154,2069449),(135394851,1973096)],
quote90 11937 103892927116 5796425388 130396745 2048409 0 0 0 0 0 0 [rt6,rt0,rt2,rt0,rt0,rt3,rt1,rt158,rt1,rt3,rt0,rt3,rt0,rt1,rt2,rt1,rt2,rt1,rt0,rt192,rt189,rt2,rt937,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt247,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt190,rt322,rt322,rt35,rt36],
quote90 11937 104877388752 5165478642 155207119 1704644 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt1,(184994366,1409909),rt0,(127906746,2091013),rt3,rt2,(200524185,1281205),rt0,rt1,rt2,rt3,rt3,rt2,rt5,rt0,(91533363,2981394),(48216426,5777141),(174954400,1493116),(108061467,2505325),(129081536,2068443),(135430687,1972556)] [rt148,rt148,rt148,rt148,rt148,rt148,rt674,rt674,rt1030,rt1030,rt344,rt97,rt97,rt97,rt344,rt97,rt97,rt97,rt344,rt97,rt97,(100594359,2700684),(100594359,2700684),(129081536,2068443),(135430687,1972556)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt2,rt3,rt2,rt85,rt7,rt523,rt8,rt0,rt3,rt8,rt3,rt6,rt2,rt7,rt7,rt3,rt0,(87449536,3122928),rt189,(174135878,1499900),rt937,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt6,rt3,rt40,rt116,rt116,rt116,rt40,rt116,rt116,rt116,rt40,rt116,rt190,rt322,rt322,rt35,rt36],
quote90 11937 106039565304 5062351739 168865600 1548572 0 0 0 0 0 0 [rt6,rt6,rt6,rt6,rt2,rt2,rt2,rt8,rt1,rt1,rt0,rt1,rt2,rt3,rt8,rt1,rt3,rt7,rt6,(95325601,2853512),(50552637,5504092),(177198134,1474521),(109447320,2472261),(129446361,2062730),rt87] [rt248,rt248,rt248,rt248,rt248,rt248,rt1032,rt1032,rt2,rt2,rt675,rt201,rt201,rt201,rt675,rt201,rt201,rt201,rt675,rt201,(82899498,3305650),(101884449,2663263),(101884449,2663263),(129446361,2062730),rt87],
quote90 11937 116382860618 2108584072 198991836 1293904 0 0 0 0 0 0 [rt1,rt2,rt5,rt1,rt1,rt2,rt3,(159799318,1652170),rt0,rt2,(227156127,1124389),rt0,rt0,rt1,rt2,rt1,rt0,rt2,rt3,(103690061,2610889),(60873654,4548659),(187110603,1392371),(115569807,2328032),(131058100,2038443),(136782922,1952180)] [rt249,rt249,rt249,rt249,rt249,rt249,rt1033,rt1033,rt1,rt0,rt676,rt202,rt202,rt202,rt676,rt202,rt202,rt202,rt676,rt202,(99824573,2723013),(105491329,2566643),(107583869,2516719),(131058100,2038443),(136782922,1952180)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt0,rt8,rt6,rt141,rt0,rt339,rt6,rt2,rt2,rt1,rt1,rt1,rt1,rt6,rt2,rt3,rt1,(85981301,3179881),rt189,rt3,rt937,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt16,rt16,rt3,rt6,rt40,rt117,rt117,rt117,rt40,rt117,rt117,rt117,rt40,rt117,rt190,rt322,rt322,rt35,rt36],
quote90 11937 104710184171 5697266398 152158565 1739480 0 0 0 0 0 0 [rt0,rt0,rt3,rt5,rt1,rt0,rt5,(125686195,2133675),rt13,rt5,(198669911,1296572),rt5,rt0,rt5,rt5,rt13,rt0,rt0,rt2,(90686942,3010729),(48900834,5695841),(175611715,1487669),(108467461,2495638),(129188414,2066616),(135503806,1971454)] [rt250,rt250,rt250,rt250,rt250,rt250,rt1034,rt1034,rt1035,rt1035,rt677,rt203,rt203,rt203,rt677,rt203,rt203,rt203,rt677,rt203,(80190764,3417612),(100972299,2689722),(100972299,2689722),(129188414,2066616),(135503806,1971454)],
quote90 11937 105144693629 3276149877 147405361 1793793 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt1,rt2,rt0,(122223984,2200191),rt0,rt0,(195778786,1320533),rt0,rt2,rt1,rt0,rt1,rt0,rt2,rt1,(89367228,3056466),(50713937,5486653),(177353049,1473237),(109543004,2469978),(129471550,2062350),(135697509,1968535)] [rt251,rt251,rt251,rt251,rt251,rt251,rt1036,rt1036,rt2,(170703947,1528342),rt678,rt204,rt204,rt204,rt678,rt204,rt204,rt204,rt678,rt204,(83164008,3294855),(101601742,2671464),(101973522,2660680),(129471550,2062350),(135697509,1968535)],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [rt1,(247398526,1010007),rt5,rt1,rt1,rt526,rt911,rt912,rt5,rt1,rt0,rt0,rt0,rt0,rt0,rt13,rt2,rt2,rt1,(84531631,3239042),(47283868,5894592),(174058755,1500539),(107508267,2518523),rt778,rt779] [rt44,rt44,rt44,rt44,rt44,rt44,rt296,rt296,rt1037,rt1037,rt679,rt205,rt205,rt205,rt679,rt205,rt205,rt205,rt679,rt205,(77539158,3543471),(100079386,2715622),(100079386,2715622),rt778,rt779],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt913,rt2,rt2,(198528414,1297745),rt0,rt3,rt0,rt3,rt0,rt1,rt2,rt1,(90622353,3012967),(51604243,5390397),(178208113,1466151),(110071139,2457377),rt780,rt781] [rt20,rt20,rt20,rt20,rt20,rt20,rt297,rt297,(173700732,1503506),(173700732,1503506),rt680,rt206,rt206,rt206,rt680,rt206,rt206,rt206,rt680,rt206,(84623990,3235273),(101942591,2661577),(102465162,2646419),rt780,rt781]]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905495863007040,37376491573944368,32732487533747880,44961158558883808,27565159575410280,41285845713984536,39492842244048728,46971203696821568⟩,⟨18905495563629608,33978311360453360,28307849899733380,39916813509498864,24704377513899632,37181405205570848,33241867929403212,42255043434016136⟩,⟨12210596775173230,26162131374840576,24989371406621396,32317983445897996,22643877907842796,30334211686985196,28412357297893104,34772360629395344⟩,⟨12210593385059238,24718021771778560,24989368016507404,31559404423648360,21157103667041004,29538191291661728,28412353907779112,34114041104967960⟩,⟨9814206265970096,23127052604645768,23827656536589396,30033078247374928,19413367324989832,27926686218793908,27319219272008560,32644993931261468⟩,⟨8953707825534619,23127052063395088,21024965941214856,28651872577578416,18322553027032364,27381272766844576,25202470795883760,31354802385024224⟩,⟨7503551207789283,20489408167390504,21024962340596760,27232511912345576,17288059440855220,25294988575275488,24881120667983440,29980831518500144⟩,⟨7503550964575983,20489407924177204,19334785705782524,26389623701012892,16472683511553090,24894523298071776,23548887599246064,29144644473519508⟩,⟨2534581325577717,19501649816378440,17644603982022556,25372578854316580,12901612814884536,23762137615000832,21531150227493492,27853862579045700⟩,⟨2534581170043833,17589867295683910,17644603826488672,24501820966693228,12901612659350652,22538416355228492,21531150071959608,27141444130379172⟩,⟨2534581033422285,17589867159062362,17644603689867124,24501820830071680,12901612522729104,22538416218606944,21531149935338060,27141443993757624⟩,⟨2199356143069927,15725875624674620,17644599961511012,23652828312928340,12827527770954088,21345284413618340,21531146206981948,26446832429597184⟩,⟨2199354443563599,15725873925168292,15070390958931170,22331667832046392,12040254099011896,20929030211227292,19709419177332224,25354727920362432⟩,⟨1697503934974578,10187841815850590,9921975770355318,15690388626845516,8103893654403753,14449007328227272,13953841846287290,18721336114067716⟩,⟨5464951866,4749441696407627,4781367024943469,9530803256399230,5582574238834670,10382493658876416,10363935798826272,15163855218868020⟩]
private theorem credit : claim92 p_31_27_24_0_0 mn introIndices startCap (flat92 48167257544824624) qs92 = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg 48167257544824624 ≤ 86426430633730047 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 vx1 86426430633730047 := approve _ lg mn tickets _ success 48167257544824624 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_27_24_0_0 86426430633730047 ≤ 90205526678851116 := by decide +kernel
end p_31_27_24_0_0_v
namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![356018980813,100238645344,168079013,1156857801],
vx0,
![1824768389510,0,23343657134,0],
vx0,
vx0,
![0,93749517951,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,42407970520,62126356,1880097716],
![11319351417995,608954959597,144379791744,0],
![0,2113939149,30962751827,0],
![30506618134902,475042756607,0,0],
![22856032845581,116451125915,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808796802,94560398452,17339097416,548643449]
  | some i => match i.val with
    | 1 => ![339162325880,51041126940,8669967149,546762909]
    | 3 => ![693581342800,59423138920,14009949349,259446018]
    | 4 => ![554279421711,53828834459,11911107674,328445965]
    | 5 => ![1021234710199,91976459540,15386820424,620541670]
    | 7 => ![1082221329199,91976459540,15573434321,586701418]
    | 9 => ![1073996110210,92932261430,16181770812,591265210]
    | 10 => ![1063100678980,91976459540,15386820424,597310906]
    | 12 => ![1077617222199,93000477330,16236326703,589255882]
    | 13 => ![1152087192199,92055208708,16578821716,558855074]
    | 15 => ![1325821650199,97214217564,17943802921,509773544]
    | 16 => ![1700417011510,104998779498,21798811081,435709919]
    | 17 => ![1132889092199,92083462434,15954821628,558587459]
    | 18 => ![1242637594373,93341878053,16509336341,546613644]
    | 23 => ![1209702605199,96002672634,18226440540,534442639]
    | 24 => ![1068327502199,92401275400,15757091441,594410566]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt302,rt695,rt386,rt303,rt304,(112678790,2395164),(55643818,4987424),rt2,rt5,rt1017,rt13,rt1,rt5,rt5,rt0,rt3,rt0,rt0,rt907,rt908,rt5,rt291,rt70,rt86] [rt23,rt23,rt23,rt23,rt23,rt23,rt1110,rt1110,(181786247,1436497),(181786247,1436497),rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt47,rt188,rt47,rt47,rt80,rt80,rt70,rt86],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt698,rt0,rt387,rt406,rt407,(179428568,1456036),(88606671,3082825),rt3,rt0,(194319273,1332629),rt0,rt0,rt2,rt0,rt1,rt2,rt2,rt2,(88701004,3079556),(59522961,4655510),rt5,(163315780,1611988),rt1111,rt1112] [rt31,rt31,rt31,rt31,rt31,rt31,rt1113,rt1113,(211786147,1211239),(211786147,1211239),(132045017,2023572),rt476,rt476,rt476,(132045017,2023572),rt476,rt476,rt476,(132045017,2023572),rt476,rt476,rt1114,rt1114,rt1111,rt1112],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt723,rt2,rt561,rt3,rt2,rt305,rt2,(75650858,3633099),rt1,rt1,(183500502,1422290),rt1,rt2,rt1,rt0,rt1,rt0,rt1,rt0,(83762553,3270428),(56867369,4879415),rt5,(161740468,1629989),rt1115,rt1116] [rt24,rt24,rt24,rt24,rt24,rt24,rt1117,rt1117,(199994902,1285591),(199994902,1285591),(126153883,2124689),rt477,rt477,rt477,(126153883,2124689),rt477,rt477,rt477,(126153883,2124689),rt477,rt477,rt1118,rt1118,rt1115,rt1116],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt3,rt6,rt6,rt6,rt7,rt555,rt0,rt1119,rt7,rt0,rt2,rt0,rt3,rt0,rt3,rt6,rt3,rt7,rt8,(91525969,2981651),(61042053,4535337),rt5,(164216914,1601691),rt1120,rt1121] [rt4,rt4,rt4,rt4,rt4,rt4,rt1122,rt1122,rt2,rt1,(135414951,1972793),rt478,rt478,rt478,(135414951,1972793),rt478,rt478,rt478,(135414951,1972793),rt478,rt478,rt1123,rt1123,rt1120,rt1121],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt3,rt0,rt2,rt0,rt64,rt0,(97169783,2800019),rt1,rt3,(201469913,1273367),rt1,rt2,rt5,rt3,rt1,rt1,rt0,rt2,(91965060,2966433),(62204675,4447220),rt5,(164906589,1593811),rt1124,rt1125] [rt4,rt4,rt4,rt4,rt4,rt4,rt1126,rt1126,(219579542,1167201),rt1,(137994100,1933930),rt479,rt479,rt479,(137994100,1933930),rt479,rt479,rt479,(137994100,1933930),rt479,rt479,rt1127,rt1127,rt1124,rt1125],
quote90 11937 92931478621 5769466349 130975129 2039694 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,(163452169,1610430),rt0,(100924947,2691095),rt1,rt5,rt1,rt0,rt2,rt13,rt1,rt0,rt1,rt1,rt1,(93396440,2916826),(62047876,4458265),(266837577,934674),(164813575,1594873),rt1128,rt1129] [rt265,rt265,rt265,rt265,rt265,rt265,rt1130,rt1130,rt2,rt2,(137646258,1939171),rt480,rt480,rt480,(137646258,1939171),rt480,rt480,rt480,(137646258,1939171),rt480,rt480,rt1131,rt1131,rt1128,rt1129],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt0,rt0,rt1,rt1,rt6,rt2,rt1119,rt2,rt6,rt0,rt3,rt2,rt1,rt1,rt0,rt0,rt0,rt2,(91525969,2981651),(61840168,4472897),rt1,(164690361,1596281),rt1132,rt1133] [rt4,rt4,rt4,rt4,rt4,rt4,rt1134,rt1134,rt2,rt1,(137185480,1946114),rt481,rt481,rt481,(137185480,1946114),rt481,rt481,rt481,rt3,rt481,rt481,rt1135,rt1135,rt1132,rt1133],
quote90 11937 92999692178 5616876489 131416704 2033040 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,rt2,rt0,(101261712,2681327),rt2,rt0,(204886884,1250224),rt0,rt13,rt0,rt0,rt3,rt2,rt1,rt2,(93524807,2912377),(62116904,4453403),(266903873,934441),(164854522,1594405),rt1136,rt1137] [rt266,rt266,rt266,rt266,rt266,rt266,rt1138,rt1138,rt0,rt3,(137799388,1936864),rt482,rt482,rt482,(137799388,1936864),rt482,rt482,rt482,(137799388,1936864),rt482,rt482,rt1139,rt1139,rt1136,rt1137],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt2,rt7,rt7,rt2,rt6,(103375878,2620002),rt6,rt0,rt7,rt3,rt1,rt3,rt1,rt6,rt6,rt0,rt0,(94330678,2884448),(63536571,4353395),rt3,(165696677,1584782),(134437330,1987524),rt1140] [rt14,rt14,rt14,rt14,rt14,rt14,rt1141,rt1141,rt2,rt3,rt3,rt483,rt483,rt483,rt3,rt483,rt483,rt483,(140948760,1889408),rt483,rt483,(117151791,2297638),(117501690,2290916),(134437330,1987524),rt1140],
quote90 11937 97213336589 5402482913 152066055 1740537 0 0 0 0 0 0 [rt6,rt6,rt6,rt7,rt3,rt0,rt0,rt7,rt1,rt1,rt0,rt1,rt3,rt0,rt7,rt2,rt0,rt6,rt6,(97542398,2789211),(66848576,4130599),rt1,(167661378,1562332),(134954536,1979731),(138877008,1920626)] [rt833,rt833,rt833,rt833,rt833,rt833,(71125795,3873905),(71125795,3873905),rt0,rt0,rt2,rt484,rt484,rt484,(148296073,1783616),rt484,rt484,rt484,(148296073,1783616),rt484,rt484,(118784237,2266276),(118894932,2264149),(134954536,1979731),(138877008,1920626)],
quote90 11937 104997967801 2787639827 184735611 1412054 0 0 0 0 0 0 [rt5,rt1,rt5,rt5,rt5,rt0,(274586072,907431),(135598031,1970034),rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt2,rt1,rt3,(106613004,2539882),(73989711,3717471),rt1,(171897540,1518450),(136069702,1962927),(139639931,1909130)] [rt834,rt834,rt834,rt834,rt834,rt834,rt14,rt14,rt5,rt5,(164137881,1602594),rt584,rt584,rt584,(164137881,1602594),rt584,rt584,rt584,(164137881,1602594),rt584,(92220793,2957570),(121247501,2218951),(121898953,2206436),(136069702,1962927),(139639931,1909130)],
quote90 11937 92082576887 6139569560 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt6,rt6,rt141,rt0,(99524026,2731731),rt3,rt0,rt6,rt2,rt2,rt3,rt0,rt3,rt0,rt1,rt1,(92862442,2935332),(63170585,4379177),rt2,(165479572,1587263),(134380178,1988385),(138484070,1926547)] [rt835,rt835,rt835,rt835,rt835,rt835,(62966585,4393547),(62966585,4393547),rt7,rt3,rt3,rt485,rt485,rt485,(140136863,1901642),rt485,rt485,rt485,(140136863,1901642),rt485,rt485,(117160729,2297467),(117347733,2293874),(134380178,1988385),(138484070,1926547)],
quote90 11937 93341047873 6074719826 139909558 1905067 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt0,rt2,(208467644,1229990),(102946956,2632444),rt5,rt1,rt0,rt1,rt0,rt0,rt1,rt5,rt1,rt0,rt1,(94167183,2890114),(65262790,4231793),rt5,(166720680,1573081),(134706898,1983462),(138707590,1923179)] [rt836,rt836,rt836,rt836,rt836,rt836,(67607906,4083306),(67607906,4083306),(224837418,1137491),(224837418,1137491),(144778184,1831705),rt486,rt486,rt486,(144778184,1831705),rt486,rt486,rt486,(144778184,1831705),rt486,rt486,(117558942,2289816),(118227848,2276965),(134706898,1983462),(138707590,1923179)],
quote90 11937 96001882035 3780073405 147524683 1792430 0 0 0 0 0 0 [rt5,rt0,rt5,rt5,rt1,rt2,(229931448,1108707),(113546365,2374465),rt1,rt3,(215145203,1192258),rt0,rt0,rt6,rt2,rt1,rt2,rt1,rt0,(98207428,2769921),(64634927,4276022),rt5,(166348228,1577337),(134608851,1984940),(138640513,1924189)] [rt837,rt837,rt837,rt837,rt837,rt837,(66215062,4170056),(66215062,4170056),(234484071,1082981),(234484071,1082981),(143385340,1852693),rt487,rt487,rt487,(143385340,1852693),rt487,rt487,rt487,(143385340,1852693),rt487,rt487,(117963729,2282039),(117963729,2282039),(134608851,1984940),(138640513,1924189)],
quote90 11937 92400483578 3004597343 130283827 2050110 0 0 0 0 0 0 [rt5,(254146583,979295),rt5,(238743756,1058912),(215850524,1188272),rt2,(199064585,1293301),(98303469,2767135),rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt5,rt2,rt2,rt3,(92397195,2951456),(61939811,4465878),rt1,(164749470,1595606),(134187979,1991282),(138352580,1928528)] [rt267,rt267,rt267,rt267,rt267,rt267,(60236249,4599083),(60236249,4599083),(220611323,1161371),rt0,(137406527,1942783),rt488,rt488,rt488,(137406527,1942783),rt488,rt488,rt488,(137406527,1942783),rt488,rt488,(116829990,2303821),(116829990,2303821),(134187979,1991282),(138352580,1928528)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt2,rt5,rt1,rt1,(175142336,1491559),rt2,(108068938,2505146),rt0,rt6,rt1,rt2,rt2,rt0,rt0,rt5,rt1,rt1,rt2,(96119562,2830482),(63512202,4355112),rt5,(165682221,1584948),rt1142,rt1143] [rt32,rt32,rt32,rt32,rt32,rt32,rt1144,rt1144,(229498997,1111150),(229498997,1111150),(140894701,1890223),rt489,rt489,rt489,(140894701,1890223),rt489,rt489,rt489,(140894701,1890223),rt489,rt489,rt1145,rt1145,rt1142,rt1143]]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13832238065849028,32303233776786356,27659229736589868,39887900761725792,22491901778252264,36212587916826520,34419584446890712,41897945899663560⟩,⟨13832236752877192,28905052549700944,23234591088980964,34843554698746448,19631118703147216,32108146394818428,28168609118650788,37181784623263712⟩,⟨13832236347296768,21621976582639032,19916112682422796,27244724721699396,17620839221473220,25260952962786600,23339098573694500,29699101905196740⟩,⟨10015398100318132,20815668167521520,19916110712717904,26486147119858852,17392979462577476,24470132202314184,23339096603989608,29040783801178456⟩,⟨7497606191576098,19327597421362968,19016042899934940,25086009600846060,15720955498747780,23137015810930968,22361862067283532,27598578661283996⟩,⟨7471710073784167,19327597192400464,16712355329300670,23934326935986936,14786483757606676,22704127128608468,20542620843328284,26391272802448168⟩,⟨5298066824401838,17121230268443906,16712353048494662,22590325454833484,13905708560977452,20914551929570016,20247982753750920,25094188967471744⟩,⟨5298066011754190,17121229455796258,15285566457835414,21906687743887140,13188404270281834,20598440978495192,19107728399575656,24349646376653112⟩,⟨121648983511082,15980898018035014,13858770470963880,21060742671642788,9872559530315378,19625264874154888,17320803805941952,23213098083563392⟩,⟨121648703995276,14193940100826374,13858770191448074,20249252566698376,9872559250799572,18526368217868432,17320803526426146,22549177322062072⟩,⟨121648513426630,14193939910257728,13858770000879428,20249252376129728,9872559060230926,18526368027299788,17320803335857500,22549177131493428⟩,⟨121637187939370,12451644888019950,13858758675392168,19458038470849572,9872547734743664,17454932734461142,17320792010370240,21901843336070288⟩,⟨121632005311232,12451639705391812,11569233244855232,18290301024416496,9150252881981874,17084313637281806,15745325408696998,20948065248574640⟩,⟨121631507810103,7403483881408416,6990192251536503,12284528957646452,5538804033812489,11262962163934180,10660454440920492,15008903726811402⟩,⟨1378748344,4349022444935792,3342766721574737,7691787787762184,4094224544797580,8492072509173316,7436989887623972,11834837851999708⟩]
private theorem credit : claim92 p_31_27_3_0_0 mn introIndices startCap (flat92 43093997704152704) qs92 = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg 43093997704152704 ≤ 82232130653655169 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 vx1 82232130653655169 := approve _ lg mn tickets _ success 43093997704152704 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_27_3_0_0 82232130653655169 ≤ 85829415438920870 := by decide +kernel
end p_31_27_3_0_0_v
namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![264865038650,27849990585,3053388570,197312953],
vx0,
![1492263282958,20104277902,17697761063,0],
vx0,
![0,12163207624,0,0],
![0,121999648190,0,1083492526],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54612811040,341709395,0],
![11548848354037,599960223774,146783107829,1787632397],
![0,2901137081,30962751827,0],
![30506618134902,471079285430,0,0],
![22856032845581,128288333459,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187243,105684798541,17927268805,480100325]
  | some i => match i.val with
    | 1 => ![339162325599,51041113981,8669967073,546763013]
    | 3 => vx27
    | 4 => ![598187407800,55423529064,11628541673,326372274]
    | 5 => ![1347123775872,103893783584,15386824305,562667710]
    | 7 => ![1347123775872,103893783584,15573434366,562667710]
    | 9 => ![1387505646671,104081439864,16532086071,546107658]
    | 10 => ![1347123775872,103893783584,15386824305,562667710]
    | 12 => ![1415227492343,104244909568,16334835489,535133780]
    | 13 => ![1347123775872,103893783584,16578821642,562667710]
    | 15 => ![1514378506872,106082931951,19906446304,498376246]
    | 16 => ![2054536107083,116871297501,23466867121,373674065]
    | 17 => ![1347123775872,103893783584,15954821736,562667710]
    | 18 => ![1447888268872,104437531120,16716650121,522205106]
    | 23 => ![1521931655213,105134998112,17403370478,495873744]
    | 24 => ![1342911522005,103947595200,15338712536,565295888]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt294,rt0,rt298,rt244,rt245,rt2,(73933923,3720518),rt2,(299748085,818963),rt2,rt13,rt2,rt5,(245248433,1022156),rt0,rt0,rt0,rt1,(69823636,3945305),(48391427,5756353),(257923561,966015),rt291,rt70,rt86] [rt12,rt12,rt12,rt12,rt12,rt12,rt1199,rt1199,rt838,rt838,rt360,rt105,rt105,rt105,rt360,rt105,rt105,rt105,rt360,rt105,rt105,rt80,rt80,rt70,rt86],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt2,(217693885,1177856),rt0,(204500312,1252408),(184890698,1410768),(136333515,1958952),(206880113,1238961),(102162989,2655184),rt5,rt1,rt0,rt2,rt1,rt3,rt0,rt5,rt2,rt3,rt0,(80583892,3400149),(56006167,4955437),rt1,(163824895,1606171),(133944585,1994949),(138186066,1931037)] [rt150,rt150,rt150,rt150,rt150,rt150,rt1200,rt1200,rt839,rt839,rt490,rt126,rt126,rt126,rt490,rt126,rt126,rt126,rt490,rt126,(69806100,3946398),(115893204,2321818),(116174339,2316417),(133944585,1994949),(138186066,1931037)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt335,rt2,rt1,rt0,rt2,rt246,rt2,(92196728,2958404),rt5,rt2,(168214599,1556011),rt0,rt2,rt2,rt0,rt1,rt0,rt0,rt1,(76784988,3579268),(53329372,5211201),rt5,(162237005,1624315),rt767,rt768] [rt9,rt9,rt9,rt9,rt9,rt9,rt1201,rt1201,rt840,rt840,rt3,rt127,rt127,rt127,rt491,rt127,rt127,rt127,rt491,rt127,(66469742,4154194),rt929,(115048307,2338631),rt767,rt768],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt2,rt7,rt3,rt3,rt3,rt290,rt2,(113828422,2367736),rt7,rt0,rt0,rt0,rt2,rt0,rt2,rt7,rt2,rt3,rt6,rt841,rt191,rt5,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt492,rt492,rt2,rt3,rt2,rt41,rt41,rt41,rt88,rt41,rt41,rt41,rt2,rt41,rt19,rt769,rt152,rt82,rt72],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt5,rt1,rt1,rt64,rt1,(114980336,2340253),rt5,rt2,rt2,rt1,rt0,rt5,rt2,rt2,rt1,rt0,rt0,(85469563,3200765),rt191,rt1,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt277,rt277,rt493,rt493,rt88,rt41,rt19,rt19,rt88,rt19,rt19,rt19,rt88,rt19,rt19,rt930,rt152,rt82,rt72],
quote90 11937 104080643747 5362890931 140102351 1902162 0 0 0 0 0 0 [rt3,rt0,rt2,rt1,rt1,(166990703,1569996),rt1,(120897937,2225667),rt1,rt1,(192181588,1350345),rt5,rt2,rt5,rt1,rt0,(245284405,1021953),rt1,rt5,(87725213,3113374),(59948030,4621883),rt5,(166163231,1579451),(134560150,1985674),(138607195,1924691)] [rt842,rt842,rt842,rt842,rt842,rt842,(83706719,3272707),(83706719,3272707),(201786058,1270747),(201786058,1270747),(159302630,1657846),rt494,rt494,rt494,(159302630,1657846),rt494,rt494,rt494,(159302630,1657846),rt494,rt494,(117832541,2284560),(117832541,2284560),(134560150,1985674),(138607195,1924691)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt0,rt3,rt1,rt2,rt3,rt0,(113828422,2367736),rt1,rt7,rt0,rt3,rt2,rt1,rt2,rt1,rt0,rt2,rt1,rt841,rt191,rt1,rt2,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt492,rt492,rt2,rt0,rt6,rt41,rt41,rt41,rt6,rt41,rt41,rt41,rt7,rt41,rt19,rt769,rt152,rt82,rt72],
quote90 11937 104244127851 5189544975 138430738 1927350 0 0 0 0 0 0 [rt0,rt2,rt5,rt0,rt2,(164998276,1592763),rt2,(119680343,2249060),rt3,rt1,(191164834,1358771),rt0,rt5,rt0,rt1,rt0,rt2,rt5,rt3,(87261095,3129459),(60476507,4580076),rt5,(166476726,1575869),(134642678,1984430),(138663655,1923841)] [rt69,rt69,rt69,rt69,rt69,rt69,rt1202,rt1202,rt1,rt0,rt361,rt106,rt106,rt106,rt361,rt106,rt106,rt106,rt361,rt106,rt106,(117706502,2286981),(118054852,2280289),(134642678,1984430),(138663655,1923841)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt2,rt3,rt7,rt8,rt3,rt85,rt2,rt7,rt7,rt0,rt6,rt2,rt1,rt2,rt2,rt6,rt3,rt1,rt0,(87835180,3109563),rt191,rt0,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt277,rt277,rt6,rt3,rt88,rt19,rt19,rt19,rt88,rt19,rt19,rt19,rt88,rt19,rt19,rt152,rt152,rt82,rt72],
quote90 11937 106082040968 5060714880 168698627 1550480 0 0 0 0 0 0 [rt6,rt8,rt8,rt6,rt0,rt2,rt1,rt6,rt0,rt3,rt0,rt0,rt6,rt2,rt6,rt2,rt6,rt6,rt3,(95664885,2843671),(62366681,4435807),rt5,(167597989,1563056),rt1092,(138865592,1920798)] [rt104,rt104,rt104,rt104,rt104,rt104,rt1203,rt1203,rt2,rt2,rt2,rt184,rt184,rt184,rt3,rt184,rt184,rt184,rt2,rt184,rt184,rt1094,rt1094,rt1092,(138865592,1920798)],
quote90 11937 116870422464 2079503282 198871681 1294900 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt2,rt1,rt2,(163705228,1607538),rt5,rt3,rt0,rt0,rt0,rt1,rt0,rt5,rt2,rt0,rt1,(104042345,2601213),(72664028,3789883),rt1,(173706434,1503459),(136545892,1955752),(139965709,1904221)] [rt278,rt278,rt278,rt278,rt278,rt278,rt1204,rt1204,rt1,rt1,rt2,rt224,rt224,rt224,rt0,rt224,rt224,rt224,(193093430,1342788),rt224,(90568462,3014835),(122263711,2199428),(123181707,2181791),(136545892,1955752),(139965709,1904221)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt7,rt1,rt8,rt7,rt141,rt0,(117334579,2294127),rt3,rt2,rt6,rt1,rt1,rt3,rt1,rt6,rt0,rt0,rt2,(86366945,3164143),rt191,rt2,rt213,rt82,rt72] [rt4,rt4,rt4,rt4,rt4,rt4,rt277,rt277,rt8,rt2,rt88,rt19,rt19,rt19,rt88,rt19,rt19,rt19,rt88,rt19,rt19,(117463682,2291646),rt152,rt82,rt72],
quote90 11937 104436738333 5706344754 141666455 1878594 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt0,(168854989,1548693),(247125436,1011550),(122037223,2203779),rt5,rt5,rt2,rt5,rt2,rt5,rt1,rt2,rt0,rt0,rt0,(88159482,3098323),(61099136,4530821),rt1,(166846074,1571648),(134739908,1982965),(138730174,1922838)] [rt146,rt146,rt146,rt146,rt146,rt146,rt1205,rt1205,rt1,(205660699,1245851),rt843,rt185,rt185,rt185,rt843,rt185,rt185,rt185,rt843,rt185,rt185,(117950473,2282294),(118316770,2275257),(134739908,1982965),(138730174,1922838)],
quote90 11937 105134212631 3276727557 147486120 1792871 0 0 0 0 0 0 [rt1,rt0,rt5,rt0,(238402292,1060841),rt3,rt2,(126276238,2122339),rt13,rt2,rt2,rt0,rt2,rt2,rt0,rt5,rt0,rt0,rt1,(89775295,3042324),(62510673,4425664),rt1,(167683405,1562080),(134960335,1979643),(138880975,1920566)] [rt279,rt279,rt279,rt279,rt279,rt279,rt1206,rt1206,(210411953,1219004),(210411953,1219004),rt2,rt225,rt225,rt225,rt2,rt225,rt225,rt225,(166112455,1580031),rt225,(77913317,3525712),(118389272,2273864),(118910553,2263849),(134960335,1979643),(138880975,1920566)],
quote90 11937 103946790368 2252341781 129989013 2054553 0 0 0 0 0 0 [rt5,(247398526,1010007),rt5,rt1,rt910,rt526,rt1,(113531432,2374821),rt1,rt0,rt0,rt2,rt0,rt0,rt3,rt13,rt1,rt1,rt0,(84917275,3223304),(59097906,4689135),rt5,(165658932,1585214),rt1100,rt1101] [rt44,rt44,rt44,rt44,rt44,rt44,rt1207,rt1207,rt1208,rt1208,rt844,rt226,rt226,rt226,rt844,rt226,rt226,rt226,rt844,rt226,(73659643,3735500),(117070002,2299210),(117474924,2291430),rt1100,rt1101],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt2,rt0,rt2,(129510178,2061768),rt5,rt0,(199373253,1290743),rt0,rt2,rt1,rt2,rt5,rt2,rt1,rt2,(91007997,2999602),(63418281,4361728),rt1,(168221804,1555928),rt1102,rt1103] [rt20,rt20,rt20,rt20,rt20,rt20,rt1209,rt1209,(213466978,1201741),(213466978,1201741),rt938,rt227,rt227,rt227,rt2,rt227,rt227,rt227,rt938,rt227,(79044560,3472017),(118724031,2267432),(119292351,2256514),rt1102,rt1103]]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905049814591428,37376045525528760,32732041485332272,44960712510468192,27564713526994668,41285399665568928,39492396195633112,46970757648405960⟩,⟨18905049558913484,33977865355737240,28307403895017260,39916367504782744,24703931509183508,37180959200854720,33241421924687092,42254597429300016⟩,⟨12218710894081314,26160697006661116,24988925390614152,32317537429890752,22643431891835548,30333765670977960,28411911281885856,34771914613388088⟩,⟨12218697007205134,24717565259009132,24988911503737972,31558947910878924,21156650576409200,29537734778892304,28411897395009676,34113584592198524⟩,⟨9813739689594676,23127674890832968,23827968154297188,30032710658505200,19412900748614412,27926331141726012,27318752695633140,32644537491186720⟩,⟨8949452826372045,23127674681340696,21025122251864416,28651703295478480,18322086782415352,27381029085541348,25202075296183408,31354396839492784⟩,⟨7512661501193407,20489112090186352,21025107674078676,27232392245450664,17287656504157572,25294692498071340,24880756638065436,29980439556569664⟩,⟨7512661011827987,20489111600820932,19336051413102596,26389481736677208,16473073097878472,24894226974715504,23548654697056620,29144284105874080⟩,⟨2534209798926615,19501357450483308,17646979150327232,25372459885591464,12901241288233438,23761845249105704,21531178640754656,27853548194630892⟩,⟨2534209228419963,17589565595294212,17646978579820580,24501982612519824,12901240717726786,22538114654838796,21531178070248004,27141167956081844⟩,⟨2534209012798103,17589565379672352,17646978364198720,24501982396897964,12901240502104926,22538114439216936,21531177854626144,27141167740459984⟩,⟨2199068670086051,15725553929064622,17646963416156372,23653252663854760,12827240297970212,21344962718008340,21531162906583796,26446582616076300⟩,⟨2199067764688955,15725553023667526,15072313386414224,22331968635992644,12039967420137250,20928709309726524,19709530837034788,25354508535691936⟩,⟨2199067489430099,10187535232957298,9670057495264646,15690845015705018,8103607282699076,14448700745333982,13954229061996254,18721415014878872⟩,⟨1422898702,4749437654354463,4781362982890305,9530799214346066,5582570196781506,10382489616823252,10363931756773108,15163851176814856⟩]
private theorem credit : claim92 p_31_31_0_0_0 mn introIndices startCap (flat92 48166807056212288) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg 48166807056212288 ≤ 88221513911531976 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 vx1 88221513911531976 := approve _ lg mn tickets _ success 48166807056212288 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_0_0_0 88221513911531976 ≤ 92000609956653045 := by decide +kernel
end p_31_31_0_0_0_v
namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![910751331680,0,17282872285,0],
![0,93712670134,0,0],
vx0,
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,661437000388,4395789019,135000519],
![11206419688512,0,174936401570,1713662623],
vx0,
![31297819838112,616875450654,0,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808796803,94560398452,17339097427,550523541]
  | some i => match i.val with
    | 1 => ![339162358798,51041110505,8669966988,546763207]
    | 3 => ![693581342801,59423138920,14009949208,259446018]
    | 4 => ![554279421712,53828834459,11911107541,328445965]
    | 5 => ![1021234710200,91976459540,15386820447,589321456]
    | 7 => ![1082221329200,91976459540,15573434395,571061036]
    | 9 => ![1072789710200,92909538726,16316039788,573884296]
    | 10 => ![1063100678981,91976459540,15386820424,576785806]
    | 12 => ![1070066133200,92858233834,16875198688,574699661]
    | 13 => ![1152087192200,92055114548,16578821642,558854950]
    | 15 => ![1234646892791,96648222686,18602275447,525419376]
    | 16 => ![1705101965200,102988019269,21645699210,393751584]
    | 17 => ![1114473646200,92716115950,16008895448,561403421]
    | 18 => ![1196516894879,93775613034,17218178095,536837616]
    | 23 => ![1208789013299,95980295278,18212678359,533162996]
    | 24 => ![1056502749200,92602715784,15918198988,578760836]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt302,rt2,rt386,rt303,rt304,(119193183,2258419),(58860802,4707892),rt1,rt5,rt3,rt5,rt0,rt5,(221639058,1155564),rt0,(176436348,1480834),rt0,rt0,rt1039,rt1040,(237102148,1068188),rt1189,rt108,rt109] [rt23,rt23,rt23,rt23,rt23,rt23,rt696,rt696,rt697,rt697,rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt470,rt470,rt108,rt109],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt698,rt1,rt387,rt406,rt407,(185942961,1402048),(91823655,2971334),rt1,rt2,(165764462,1584008),rt2,rt1,rt0,rt3,rt5,rt2,rt0,rt0,(75666572,3632354),(39996268,6993296),(243591196,1031521),(150455330,1758942),rt699,rt700] [rt31,rt31,rt31,rt31,rt31,rt31,rt701,rt701,rt702,rt702,rt346,rt118,rt118,rt118,rt346,rt118,rt118,rt118,rt346,rt118,(65588479,4209081),rt1210,rt1210,rt699,rt700],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt2,rt1,rt2,rt388,rt305,(159707440,1653220),(78867842,3480405),rt1,rt0,(154945690,1707632),rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt2,(70728121,3895627),(37340675,7499761),(241040722,1045932),(148880017,1776943),rt389,rt390] [rt24,rt24,rt24,rt24,rt24,rt24,rt703,rt703,rt704,rt704,rt347,rt119,rt119,rt119,rt347,rt119,rt119,rt119,rt347,rt119,(61233666,4520178),rt1211,rt1211,rt389,rt390],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt8,rt8,rt6,rt6,rt0,rt555,rt0,rt918,rt7,rt2,(171953175,1517989),rt3,rt3,rt0,rt3,rt7,rt3,rt3,rt6,rt705,(41515360,6732600),rt1,(151356463,1748645),rt725,rt391] [rt4,rt4,rt4,rt4,rt4,rt4,rt706,rt706,(184334666,1415377),rt0,rt348,rt45,rt45,rt45,rt348,rt45,rt45,rt45,rt348,rt45,(68079584,4053929),rt1212,rt1212,rt725,rt391],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt5,rt2,rt0,rt0,rt2,rt2,rt1,(100386767,2706706),rt0,rt0,rt0,rt5,rt3,rt1,rt0,rt2,rt2,rt1,rt1,(78930629,3477425),(42677982,6545178),(246166757,1016967),(152046138,1740764),rt392,rt393] [rt4,rt4,rt4,rt4,rt4,rt4,rt707,rt707,rt708,rt708,rt349,rt120,rt120,rt120,rt349,rt120,rt120,rt120,rt349,rt120,(69986128,3936157),rt1213,rt1213,rt392,rt393],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt1,rt709,(212565830,1206833),(104970751,2579063),rt2,rt5,rt2,rt1,rt0,rt1,(283373040,876536),rt0,rt1,rt1,rt5,(80677936,3396312),(42498182,6572836),(245994074,1017943),(151939480,1741983),rt394,rt395] [rt49,rt49,rt49,rt49,rt49,rt49,rt710,rt710,rt2,rt2,rt350,rt98,rt98,rt98,rt350,rt98,rt98,rt98,rt350,rt98,rt98,rt1214,rt1214,rt394,rt395],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt1,rt1,rt1,rt0,rt7,rt0,rt918,rt0,rt7,rt2,rt3,rt1,rt2,rt0,rt0,rt1,rt0,rt0,rt705,(42313475,6601248),rt0,(151829910,1743235),rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt711,rt711,rt3,rt0,rt547,rt45,rt45,rt45,rt547,rt45,rt45,rt45,rt7,rt45,(69388385,3972414),rt1215,rt1215,rt396,rt397],
quote90 11937 92857440623 5622282592 130495850 2046916 0 0 0 0 0 0 [rt2,rt1,rt0,rt3,rt1,rt0,rt2,(108422349,2496715),rt1,rt3,(179625227,1454406),rt0,rt5,rt2,rt0,rt3,rt1,(286706301,864817),rt0,(81993604,3342619),(42446261,6580822),(245944208,1018225),(151908680,1742335),(133163051,2006725),(137759541,1937464)] [rt845,rt845,rt845,rt845,rt845,rt845,(66657031,4142529),(66657031,4142529),rt0,rt2,(112794383,2392406),rt495,rt495,rt495,(112794383,2392406),rt495,rt495,rt495,(112794383,2392406),rt495,rt495,(107724107,2513373),(107724107,2513373),(133163051,2006725),(137759541,1937464)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt1,rt3,rt6,rt7,rt3,rt85,rt8,(106592862,2540363),rt6,rt2,rt2,rt6,rt1,rt8,rt0,rt3,rt8,rt3,rt1,(81296246,3371078),(44009878,6341251),rt0,(152836226,1731736),rt399,rt400] [rt14,rt14,rt14,rt14,rt14,rt14,rt714,rt714,rt6,rt6,rt351,rt121,rt121,rt121,rt351,rt121,rt121,rt121,rt351,rt121,(72170257,3816854),rt1216,rt1216,rt399,rt400],
quote90 11937 96647437349 5424290638 150566689 1757670 0 0 0 0 0 0 [rt7,rt3,rt8,rt6,rt2,rt0,rt1,rt8,rt1,rt0,rt2,rt0,rt7,rt2,rt6,rt0,rt6,rt6,rt6,(86057314,3176779),(45583765,6118322),(248957517,1001198),(153769865,1721068),rt1217,(138094736,1932413)] [rt280,rt280,rt280,rt280,rt280,rt280,(74994461,3664255),(74994461,3664255),rt0,rt0,(121131813,2221174),rt585,rt585,rt585,(121131813,2221174),rt585,rt585,rt585,(121131813,2221174),rt585,(74751219,3675875),rt1218,rt1218,rt1217,(138094736,1932413)],
quote90 11937 102987114865 2907577826 183438058 1422807 0 0 0 0 0 0 [rt13,rt6,rt5,rt5,rt1,rt2,rt1,(137869884,1935801),rt13,rt1,rt0,rt1,rt0,rt3,rt0,rt5,rt5,rt1,rt1,(93218311,2922999),(54552328,5091420),rt5,(159090069,1660275),(135053545,1978239),(139052893,1917976)] [rt846,rt846,rt846,rt846,rt846,rt846,(98827034,2751948),(98827034,2751948),(222571853,1150293),rt1,rt3,rt586,rt586,rt586,(144964386,1828899),rt586,rt586,rt586,(144964386,1828899),rt586,(89458452,3053305),(112816698,2391874),(112816698,2391874),(135053545,1978239),(139052893,1917976)],
quote90 11937 92715325076 6118713300 135668535 1968972 0 0 0 0 0 0 [rt2,rt3,rt0,rt3,rt6,(161705953,1630384),rt0,(103074799,2628735),rt3,rt0,rt6,rt2,rt0,rt0,rt1,rt6,rt2,rt2,rt2,(79955243,3428791),(43292829,6450601),rt3,(152410869,1736597),rt1219,rt1220] [rt281,rt281,rt281,rt281,rt281,rt281,(68906654,4002417),(68906654,4002417),rt3,rt7,(115044006,2338734),rt587,rt587,rt587,(115044006,2338734),rt587,rt587,rt587,(115044006,2338734),rt587,(70994394,3881083),rt1221,rt1221,rt1219,rt1220],
quote90 11937 93774829179 6060318359 145916691 1814550 0 0 0 0 0 0 [rt0,rt3,rt0,rt5,rt1,rt2,(223842559,1143113),(110539506,2446203),rt13,rt0,rt0,rt5,rt0,rt1,rt1,rt3,rt0,rt0,rt1,(82800614,3309685),(44856870,6221281),(248259396,1005142),(153338667,1725995),(133539493,2001053),(138017078,1933583)] [rt8,rt8,rt8,rt8,rt8,rt8,(73062852,3768098),(73062852,3768098),(197698138,1304626),(197698138,1304626),(119200204,2258284),rt588,rt588,rt588,(119200204,2258284),rt588,rt588,rt588,(119200204,2258284),rt588,(73559210,3740986),(108738164,2489180),(108738164,2489180),(133539493,2001053),(138017078,1933583)],
quote90 11937 95979513038 3781306315 147413290 1793703 0 0 0 0 0 0 [rt1,rt0,rt13,rt5,rt1,rt3,rt1,(116678396,2306733),rt1,rt0,rt0,rt2,rt0,rt0,rt1,rt5,rt3,rt3,rt2,(85140614,3214190),(45090821,6188144),(248484086,1003873),(153477448,1724409),(133576027,2000503),(138042072,1933207)] [rt847,rt847,rt847,rt847,rt847,rt847,(73684539,3734140),(73684539,3734140),(200210271,1283806),(200210271,1283806),(119821891,2246340),rt589,rt589,rt589,(119821891,2246340),rt589,rt589,rt589,(119821891,2246340),rt589,(73942857,3720030),(108836579,2486832),(108836579,2486832),(133576027,2000503),(138042072,1933207)],
quote90 11937 92601923207 2991473313 128841779 2073049 0 0 0 0 0 0 [rt5,rt1,rt5,(241184778,1045118),(218057475,1175802),(160789826,1640852),rt1,(102514944,2644975),rt5,rt1,(174692239,1495289),rt5,rt0,rt5,rt2,rt5,rt1,rt3,rt0,(79741840,3438920),(42187694,6620653),(245695877,1019628),(151755296,1744088),(133122673,2007334),(137731917,1937880)] [rt848,rt848,rt848,rt848,rt848,rt848,(65969929,4185323),(65969929,4185323),(187319938,1390636),(187319938,1390636),(112107281,2408799),rt590,rt590,rt590,(112107281,2408799),rt590,rt590,rt590,(112107281,2408799),rt590,(69182122,3985260),(107615337,2515968),(107615337,2515968),(133122673,2007334),(137731917,1937880)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt0,rt0,rt2,(111285922,2428395),rt0,rt3,(182016458,1434589),rt2,rt2,rt1,rt2,rt5,rt0,rt0,rt0,(83085130,3298074),(43985509,6344702),(247422526,1009871),(152821770,1731901),rt401,rt402] [rt32,rt32,rt32,rt32,rt32,rt32,rt720,rt720,rt721,rt721,rt352,rt122,rt122,rt122,rt352,rt122,rt122,rt122,rt352,rt122,(72130295,3819037),rt1222,rt1222,rt401,rt402]]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831634767240332,32302630478177660,27658626437981172,39887297463117096,22491298479643568,36211984618217824,34418981148282012,41897342601054864⟩,⟨13831633501544032,28904449298367788,23233987837647804,34842951447413288,19630515451814056,32107543143485268,28168005867317628,37181181371930560⟩,⟨10069394381059168,22055761207465436,19915509642560116,27244121681836716,17620236181610544,25260349922923924,23338495533831824,29698498865334064⟩,⟨10069391714152240,20815064430456808,19915506975653188,26485543382794140,17392375725512764,24469528465249468,23338492866924896,29040180064113744⟩,⟨7525518723267991,19326992192004960,19020401066113188,25086035723170740,15720350269389772,23136410581572960,22361256837925524,27598037855567080⟩,⟨7474345094027968,19326991557979424,16721423963518614,23934226382912048,14789118777850398,22703521494187424,20543114557616220,26390770245852876⟩,⟨5337513173034349,17121226596651874,16721420563868130,22591930156334092,13906201156420912,20914548257777984,20249134958419768,25094018617646860⟩,⟨5337512611293453,17121226034910978,15298431578272998,21908091649632916,13192143262731132,20598437557609916,19109781330332680,24349626543314900⟩,⟨121637936952012,15980985861357746,13875441732337996,21062295025285984,9872548483756322,19625352717477620,17324831376147316,23213414885995800⟩,⟨121637774514696,14194016918705700,13875441569900680,20252508576319316,9872548321319006,18526445035747760,17324831213710000,22549912356251612⟩,⟨121637570359436,14194016714550440,13875441365745420,20252508372164056,9872548117163746,18526444831592500,17324831009554740,22549912152096352⟩,⟨121634766285772,12451719349767412,13875438561671756,19462963938724280,9872545313090082,17455007196208612,17324828205481076,21902994539898488⟩,⟨121631859085934,12451716442567574,11583135021907588,18294420266698296,9150252735756590,17084390374457574,15749471251205566,20949272250079816⟩,⟨121631686138038,7403529465513064,6998533583831030,12289422032322096,5538804212140431,11263007748038834,10665283636779260,15011739693856578⟩,⟨1536174830,4351631593853546,3342766879001223,7694396936679938,4094224702224066,8494681658091069,7436990045050458,11837447000917460⟩]
private theorem credit : claim92 p_31_31_11_0_0 mn introIndices startCap (flat92 43093392819766704) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg 43093392819766704 ≤ 79646786022174567 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 vx1 79646786022174567 := approve _ lg mn tickets _ success 43093392819766704 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_11_0_0 79646786022174567 ≤ 83244070807440268 := by decide +kernel
end p_31_31_11_0_0_v
namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![851853050415,27300209163,12808006119,0],
![0,0,513409018,0],
vx0,
![0,114530398678,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,653995374404,956874325,1623774481],
![11347281053685,0,136918707020,0],
vx0,
![31297819838112,617388692031,43623165193,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808796802,94560398452,17339097536,550523542]
  | some i => match i.val with
    | 1 => ![339162358797,51041096288,8669966989,546762984]
    | 3 => ![693581342800,59423138920,14009949240,259446018]
    | 4 => ![554279421711,53828834459,11911107575,328445965]
    | 5 => ![1021234710199,91976459540,15386820511,589321457]
    | 7 => ![1082221329199,91976459540,15573434395,571061037]
    | 9 => ![1072789710199,92909538726,16316039661,573884297]
    | 10 => ![1063100678980,91976459540,15386820511,576785807]
    | 12 => ![1076077218190,92971467552,16366606161,572899912]
    | 13 => ![1152087192199,92055125086,16578821874,558854950]
    | 15 => ![1234646892790,96648222686,18602275447,525419377]
    | 16 => ![1519669432199,105834414012,22896671371,440076797]
    | 17 => ![1114473646199,92716115950,16008895561,561403422]
    | 18 => ![1156016240440,94687933846,17596129591,548964802]
    | 23 => ![1208354810199,95969662808,18219754911,533292892]
    | 24 => ![1056159275152,92596245298,15923310355,578864127]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt694,rt302,rt695,rt386,rt303,rt304,rt919,rt920,rt2,rt1,(127070966,2107070),rt5,rt0,rt1,rt2,rt0,(162182690,1624936),rt1,(218157244,1175238),(58004129,4779067),(30554447,9195399),rt1,rt1189,rt108,rt109] [rt23,rt23,rt23,rt23,rt23,rt23,rt12,rt12,rt3,rt921,rt353,rt100,rt100,rt100,rt353,rt100,rt100,rt100,rt353,rt100,rt100,rt470,rt470,rt108,rt109],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt698,rt0,rt1,rt406,rt407,rt1058,rt1059,rt2,rt0,(154596648,1711620),rt1,rt1,rt1,rt0,rt1,rt2,rt1,rt1,(70568793,3904330),(37310944,7505932),(243591196,1031521),(150455330,1758942),rt699,rt700] [rt31,rt31,rt31,rt31,rt31,rt31,rt408,rt408,rt2,(165666406,1585128),rt849,rt228,rt228,rt228,rt849,rt228,rt228,rt228,rt849,rt228,(61184910,4524036),rt1210,rt1210,rt699,rt700],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt723,rt0,rt561,(183141893,1425262),rt388,rt305,(182143705,1433534),rt922,rt1,rt1,(143777876,1846778),rt1,rt0,rt5,rt0,rt0,rt0,rt0,rt1,(65630342,4206473),(34655351,8091655),(241040722,1045932),(148880017,1776943),rt389,rt390] [rt24,rt24,rt24,rt24,rt24,rt24,rt306,rt306,rt2,rt3,rt354,rt123,rt123,rt123,rt354,rt123,rt123,rt123,rt354,rt123,(56830097,4882705),rt1211,rt1211,rt389,rt390],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt7,rt2,rt8,rt7,rt555,rt0,rt307,rt3,rt0,rt1056,rt2,rt6,rt2,rt2,rt2,rt7,rt6,rt8,rt724,(38830035,7206490),(245050155,1023277),(151356463,1748645),rt725,rt391] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt3,rt0,rt403,rt46,rt46,rt46,rt403,rt46,rt46,rt46,rt403,rt46,(63676015,4343572),rt1212,rt1212,rt725,rt391],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt0,rt64,rt2,rt923,rt1,rt0,(161747288,1629911),rt5,rt1,rt0,rt1,rt0,rt0,rt2,rt0,(73832850,3726039),(39992658,6993945),(246166757,1016967),(152046138,1740764),rt392,rt393] [rt4,rt4,rt4,rt4,rt4,rt4,rt308,rt308,rt2,(176286343,1482078),rt355,rt124,rt124,rt124,rt355,rt124,rt124,rt124,rt355,rt124,(65582559,4209449),rt1213,rt1213,rt392,rt393],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,rt709,rt0,(116050388,2318799),rt0,rt0,(165575150,1586171),rt2,rt0,rt1,(265467619,939491),rt2,(211326189,1213838),rt0,rt5,(75580157,3636455),(39812858,7026253),rt0,(151939480,1741983),rt394,rt395] [rt49,rt49,rt49,rt49,rt49,rt49,rt726,rt726,(176775294,1478025),rt0,rt356,rt101,rt101,rt101,rt356,rt101,rt101,rt101,rt356,rt101,rt101,rt1214,rt1214,rt394,rt395],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt1,rt3,rt1,rt307,rt0,rt3,rt1056,rt7,rt2,rt0,rt1,rt2,rt1,rt2,rt3,rt724,(39628151,7059443),rt0,(151829910,1743235),rt396,rt397] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,(175237951,1490766),(138019257,1933551),rt46,rt46,rt46,rt7,rt46,rt46,rt46,rt6,rt46,(64984816,4251374),rt1215,rt1215,rt396,rt397],
quote90 11937 92970684109 5617978907 131228923 2035869 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt0,rt2,rt0,(116362526,2312802),rt2,rt0,(165835802,1583193),rt0,rt5,rt1,rt1,rt1,rt2,rt5,rt2,(75699137,3630808),(39875532,7014991),(246054267,1017603),(151976658,1741558),rt712,rt713] [rt99,rt99,rt99,rt99,rt99,rt99,rt727,rt727,rt3,(177053577,1475719),rt357,rt102,rt102,rt102,rt357,rt102,rt102,rt102,rt357,rt102,rt102,(107772313,2512223),(107772313,2512223),rt712,rt713],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt6,rt6,rt7,rt85,rt3,(117672499,2287635),rt8,rt1,rt3,rt3,rt3,rt8,rt0,rt3,rt8,rt1,rt0,(76198468,3607107),(41324554,6764370),rt1,(152836226,1731736),rt399,rt400] [rt14,rt14,rt14,rt14,rt14,rt14,rt309,rt309,rt7,rt7,rt358,rt125,rt125,rt125,rt358,rt125,rt125,rt125,rt358,rt125,(67766688,4073417),rt1216,rt1216,rt399,rt400],
quote90 11937 96647437349 5424290638 150566689 1757670 0 0 0 0 0 0 [rt6,rt6,rt8,rt7,rt0,rt2,rt0,rt6,rt0,rt0,rt0,rt1,rt2,rt2,rt2,rt0,rt2,rt3,rt6,(80959535,3384819),(42898441,6511267),(248957517,1001198),(153769865,1721068),rt1217,rt109] [rt280,rt280,rt280,rt280,rt280,rt280,(93302618,2920077),(93302618,2920077),rt0,rt0,(150239060,1761413),rt591,rt591,rt591,(150239060,1761413),rt591,rt591,rt591,rt2,rt591,(70347650,3916410),rt1218,rt1218,rt1217,rt109],
quote90 11937 105833627435 2737796628 185325522 1407165 0 0 0 0 0 0 [rt5,rt1,rt1,rt5,rt5,rt0,rt1,(156671570,1687910),rt1,rt0,rt0,rt1,rt1,rt5,rt1,rt0,rt0,rt2,rt1,(91063996,2997661),(48331993,5763413),rt5,(156993080,1684237),(134501514,1986557),(138675230,1923666)] [rt850,rt850,rt850,rt850,rt850,rt850,(112304370,2404097),(112304370,2404097),rt1,rt0,(169268465,1543968),rt592,rt592,rt592,(169268465,1543968),rt592,rt592,rt592,(169268465,1543968),rt592,(79257942,3461889),(111329645,2427352),(111329645,2427352),(134501514,1986557),(138675230,1923666)],
quote90 11937 92715325076 6118713300 135668535 1968972 0 0 0 0 0 0 [rt1,rt6,rt2,rt6,rt6,(161705953,1630384),rt3,(114154436,2359958),rt8,rt2,rt14,rt3,rt0,rt0,rt0,rt2,rt1,rt0,rt2,(74857465,3670758),(40607505,6883762),rt1,(152410869,1736597),rt1219,rt1220] [rt281,rt281,rt281,rt281,rt281,rt281,(81827486,3349398),(81827486,3349398),rt8,rt3,(140771801,1892074),rt593,rt593,rt593,(140771801,1892074),rt593,rt593,rt593,(140771801,1892074),rt593,(66590825,4146652),rt1221,rt1221,rt1219,rt1220],
quote90 11937 94687140691 6030029769 140977585 1888974 0 0 0 0 0 0 [rt0,rt0,rt0,rt5,rt2,rt0,rt1,(123952178,2166989),rt1,rt1,rt2,rt2,rt0,rt1,rt5,rt2,rt0,rt3,(295590003,833582),(78592133,3493491),(41399458,6751898),(247517870,1009333),(152880660,1731228),(133418923,2002870),(137934592,1934826)] [rt851,rt851,rt851,rt851,rt851,rt851,(88115699,3099841),(88115699,3099841),(183820043,1419642),rt3,(144989317,1828524),rt496,rt496,rt496,(144989317,1828524),rt496,rt496,rt496,(144989317,1828524),rt496,rt496,(108413374,2496929),(108413374,2496929),(133418923,2002870),(137934592,1934826)],
quote90 11937 95968874933 3781892655 147360315 1794308 0 0 0 0 0 0 [rt5,rt1,rt5,rt5,(249585639,997648),rt0,rt1,(127801716,2093031),rt2,rt2,rt0,rt5,rt0,rt5,rt0,rt1,rt0,rt1,rt0,(80059487,3423843),(42397216,6588366),(248476132,1003918),(153472535,1724465),(133574734,2000522),(138041188,1933220)] [rt852,rt852,rt852,rt852,rt852,rt852,(91610050,2978737),(91610050,2978737),(188250244,1382926),(188250244,1382926),(148483668,1781472),rt594,rt594,rt594,(148483668,1781472),rt594,rt594,rt594,(148483668,1781472),rt594,(69525708,3963861),(108833095,2486915),(108833095,2486915),(133574734,2000522),(138041188,1933220)],
quote90 11937 92595455120 2991894716 128799908 2073854 0 0 0 0 0 0 [rt5,rt5,rt5,(241262223,1044681),(218127494,1175406),rt2,(230092978,1107794),(113626133,2372562),rt0,rt5,rt2,rt5,rt0,rt1,rt1,rt0,rt2,rt0,rt1,(74656088,3681072),(39495825,7083221),rt1,(151751414,1744132),(133121650,2007349),(137731217,1937891)] [rt853,rt853,rt853,rt853,rt853,rt853,(81448791,3364853),(81448791,3364853),(175367618,1489692),(175367618,1489692),(138322409,1928983),rt595,rt595,rt595,(138322409,1928983),rt595,rt595,rt595,(138322409,1928983),rt595,(64767820,4266661),(107612584,2516034),(107612584,2516034),(133121650,2007349),(137731217,1937891)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt1,rt0,rt13,rt1,(237521839,1065816),rt0,rt3,rt1057,rt2,rt0,rt2,rt5,rt2,rt5,rt0,rt0,rt0,rt1,rt2,(77987352,3522197),(41300185,6768427),(247422526,1009871),(152821770,1731901),rt401,rt402] [rt32,rt32,rt32,rt32,rt32,rt32,rt405,rt405,rt2,rt0,rt733,rt210,rt210,rt210,rt733,rt210,rt210,rt210,rt733,rt210,(67726726,4075906),rt1222,rt1222,rt401,rt402]]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831637046953216,32302632757890544,27658628717694056,39887299742829984,22491300759356456,36211986897930712,34418983427994900,41897344880767744⟩,⟨13831635770532136,28904451567355896,23233990106635912,34842953716401392,19630517720802160,32107545412473372,28168008136305736,37181183640918664⟩,⟨10069396647025842,22055763473431964,19915511908526660,27244123947803264,17620238447577086,25260352188890464,23338497799798368,29698501131300608⟩,⟨10069393956862658,20815066673167092,19915509218363476,26485545625504432,17392377968223056,24469530707959756,23338495109635184,29040182306824032⟩,⟨7525520964161999,19326994432898972,19020403307007212,25086037964064752,15720352510283786,23136412822466968,22361259078819536,27598040096461092⟩,⟨7474347338490115,19326993802441700,16721426207980894,23934228627374320,14789121022312674,22703523738649696,20543116802078496,26390772490315136⟩,⟨5337515383638127,17121228807255592,16721422774471854,22591932366937804,13906203367024630,20914550468381704,20249137169023488,25094020828250572⟩,⟨5337515153630643,17121228577248108,15298434120610156,21908094191970044,13192145805068270,20598440099947044,19109783872669812,24349629085652024⟩,⟨121639437436024,15980987361841756,13875443232822042,21062296525770000,9872549984240320,19625354217961632,17324832876631336,23213416386479808⟩,⟨121639274999680,14194018419190684,13875443070385698,20252510076804312,9872549821803976,18526446536232744,17324832714194992,22549913856736592⟩,⟨121639047881758,14194018192072762,13875442843267776,20252509849686388,9872549594686054,18526446309114824,17324832487077070,22549913629618672⟩,⟨121636237261450,12451720820743090,13875440032647468,19462965409699964,9872546784065744,17455008667184288,17324829676456762,21902996010874164⟩,⟨121632193865692,12451716777347332,11583135356687372,18294420601478064,9150253070536334,17084390709237328,15749471585985332,20949272584859576⟩,⟨121631653688383,7403529433063410,6998533551381392,12289421999872452,5538804179690769,11263007715589174,10665283604329610,15011739661406918⟩,⟨1560939522,4351631618618242,3342766903765915,7694396961444634,4094224726988758,8494681682855765,7436990069815150,11837447025682156⟩]
private theorem credit : claim92 p_31_31_15_0_0 mn introIndices startCap (flat92 43093390698859888) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg 43093390698859888 ≤ 79046742568080812 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 vx1 79046742568080812 := approve _ lg mn tickets _ success 43093390698859888 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_15_0_0 79046742568080812 ≤ 82644027353346513 := by decide +kernel
end p_31_31_15_0_0_v
namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![264865038650,27849990585,3053388570,197312953],
vx0,
![1492263282958,24768289760,17697761063,0],
vx0,
![0,129498843955,0,0],
![0,0,0,1083492526],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54612811040,341709395,1974121104],
![7652798343318,512331557152,137884384833,0],
![0,15338432550,6433827513,0],
![32558022747450,674558990041,24833470156,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187244,105684878844,17927268805,480101713]
  | some i => match i.val with
    | 1 => ![339162344842,51041113982,8669967073,546763013]
    | 3 => vx27
    | 4 => ![598187407801,55423529064,11628541673,326372274]
    | 5 => ![1347123775873,103893618040,15386824305,562667710]
    | 7 => ![1347123775873,103893618040,15573434366,562667710]
    | 9 => ![1391745031974,104106434976,16060317330,544429474]
    | 10 => ![1347123775873,103893618040,15386824305,562667710]
    | 12 => ![1415227492344,104244909568,16334835489,535133780]
    | 13 => ![1347123775873,103893618040,16578821666,562667710]
    | 15 => ![1514378506873,109845086184,19906446736,498376246]
    | 16 => ![2054536107084,117949019670,23466867288,360756614]
    | 17 => ![1347123775873,103893618040,15954821736,562667710]
    | 18 => ![1447888268873,104437531120,16716650121,522205106]
    | 23 => ![1521931655214,105134998112,17403370478,495873744]
    | 24 => ![1342911502974,103947595201,15338712536,565295888]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt2,rt298,rt244,rt245,(149716252,1767387),(73933923,3720518),rt0,(299748085,818963),(152964215,1730274),rt5,rt0,rt1,(245248433,1022156),rt3,rt0,rt0,rt1,(69823636,3945305),(48391427,5756353),(186590850,1396678),(115248779,2334199),rt137,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt1199,rt1199,rt838,rt838,rt360,rt105,rt105,rt105,rt360,rt105,rt105,rt105,rt360,rt105,rt105,rt854,rt854,rt137,rt87],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,(217693885,1177856),rt1,rt1,(184890698,1410768),(136333515,1958952),rt1,(102162989,2655184),rt1,rt1,rt0,rt2,rt3,rt0,rt2,rt1,rt0,rt2,rt0,(80583892,3400149),(56006167,4955437),(193904168,1336069),(119765886,2247416),rt1223,rt1224] [rt150,rt150,rt150,rt150,rt150,rt150,rt1200,rt1200,rt839,rt839,rt2,rt126,rt126,rt126,rt490,rt126,rt126,rt126,rt490,rt126,(69806100,3946398),(110207138,2454133),(111489997,2423526),rt1223,rt1224],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt2,rt1,rt3,rt2,rt246,rt0,(92196728,2958404),rt5,rt2,(168214599,1556011),rt2,rt0,rt2,rt1,rt5,rt0,rt1,rt2,(76784988,3579268),(53329372,5211201),(191333332,1357375),(118177996,2277923),rt313,rt314] [rt9,rt9,rt9,rt9,rt9,rt9,rt1201,rt1201,rt840,rt840,rt491,rt127,rt127,rt127,rt491,rt127,rt127,rt127,rt491,rt127,(66469742,4154194),(109175487,2478746),(110011831,2458792),rt313,rt314],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt3,rt7,rt3,rt7,rt290,rt0,rt8,rt6,rt1,rt0,rt1,rt6,rt2,rt2,rt2,rt2,rt2,rt2,rt841,rt191,rt0,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt492,rt492,rt493,rt2,rt2,rt41,rt41,rt41,rt2,rt41,rt41,rt41,rt88,rt41,rt19,rt1225,rt324,rt35,rt36],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt64,rt3,(114980336,2340253),rt1,rt0,rt0,rt5,rt1,rt5,rt1,rt1,rt0,rt0,rt1,(85469563,3200765),rt191,rt1226,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt277,rt277,rt493,rt493,rt88,rt41,rt19,rt19,rt88,rt19,rt19,rt19,rt88,rt19,rt19,(111533918,2422478),rt324,rt35,rt36],
quote90 11937 104105644106 5361979246 136104312 1962406 0 0 0 0 0 0 [rt1,rt3,rt2,rt2,rt2,(162225364,1624448),rt0,(117985786,2281616),rt2,rt1,rt0,rt5,rt0,rt5,rt1,rt0,rt1,rt1,rt5,(86615170,3154013),(60028846,4615490),(197767613,1304050),(122152163,2201571),(129081284,2068448),(135430514,1972559)] [rt855,rt855,rt855,rt855,rt855,rt855,(83921474,3263943),(83921474,3263943),(202058085,1268493),(202058085,1268493),(159517385,1655392),rt497,rt497,rt497,(159517385,1655392),rt497,rt497,rt497,(159517385,1655392),rt497,rt497,(111845025,2415056),(113711381,2370528),(129081284,2068448),(135430514,1972559)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt7,rt0,rt1,rt1,rt2,rt3,rt1,(113828422,2367736),rt2,rt3,rt0,rt7,rt1,rt1,rt0,rt0,rt0,rt0,rt0,rt841,rt191,rt2,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt492,rt492,rt3,rt493,rt6,rt41,rt41,rt41,rt2,rt41,rt41,rt41,rt8,rt41,rt19,rt1225,rt324,rt35,rt36],
quote90 11937 104244127851 5189544975 138430738 1927350 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt2,rt2,rt2,(119680343,2249060),rt1,rt0,(191164834,1358771),rt1,rt1,rt2,rt0,rt0,rt3,rt5,rt3,(87261095,3129459),(60476507,4580076),(198197553,1300487),(122417718,2196469),rt1227,rt1228] [rt69,rt69,rt69,rt69,rt69,rt69,rt1202,rt1202,rt2,rt0,rt361,rt106,rt106,rt106,rt361,rt106,rt106,rt106,rt361,rt106,rt106,(112020436,2410871),(113958585,2364630),rt1227,rt1228],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt6,rt8,rt6,rt3,rt6,rt14,rt7,rt2,rt6,rt7,rt5,rt2,rt2,rt14,rt0,rt0,rt0,(87835180,3109563),rt191,rt0,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt277,rt277,rt3,rt8,rt88,rt19,rt19,rt19,rt88,rt19,rt19,rt19,rt88,rt19,rt19,(112176338,2407151),rt324,rt35,rt36],
quote90 11937 109844282594 4915731592 168698627 1550480 0 0 0 0 0 0 [rt7,rt6,rt3,rt6,rt2,rt2,rt1,rt3,rt3,rt3,rt2,rt2,rt6,rt0,rt3,rt0,rt8,rt3,rt2,(95664885,2843671),(62366681,4435807),(200012907,1285442),(123538980,2174927),rt1106,rt1107] [rt104,rt104,rt104,rt104,rt104,rt104,rt1203,rt1203,rt0,rt3,(165729821,1584404),rt184,rt184,rt184,(165729821,1584404),rt184,rt184,rt184,(165729821,1584404),rt184,rt184,(114302616,2356422),(115002368,2339727),rt1106,rt1107],
quote90 11937 117948158375 2015221361 198871681 1294900 0 0 0 0 0 0 [rt5,rt0,rt13,rt1,rt1,rt2,rt0,(163705228,1607538),rt5,rt3,rt1,rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt2,(104042345,2601213),(72664028,3789883),(209902644,1221882),(129647426,2059700),(131054405,2038499),(136780394,1952218)] [rt278,rt278,rt278,rt278,rt278,rt278,rt1204,rt1204,(244588315,1025886),rt1,rt0,rt224,rt224,rt224,(193093430,1342788),rt224,rt224,rt224,(193093430,1342788),rt224,(90568462,3014835),(116577645,2308669),(120688717,2229687),(131054405,2038499),(136780394,1952218)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt7,rt1,rt3,rt3,rt141,rt3,(117334579,2294127),rt6,rt3,rt2,rt1,rt3,rt1,rt1,rt2,rt1,rt3,rt0,(86366945,3164143),rt191,rt2,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt277,rt277,rt3,rt6,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt88,rt19,rt19,(111777616,2416664),rt324,rt35,rt36],
quote90 11937 104436738333 5706344754 141666455 1878594 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,(168854989,1548693),rt1,(122037223,2203779),rt1,rt5,(193132950,1342460),rt1,rt1,rt1,rt0,rt2,rt2,rt0,rt2,(88159482,3098323),(61099136,4530821),(198795537,1295531),(122787065,2189373),(129248421,2065712),(135544859,1970836)] [rt146,rt146,rt146,rt146,rt146,rt146,rt1205,rt1205,(205660699,1245851),rt1,rt843,rt185,rt185,rt185,rt843,rt185,rt185,rt185,rt843,rt185,rt185,(112264407,2405050),(114302411,2356427),(129248421,2065712),(135544859,1970836)],
quote90 11937 105134212631 3276727557 147486120 1792871 0 0 0 0 0 0 [rt5,rt0,rt5,rt0,(238402292,1060841),rt2,rt0,(126276238,2122339),rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt5,rt2,rt2,rt1,(89775295,3042324),(62510673,4425664),(200151199,1284296),(123624397,2173286),(129468848,2062391),(135695660,1968563)] [rt279,rt279,rt279,rt279,rt279,rt279,rt1206,rt1206,rt1,(210411953,1219004),(166112455,1580031),rt225,rt225,rt225,rt3,rt225,rt225,rt225,(166112455,1580031),rt225,(77913317,3525712),(112703206,2394581),(115081882,2337830),(129468848,2062391),(135695660,1968563)],
quote90 11937 103946790368 2252341781 129989013 2054553 0 0 0 0 0 0 [rt1,(247398526,1010007),rt5,rt1016,rt910,rt526,(229901210,1108877),(113531432,2374821),rt13,rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt2,rt0,rt2,(84917275,3223304),(59097906,4689135),(196873523,1311460),(121599924,2212180),rt778,rt779] [rt44,rt44,rt44,rt44,rt44,rt44,rt1207,rt1207,rt1208,rt1208,rt844,rt226,rt226,rt226,rt844,rt226,rt226,rt226,rt844,rt226,(73659643,3735500),(111383936,2426057),(113197301,2382793),rt778,rt779],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt3,rt0,rt2,rt1,rt3,rt2,rt1,(129510178,2061768),rt5,rt0,rt0,rt1,rt0,rt1,rt0,rt5,rt1,rt2,rt0,(91007997,2999602),(63418281,4361728),(201022881,1277072),(124162795,2162942),rt780,rt781] [rt20,rt20,rt20,rt20,rt20,rt20,rt1209,rt1209,(213466978,1201741),rt1,rt938,rt227,rt227,rt227,rt938,rt227,rt227,rt227,rt938,rt227,(79044560,3472017),(113037965,2386595),(115583077,2327777),rt780,rt781]]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18904989532524792,37375985243462120,32731981203265636,44960652228401560,27564653244928032,41285339383502288,39492335913566480,46970697366339328⟩,⟨18904989276846848,33977805073670604,28307343612950620,39916307222716112,24703871227116872,37180898918788080,33241361642620452,42254537147233384⟩,⟨18278171093270012,25461005201316504,24988865108545800,32317477147822404,22643371609767196,30333705388909604,28411850999817504,34771854331319744⟩,⟨12218649200195186,24717517451999176,24988863696728020,31558900103868972,21156602769399252,29537686971882348,28411849587999724,34113536785188580⟩,⟨9813705147287396,23127640348525680,23827933611989908,30032676116197920,19412866206307132,27926296599418728,27318718153325856,32644502948879444⟩,⟨8949417936475404,23127639791444192,21025087361967916,28651668405581984,18322051892518856,27380994195644844,25202040406286908,31354361949596296⟩,⟨7512639700192225,20489090289185160,21025085873077488,27232370444449472,17287634703156386,25294670697070148,24880734837064252,29980417755568492⟩,⟨7512639210823817,20489089799816752,19336029612098424,26389459935673028,16473051296874298,24894205173711324,23548632896052452,29144262304869896⟩,⟨2534202847717239,19501350499273936,17646972199117864,25372452934382092,12901234337024060,23761838297896332,21531171689545292,27853541243421512⟩,⟨2534202277183987,17589558644058240,17646971628584612,24501975661283856,12901233766490808,22538107703602824,21531171119012040,27141161004845868⟩,⟨2534202044183743,17589558411057996,17646971395584368,24501975428283612,12901233533490564,22538107470602580,21531170886011796,27141160771845624⟩,⟨2199075128407202,15725560387385778,17646969874477532,23653259122175916,12827246756291362,21344969176329496,21531169364904960,26446589074397456⟩,⟨2199074223006838,15725559481985414,15072319844732114,22331975094310532,12039973878455134,20928715768044412,19709537295352680,25354514994009820⟩,⟨2199073947746018,10187541691273220,9670063953580514,15690851474020952,8103613741014994,14448707203649902,13954235520312178,18721421473194800⟩,⟨7889207648,4749444120663409,4781369449199251,9530805680655012,5582576663090452,10382496083132198,10363938223082054,15163857643123802⟩]
private theorem credit : claim92 p_31_31_16_0_0 mn introIndices startCap (flat92 48166747122185848) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg 48166747122185848 ≤ 87607496881534908 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 vx1 87607496881534908 := approve _ lg mn tickets _ success 48166747122185848 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_16_0_0 87607496881534908 ≤ 91386592926655977 := by decide +kernel
end p_31_31_16_0_0_v
namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![264869263620,27849748428,3053436941,197308216],
vx0,
![1492259057988,30621539773,17016432236,0],
![0,0,681280456,0],
vx0,
![0,123475508358,0,1075202487],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,564296611666,184174057,0],
![7652798343319,0,138041920171,1952163943],
![0,17645849945,7401692090,0],
![32558022747450,675069656913,23865605579,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543517877,104553524275,16762255316,555179945]
  | some i => match i.val with
    | 1 => ![339162344841,51041101326,8669967073,546763004]
    | 3 => vx27
    | 4 => ![598187407800,55423529064,11628541673,334667050]
    | 5 => ![1347123775872,104063938660,15386824305,570962970]
    | 7 => ![1347123775872,103893623284,15573434366,566510545]
    | 9 => ![1392459368849,104596144171,16068669430,554696360]
    | 10 => ![1347123775872,104063938660,15386824305,570962970]
    | 12 => ![1415227492343,105155597779,16334835489,548345590]
    | 13 => ![1347123775872,103893660739,16578821642,562668470]
    | 15 => ![1676136543233,117276255079,22002622280,448099612]
    | 16 => ![2328235065872,129209740987,27008213286,320362650]
    | 17 => ![1347123775872,103893660739,15954821705,562668470]
    | 18 => ![1476290891693,104607959251,17048688202,554560205]
    | 23 => ![1604882664880,109816058935,18551972101,495448590]
    | 24 => ![1385354999872,104114879011,15839725601,560158210]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt294,rt914,rt298,rt244,rt245,(149716857,1767381),(73934221,3720502),rt1,rt5,rt2,rt13,rt3,rt5,(245248433,1022156),rt2,rt3,rt0,rt1,(69823636,3945305),(48391427,5756353),(186590850,1396678),(115248779,2334199),rt137,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,(52997045,5243751),(52997045,5243751),rt838,rt838,rt360,rt105,rt105,rt105,rt360,rt105,rt105,rt105,rt360,rt105,rt105,rt854,rt854,rt137,rt87],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt2,(217693885,1177856),rt0,rt1,(184890698,1410768),(136333515,1958952),(206880717,1238957),(102163288,2655175),rt1,rt3,rt0,rt2,rt2,rt0,rt2,rt1,rt0,rt1,rt1,(80583892,3400149),(56006167,4955437),(193904168,1336069),(119765886,2247416),rt1223,rt1224] [rt150,rt150,rt150,rt150,rt150,rt150,(73232040,3758857),(73232040,3758857),rt839,rt839,rt490,rt126,rt126,rt126,rt490,rt126,rt126,rt126,rt490,rt126,(69806100,3946398),(110207138,2454133),(111489997,2423526),rt1223,rt1224],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt2,rt2,rt0,rt915,rt246,rt2,(92197027,2958394),rt1,rt0,(168214599,1556011),rt1,rt0,rt0,rt1,rt1,rt2,rt0,rt2,(76784988,3579268),(53329372,5211201),(191333332,1357375),(118177996,2277923),rt313,rt314] [rt9,rt9,rt9,rt9,rt9,rt9,(66088083,4177964),(66088083,4177964),rt840,rt840,rt491,rt127,rt127,rt127,rt491,rt127,rt127,rt127,rt491,rt127,(66469742,4154194),(109175487,2478746),(110011831,2458792),rt313,rt314],
quote90 11937 104063153456 5467490859 130396745 2048409 0 0 0 0 0 0 [rt3,rt7,rt6,rt3,rt8,rt290,rt1,(113828721,2367729),rt3,rt0,rt2,rt1,rt2,rt1,rt2,rt2,rt6,rt6,rt14,rt841,rt191,rt1226,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt1229,rt1229,rt2,rt0,rt88,rt41,rt41,rt41,rt88,rt41,rt41,rt41,rt2,rt41,rt19,rt1225,rt324,rt35,rt36],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt0,rt64,rt0,(114980635,2340246),rt0,rt1,rt0,rt13,rt1,rt5,rt0,rt1,rt1,rt0,rt0,(85469563,3200765),rt191,rt1226,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt856,rt856,rt493,rt493,rt88,rt19,rt19,rt19,rt88,rt19,rt19,rt19,rt88,rt19,rt19,(111533918,2422478),rt324,rt35,rt36],
quote90 11937 104595268210 5344124176 136175092 1961339 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt2,(162309729,1623484),rt2,(118037641,2280619),rt0,rt5,rt0,rt1,rt0,rt1,(304295986,802973),rt0,rt1,rt0,rt1,(86634822,3153211),(60042466,4614413),(197780694,1303942),(122160242,2201416),(129083410,2068407),(135431969,1972537)] [rt857,rt857,rt857,rt857,rt857,rt857,(83957881,3262457),(83957881,3262457),(202103929,1268113),(202103929,1268113),(159553578,1654978),rt498,rt498,rt498,(159553578,1654978),rt498,rt498,rt498,(159553578,1654978),rt498,rt498,(111850362,2414929),(113718902,2370349),(129083410,2068407),(135431969,1972537)],
quote90 11937 104063153456 5790886844 130396745 2048409 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt2,rt7,rt1,(113828721,2367729),rt2,rt2,(186278178,1399270),rt6,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt841,rt191,rt2,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt1229,rt1229,rt0,rt0,rt3,rt41,rt41,rt41,rt3,rt41,rt41,rt41,rt6,rt41,rt19,rt1225,rt324,rt35,rt36],
quote90 11937 105154755937 5154937629 138430738 1927350 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt0,(164998276,1592763),rt0,(119680642,2249054),rt1,rt2,(191164834,1358771),rt0,rt5,rt3,rt0,rt3,rt0,rt5,rt2,(87261095,3129459),(60476507,4580076),(198197553,1300487),(122417718,2196469),rt1227,rt1228] [rt69,rt69,rt69,rt69,rt69,rt69,(85111277,3215387),(85111277,3215387),rt1,rt1,rt361,rt106,rt106,rt106,rt361,rt106,rt106,rt106,rt361,rt106,rt106,(112020436,2410871),(113958585,2364630),rt1227,rt1228],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt3,rt6,rt8,rt6,rt14,rt2,rt6,rt6,rt7,rt5,rt2,rt6,rt3,rt0,rt0,rt3,rt6,rt3,rt0,(87835180,3109563),rt191,rt2,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt856,rt856,rt6,rt6,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt88,rt19,rt19,(111636832,2420023),rt324,rt35,rt36],
quote90 11937 117275441146 4629361415 186462830 1397739 0 0 0 0 0 0 [rt6,rt7,rt7,rt2,rt0,rt3,rt3,rt6,rt2,rt0,rt0,rt1,rt6,rt3,rt3,rt1,rt6,rt6,rt3,(100597064,2700606),(65450373,4218579),(202974534,1261030),(125368244,2139783),(129927914,2055473),(136009723,1963831)] [rt858,rt858,rt858,rt858,rt858,rt858,(98328559,2766407),(98328559,2766407),rt0,rt0,(173924256,1501654),rt499,rt499,rt499,rt0,rt499,rt499,rt499,rt2,rt499,rt499,(115642025,2326644),(116705229,2306218),(129927914,2055473),(136009723,1963831)],
quote90 11937 129208914964 1343569753 228883089 1114630 0 0 0 0 0 0 [rt13,rt1,rt1,rt0,rt0,rt0,rt3,(185565687,1405174),rt5,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt1,(112374924,2402413),(77881716,3527211),rt1,(132742588,2013061),(131869203,2026222),(137337826,1943819)] [rt859,rt859,rt859,rt859,rt859,rt859,(131362930,2033850),(131362930,2033850),rt5,rt5,rt3,rt500,rt500,rt500,rt0,rt500,rt500,rt500,rt1,rt500,rt500,(118840486,2265195),(123570001,2174331),(131869203,2026222),(137337826,1943819)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt3,rt0,rt8,rt6,rt2,rt3,(117334878,2294121),rt2,rt3,rt2,rt1,rt1,rt5,rt3,rt6,rt1,rt0,rt2,(86366945,3164143),rt191,rt1226,rt323,rt35,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt856,rt856,rt6,rt7,rt88,rt19,rt19,rt19,rt88,rt19,rt19,rt19,rt2,rt19,rt19,(111636832,2420023),rt324,rt35,rt36],
quote90 11937 104607155852 5700686921 144480338 1836193 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt1,rt2,rt5,(124087140,2164396),rt1,rt5,rt2,rt0,rt2,rt1,rt5,rt2,rt0,rt1,rt0,(88940748,3071247),(61640595,4487987),(199315563,1291221),(123108262,2183202),(129332976,2064438),(135602705,1969964)] [rt860,rt860,rt860,rt860,rt860,rt860,(88204662,3096757),(88204662,3096757),(207483258,1235553),rt1,(163800359,1606451),rt501,rt501,rt501,(163800359,1606451),rt501,rt501,rt501,(163800359,1606451),rt501,rt501,(111853976,2414842),(114601412,2349294),(129332976,2064438),(135602705,1969964)],
quote90 11937 109815229337 3018724379 157220030 1681643 0 0 0 0 0 0 [rt5,rt0,rt1,rt0,rt1,rt2,rt5,(133366669,2003657),rt5,rt0,rt0,rt2,rt0,rt2,rt2,rt13,rt1,rt3,rt1,(92477886,2948660),(64092018,4314267),(201669949,1271709),(124562460,2155264),(129715792,2058670),(135864603,1966018)] [rt861,rt861,rt861,rt861,rt861,rt861,(94718941,2871110),(94718941,2871110),rt1,(215734789,1188926),rt3,rt502,rt502,rt502,(170314638,1532014),rt502,rt502,rt502,(170314638,1532014),rt502,rt502,(113437137,2377071),(115955125,2320629),(129715792,2058670),(135864603,1966018)],
quote90 11937 104114023151 2241446367 134234892 1990575 0 0 0 0 0 0 [rt5,rt5,rt5,(239995789,1051837),rt1,(159997166,1649910),(236164485,1073486),(116624408,2307771),rt5,rt0,rt2,rt0,rt2,rt1,rt0,rt1,rt1,rt0,rt2,(86096130,3175195),(59907028,4625127),(197650617,1305020),(122079900,2202959),(129062260,2068813),(135417500,1972755)] [rt862,rt862,rt862,rt862,rt862,rt862,(83597976,3277145),(83597976,3277145),(201648043,1271891),(201648043,1271891),(159193673,1659091),rt596,rt596,rt596,(159193673,1659091),rt596,rt596,rt596,(159193673,1659091),rt596,(74668134,3680414),(111704072,2418419),(113644111,2372133),(129062260,2068813),(135417500,1972755)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt0,rt1038,rt0,(122319035,2198365),rt5,rt0,(193368028,1340512),rt0,rt1,rt1,rt2,rt5,rt2,rt1,rt1,(88266788,3094604),(61473840,4501179),(199155408,1292549),(123009342,2185103),rt1108,rt1109] [rt30,rt30,rt30,rt30,rt30,rt30,(87679965,3114942),(87679965,3114942),rt1,(206921958,1238724),(163357234,1611515),rt597,rt597,rt597,(163357234,1611515),rt597,rt597,rt597,(163357234,1611515),rt597,(76621009,3587051),(111837408,2415238),(114509328,2351491),rt1108,rt1109]]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16967686424536458,35438682135473784,30794678095277296,43023349120413224,25627350136939696,39348036275513952,37555032805578136,45033394258350984⟩,⟨16967686168858510,32040501965682268,26370040504962280,37979004114727760,22766568119128532,35243595810799740,31304058534632112,40317234039245040⟩,⟨10254006373176698,24226490420363720,23051562000559172,30380174039835776,20706068501780572,28396402280922976,26474547891830872,32834551223333120⟩,⟨10254004652055358,22780214034708988,23051560279437832,29621596686578788,19213551131475248,27600383554592160,26474546170709532,32176233367898388⟩,⟨7869394868584861,21186858259496524,21888143800258976,28095055695030756,17475561951926164,25987980891763316,25381413898944892,30707106744200804⟩,⟨7020878818045219,21186858035240080,19084393789667708,26713415983667464,16383951831835480,25442398550203828,23264351297146408,29416705739708064⟩,⟨5545371490640230,18550586492919772,19084391922296220,25293663349251180,15343998733409440,23356166900804764,22942814236891944,28042674707437044⟩,⟨5545371001274814,18550586003554356,17392013878973808,24450778252844336,14527445973813256,22955701377448932,21609549482039764,27206353868126080⟩,⟨596288724269070,16966986552174182,15146344228021998,23282624784182772,10963320213575888,21823172307451928,19591185803535196,25915350323792376⟩,⟨596285990649222,15122398147804462,15146341494402150,22365858044234952,10963317479956040,20599524267479852,19591183069915308,25202765672397072⟩,⟨596285749251042,15122397906406282,15146341253003970,22365857802836772,10963317238557860,20599524026081672,19591182828517128,25202765430998892⟩,⟨260675009766701,13323920578524546,15146334954103358,21472006597766384,10888846637650854,19406463553487632,19591176529616516,24507991762267208⟩,⟨260671845544129,13323917414301974,12665388465824678,20113989097003504,10101571500992420,18955901650378908,17735200117900288,23395234281797828⟩,⟨260671683111219,7975559464660236,7703501655279548,13428852208947304,6165211476380192,12388679228891098,11890449767334356,16638967525690982⟩,⟨6035253974,4511191262959928,3919246778298412,8430432006004366,4590667344790210,9149055082897186,8509908087834648,13068295825941626⟩]
private theorem credit : claim92 p_31_31_17_0_0 mn introIndices startCap (flat92 46229441142563504) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg 46229441142563504 ≤ 85657949948050097 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 vx1 85657949948050097 := approve _ lg mn tickets _ success 46229441142563504 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_17_0_0 85657949948050097 ≤ 89255234733315798 := by decide +kernel
end p_31_31_17_0_0_v
namespace p_31_31_23_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![1615355600247,182642019774,16332164131,0],
vx0,
vx0,
![0,0,0,1197301646],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,551633738206,0,1752048300],
![7824952430984,0,140238635479,0],
![0,12482576264,5294308682,0],
![32558022747450,666456340032,25972988987,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795441,94560398452,17339097877,540717361]
  | some i => match i.val with
    | 1 => ![339162344842,51041105712,8669967150,546762984]
    | 3 => ![693581342801,59423138920,14009949350,259446018]
    | 4 => ![554279421712,53828834459,11911107675,328445965]
    | 5 => ![1021234710200,91976459540,15386820463,587294891]
    | 7 => ![1082221329200,91976459540,15573434342,582842466]
    | 9 => ![1067765125241,92814884326,16875198607,554420501]
    | 10 => ![1063100678981,91976459540,15386820459,587294891]
    | 12 => ![1187358219635,95455478664,17889783817,527579186]
    | 13 => ![1152087192200,92055157803,16578821748,558855711]
    | 15 => ![1325822632200,95453892466,17888807728,527601096]
    | 16 => ![1693632973151,103297249183,21781629190,437468051]
    | 17 => ![1108724527200,92548259042,15955492492,573727906]
    | 18 => ![1162044672200,94835551130,17508385492,536678096]
    | 23 => ![1211506539200,96046853564,18253621277,518898131]
    | 24 => ![1057590075431,92623191646,15934583932,574225576]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt302,rt0,rt3,rt303,rt304,rt919,rt920,rt0,rt1,(142590291,1864673),rt2,(236431767,1071976),rt1,(228615860,1116140),rt1,rt2,rt0,(244801041,1024684),(65088245,4244088),(45109551,6185491),(186590850,1396678),(115248779,2334199),rt137,rt87] [rt23,rt23,rt23,rt23,rt23,rt23,rt12,rt12,(155407369,1702356),rt2,rt734,rt160,rt160,rt160,rt734,rt160,rt160,rt160,rt734,rt160,rt160,rt854,rt854,rt137,rt87],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,rt387,rt406,rt407,rt1058,rt1059,rt0,rt0,rt2,rt1,rt2,rt1,rt2,rt0,rt2,rt1,rt0,(77652909,3538072),(51866048,5362092),(193079898,1342900),(119256772,2257197),rt863,rt864] [rt31,rt31,rt31,rt31,rt31,rt31,rt408,rt408,rt2,rt0,rt735,rt161,rt161,rt161,rt735,rt161,rt161,rt161,rt735,rt161,rt161,(110697153,2442442),(111016063,2434833),rt863,rt864],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,rt561,rt2,rt388,rt305,(182143705,1433534),rt922,rt2,rt0,rt3,rt13,rt0,rt5,rt0,rt1,(203313543,1259114),rt0,rt1,(72714458,3787129),(49210456,5659062),(190529424,1364037),(117681459,2287462),rt865,rt866] [rt24,rt24,rt24,rt24,rt24,rt24,rt306,rt306,rt2,rt3,rt736,rt162,rt162,rt162,rt736,rt162,rt162,rt162,rt736,rt162,rt162,(109356040,2474438),(109549605,2469820),rt865,rt866],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt3,rt3,rt6,rt3,rt555,rt2,rt307,rt6,rt0,rt0,rt0,rt2,rt1,rt2,rt2,rt6,rt3,rt8,rt1060,(53385140,5205739),(194538857,1330809),(120157906,2239885),rt867,rt868] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt2,(192152271,1350588),rt2,rt163,rt163,rt163,rt2,rt163,rt163,rt163,(151341155,1748820),rt163,rt163,(111464316,2424139),(111854927,2414820),rt867,rt868],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt0,rt64,(225719528,1132507),rt923,rt1,rt0,rt2,rt1,rt1,rt0,rt1,rt0,(226248186,1129519),rt3,rt2,(80916965,3386557),(54547762,5091867),(195655459,1321555),(120847580,2226635),rt869,rt870] [rt4,rt4,rt4,rt4,rt4,rt4,rt308,rt308,rt0,rt2,rt737,rt164,rt164,rt164,rt737,rt164,rt164,rt164,rt737,rt164,rt164,(111583558,2421294),(112496945,2399502),rt869,rt870],
quote90 11937 92814092737 5773747047 130215241 2051144 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt2,rt0,rt1,(119501986,2252486),rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt1,(83979940,3261557),(54272176,5118859),(195390782,1323748),(120684101,2229775),(128694818,2075873),(135166119,1976543)] [rt871,rt871,rt871,rt871,rt871,rt871,(82223643,3333231),(82223643,3333231),rt0,rt0,(157926899,1673566),rt503,rt503,rt503,(157926899,1673566),rt503,rt503,rt503,rt2,rt503,rt503,(112344762,2403133),(112344762,2403133),(128694818,2075873),(135166119,1976543)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt0,rt6,rt0,rt307,rt0,rt2,rt2,rt6,rt2,rt1,rt0,rt0,rt2,rt2,rt0,rt1060,(54183255,5127569),rt0,(120631352,2230789),rt872,rt873] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,(192152271,1350588),rt2,rt3,rt165,rt165,rt165,rt3,rt165,rt165,rt165,rt8,rt165,rt165,(111464316,2424139),(112295659,2404305),rt872,rt873],
quote90 11937 95454686720 5523577318 144799781 1831380 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt2,rt2,rt0,(125764856,2132163),rt2,rt0,(189206556,1375001),rt0,rt1,rt0,rt3,rt0,rt2,rt1,rt0,(86367199,3164133),(56552053,4907249),(197580412,1305602),(122036537,2203792),(129050845,2069033),(135409690,1972872)] [rt874,rt874,rt874,rt874,rt874,rt874,(90149999,3029338),(90149999,3029338),rt2,rt1,(162416212,1622268),rt504,rt504,rt504,(162416212,1622268),rt504,rt504,rt504,rt2,rt504,rt504,(113063654,2385982),(113603744,2373096),(129050845,2069033),(135409690,1972872)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt8,rt2,rt6,rt85,rt6,rt7,rt6,rt2,rt6,rt7,rt0,rt7,rt0,rt2,rt7,rt2,rt0,(83282583,3290016),(55879658,4966605),rt0,(121637668,2211455),rt875,rt1230] [rt14,rt14,rt14,rt14,rt14,rt14,rt309,rt309,rt7,rt7,rt924,rt166,rt166,rt166,rt924,rt166,rt166,rt166,rt924,rt166,rt166,(112225978,2405967),(113232438,2381955),rt875,rt1230],
quote90 11937 95453100861 5470316080 151599995 1745862 0 0 0 0 0 0 [rt3,rt6,rt6,rt6,rt0,rt0,rt0,(125758833,2132279),rt3,rt1,rt3,rt0,rt8,rt0,rt8,rt1,rt2,rt6,rt3,(86364903,3164226),(59191681,4681717),(200115552,1284591),(123602379,2173709),(129463052,2062478),(135691695,1968623)] [rt876,rt876,rt876,rt876,rt876,rt876,(90145682,3029487),(90145682,3029487),rt3,(206208379,1242757),rt6,rt505,rt505,rt505,rt2,rt505,rt505,rt505,(162411895,1622317),rt505,rt505,(113063030,2385996),(115061386,2338319),(129463052,2062478),(135691695,1968623)],
quote90 11937 103296414371 2889129553 184590002 1413261 0 0 0 0 0 0 [rt5,rt5,rt13,rt5,rt5,rt0,rt5,(149788592,1766561),rt1,rt2,rt0,rt5,rt0,rt13,rt5,rt1,rt0,rt0,rt0,(95524482,2847744),(66203470,4170778),(206849786,1239132),(127761813,2093798),(130558019,2045979),(136440799,1957335)] [rt877,rt877,rt877,rt877,rt877,rt877,(107370553,2521808),(107370553,2521808),rt2,rt2,(179636766,1454311),rt506,rt506,rt506,(179636766,1454311),rt506,rt506,rt506,(179636766,1454311),rt506,rt506,(115550456,2328403),(118933401,2263410),(130558019,2045979),(136440799,1957335)],
quote90 11937 92547470593 6124246017 135210282 1975877 0 0 0 0 0 0 [rt0,rt7,rt2,rt7,rt7,(161166528,1636547),rt3,(113824787,2367822),rt6,rt2,rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt1,rt2,(81815926,3349870),(55053009,5042381),rt0,(121147295,2220876),rt878,rt879] [rt880,rt880,rt880,rt880,rt880,rt880,(81591189,3359042),(81591189,3359042),rt8,rt3,rt3,rt507,rt507,rt507,rt2,rt507,rt507,rt507,rt3,rt507,rt507,(111827685,2415470),(112775950,2392846),rt878,rt879],
quote90 11937 94834769384 6025128521 141712741 1877896 0 0 0 0 0 0 [rt3,rt0,rt0,(265278504,940156),rt2,rt0,(249906409,995836),(123410543,2177395),rt1,rt1,rt2,rt1,rt0,rt2,rt5,rt0,rt2,rt0,rt5,(85469790,3200756),(56069483,4949848),(197116943,1309443),(121750273,2209292),(128975487,2070481),(135358135,1973649)] [rt881,rt881,rt881,rt881,rt881,rt881,(88462395,3087825),(88462395,3087825),rt0,rt2,(160728608,1641551),rt508,rt508,rt508,(160728608,1641551),rt508,rt508,rt508,(160728608,1641551),rt508,rt508,(112819949,2391796),(113337262,2379454),(128975487,2070481),(135358135,1973649)],
quote90 11937 96046060313 3777638435 147744680 1789916 0 0 0 0 0 0 [rt5,rt3,rt0,rt1,rt1,rt3,rt5,(128010766,2089015),rt2,rt0,rt0,rt1,rt0,rt5,rt3,rt0,rt0,rt0,rt1,(87223287,3130769),(57012404,4866612),(198022540,1301937),(122309620,2198546),(129122734,2067652),(135458872,1972131)] [rt882,rt882,rt882,rt882,rt882,rt882,(91759899,2973543),(91759899,2973543),rt2,rt0,(164026112,1603872),rt509,rt509,rt509,(164026112,1603872),rt509,rt509,rt509,(164026112,1603872),rt509,rt509,(113296138,2380435),(113857957,2367031),(129122734,2067652),(135458872,1972131)],
quote90 11937 92622409502 2990138606 128974395 2070502 0 0 0 0 0 0 [rt5,(257009357,969230),rt0,(241433029,1043716),rt1,(160955326,1638961),(230233892,1106998),(113695720,2370902),rt0,rt5,(179128206,1458526),rt5,rt2,rt0,rt0,rt2,rt1,rt2,rt0,(81766728,3351878),(54078205,5137858),(195204489,1325292),(120569036,2231986),(128664527,2076455),(135145396,1976855)] [rt883,rt883,rt883,rt883,rt883,rt883,(81498672,3362817),(81498672,3362817),rt0,(195229591,1325084),(153764885,1721125),rt510,rt510,rt510,(153764885,1721125),rt510,rt510,rt510,(153764885,1721125),rt510,rt510,(111814325,2415788),(112237649,2405689),(128664527,2076455),(135145396,1976855)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt0,rt5,rt0,(237521839,1065816),rt0,rt0,rt1057,rt0,rt2,rt2,rt5,rt1,rt1,rt2,rt3,rt0,rt0,rt1,(85071467,3217012),(55855289,4968756),(196911228,1311148),(121623212,2211733),rt1231,rt1232] [rt32,rt32,rt32,rt32,rt32,rt32,rt405,rt405,rt1,rt1,rt745,rt167,rt167,rt167,rt745,rt167,rt167,rt167,rt745,rt167,rt167,(112711778,2394377),(113218981,2382276),rt1231,rt1232]]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831857113961486,32302852824898812,27658848784702324,39887519809838240,22491520826364720,36212206964938976,34419203495003164,41897564947776016⟩,⟨13831855800648610,28904671597472364,23234210136752380,34843173746517864,19630737750918632,32107765442589844,28168228166422212,37181403671035136⟩,⟨10073161285347374,22055574233580668,19915731929749392,27244343969026084,17620458468799842,25260572210113196,23338717821021100,29698721152523336⟩,⟨10073157971772478,20815286070978116,19915728616174496,26485765023315532,17392597366034074,24469750105770776,23338714507446204,29040401704635048⟩,⟨7504259914039386,19327214615701828,19020945727728140,25086299136035332,15720572693086642,23136633005269824,22361479261622388,27598264461832084⟩,⟨7472126565573580,19327214078721236,16717608028009798,23934481694988040,14786900249396134,22703744014929232,20542878162875012,26390999458703708⟩,⟨5317288078509067,17120994418366890,16717604205303986,22591427391656232,13905964338624372,20914316079493000,20248622791333412,25094111150378412⟩,⟨5317287533824099,16734693609602408,15292564144769652,21907622725310096,13142482529733014,20566013707707564,19108854457118968,24349635097122544⟩,⟨121640697929946,15948176342414200,13867517414009788,21007719670386196,9872551244734242,19592543198534072,17323000426414864,23199644694025088⟩,⟨121640179957292,14164904202527834,13867516896037134,20203189320709160,9872550726761588,18497332319569888,17322999908442210,22537487075476640⟩,⟨121639974957346,14164903997527888,13867516691037188,20203189115709212,9872550521761642,18497332114569944,17322999703442264,22537486870476692⟩,⟨121636024538142,12426210215742806,13867512740617984,19418768579378236,9872546571342436,17429498062183998,17322995753023060,21891879746996080⟩,⟨121632765452786,12426206956657450,11576530028852654,18253338926353640,9150253642123428,17058880888547444,15747567931449828,20933716038163888⟩,⟨121632299749621,7388464159048028,6994570657789543,12267216119536428,5538804825752007,11247942441573792,10663013313125480,14995653631092670⟩,⟨2192111784,4338022905134953,3342767534938177,7680788247961346,4094225358161020,8481072969372476,7436990700987412,11823838312198868⟩]
private theorem credit : claim92 p_31_31_23_0_0 mn introIndices startCap (flat92 43093612777033288) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg 43093612777033288 ≤ 80454626954562019 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 vx1 80454626954562019 := approve _ lg mn tickets _ success 43093612777033288 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_23_0_0 80454626954562019 ≤ 84051911739827720 := by decide +kernel
end p_31_31_23_0_0_v
namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![910751331680,93712670134,17282872285,0],
vx0,
vx0,
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,560747284775,2567092817,2190014744],
![7201496633964,0,119196450921,0],
![0,2869799217,50586582457,0],
![33804119729130,714695367051,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795441,94560398452,17339097427,548883359]
  | some i => match i.val with
    | 1 => ![339162326356,51041110505,8669966988,546763207]
    | 3 => ![693581342801,59423138920,14009949208,259446018]
    | 4 => ![554279421712,53828834459,11911107541,328445965]
    | 5 => ![1021234710200,91976459540,15386820424,610804149]
    | 7 => ![1082221329200,91976459540,15573435014,588017749]
    | 9 => ![1072789710200,92909538726,16316039788,586167919]
    | 10 => ![1063100678981,91976459540,15386820447,593431084]
    | 12 => ![1057139809121,92614709892,17968854163,593645489]
    | 13 => ![1152087067889,92055152550,16578822314,558855539]
    | 15 => ![1275261434981,96205664898,18351330858,507442159]
    | 16 => ![1627095039503,104418943125,22274591299,393641619]
    | 17 => ![1108724527200,92627880944,15993058735,575846744]
    | 18 => ![1161668150993,94826346088,17502714487,543693819]
    | 23 => ![1209562813541,95999252068,18224335868,520805694]
    | 24 => ![1056924637721,92610658772,15924555288,593748779]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt694,rt302,rt695,rt386,rt303,rt304,(119193183,2258419),(58860802,4707892),rt0,rt1,(138238780,1930243),rt5,rt1,rt5,(221639058,1155564),rt2,rt2,rt2,rt1,rt1039,rt1040,rt1195,rt1196,rt137,rt87] [rt23,rt23,rt23,rt23,rt23,rt23,rt696,rt696,rt697,rt697,rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt57,rt252,rt57,rt57,rt471,rt471,rt137,rt87],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,rt387,rt406,rt407,(185942961,1402048),(91823655,2971334),rt1,rt1,(165764462,1584008),rt1,rt2,rt2,rt0,rt1,(211567810,1212472),rt0,rt0,(75666572,3632354),(39996268,6993296),(170265130,1532580),(105165116,2574426),rt863,rt864] [rt31,rt31,rt31,rt31,rt31,rt31,rt701,rt701,rt702,rt702,rt346,rt118,rt118,rt118,rt346,rt118,rt118,rt118,rt346,rt118,(65588479,4209081),rt1233,rt1233,rt863,rt864],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt2,rt561,rt0,rt2,rt305,(159707440,1653220),(78867842,3480405),rt1,rt0,(154945690,1707632),rt2,rt2,rt5,rt2,rt5,rt0,rt2,rt2,(70728121,3895627),(37340675,7499761),(167714656,1561723),(103589803,2613797),rt865,rt866] [rt24,rt24,rt24,rt24,rt24,rt24,rt703,rt703,rt704,rt704,rt347,rt119,rt119,rt119,rt347,rt119,rt119,rt119,rt347,rt119,(61233666,4520178),rt1234,rt1234,rt865,rt866],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt3,rt6,rt6,rt6,rt3,rt2,rt2,rt918,rt7,rt0,rt0,rt3,rt6,rt2,rt6,rt2,rt6,rt2,rt3,rt705,(41515360,6732600),(171724090,1519888),(106066249,2552927),rt867,rt868] [rt4,rt4,rt4,rt4,rt4,rt4,rt706,rt706,rt0,(184334666,1415377),rt348,rt45,rt45,rt45,rt348,rt45,rt45,rt45,rt348,rt45,(68079584,4053929),rt1235,rt1235,rt867,rt868],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt1,rt2,rt0,(100386767,2706706),rt1,rt0,rt0,rt0,rt0,rt5,rt1,rt1,rt1,rt0,rt2,(78930629,3477425),(42677982,6545178),(172840691,1510634),(106755924,2536472),rt869,rt870] [rt4,rt4,rt4,rt4,rt4,rt4,rt707,rt707,rt708,rt708,rt349,rt120,rt120,rt120,rt349,rt120,rt120,rt120,rt349,rt120,(69986128,3936157),(99238968,2739999),(99379030,2735937),rt869,rt870],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt0,rt709,rt3,(104970751,2579063),rt0,rt5,rt2,rt13,rt1,rt1,rt5,rt0,rt0,rt1,rt5,(80677936,3396312),(42498182,6572836),(172668008,1512065),(106649265,2539017),rt1236,rt1237] [rt49,rt49,rt49,rt49,rt49,rt49,rt710,rt710,rt0,rt0,rt350,rt98,rt98,rt98,rt350,rt98,rt98,rt98,rt350,rt98,rt98,rt1238,rt1238,rt1236,rt1237],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt1,rt3,(233133590,1090613),rt2,rt7,rt0,rt918,rt1,rt6,(171953175,1517989),rt14,rt2,rt1,rt0,rt0,rt2,rt1,rt0,rt705,(42313475,6601248),rt0,(106539696,2541631),rt872,rt873] [rt4,rt4,rt4,rt4,rt4,rt4,rt711,rt711,rt2,rt0,rt547,rt45,rt45,rt45,rt547,rt45,rt45,rt45,rt547,rt45,(69388385,3972414),(99119725,2743458),(99177744,2741775),rt872,rt873],
quote90 11937 92613926706 5631537051 128919482 2071557 0 0 0 0 0 0 [rt0,rt5,rt0,rt1,rt3,rt0,rt0,rt6,rt1,rt0,(185262626,1407686),rt2,rt1,rt2,rt1,rt3,rt0,rt1,rt0,(84566911,3237603),(42199841,6618727),(172381477,1514439),(106472288,2543239),(128663186,2076481),(135144479,1976869)] [rt884,rt884,rt884,rt884,rt884,rt884,(66002207,4183313),(66002207,4183313),rt0,rt0,(112139560,2408029),rt511,rt511,rt511,(112139560,2408029),rt511,rt511,rt511,(112139560,2408029),rt511,rt511,(99114994,2743595),(99114994,2743595),(128663186,2076481),(135144479,1976869)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt2,rt7,rt2,rt85,rt3,(106592862,2540363),rt6,rt0,rt6,rt6,rt3,rt0,rt6,rt6,rt3,rt2,rt2,(81296246,3371078),(44009878,6341251),(174119865,1500032),(107546012,2517622),rt875,rt87] [rt14,rt14,rt14,rt14,rt14,rt14,rt714,rt714,rt6,rt3,rt351,rt121,rt121,rt121,rt351,rt121,rt121,rt121,rt351,rt121,(72170257,3816854),(99881388,2721365),(100114523,2714603),rt875,rt87],
quote90 11937 96204876147 5441345358 155519682 1701073 0 0 0 0 0 0 [rt6,rt3,rt2,rt6,rt0,rt0,rt0,(117534277,2290290),rt0,rt1,rt0,rt0,rt7,rt2,rt3,rt0,rt3,rt6,rt0,(85466856,3200876),(46358024,6014918),(176375062,1481342),(108938946,2484389),(129312532,2064746),(135588719,1970175)] [rt885,rt885,rt885,rt885,rt885,rt885,(77051936,3566597),(77051936,3566597),rt0,rt0,(123189288,2181645),rt598,rt598,rt598,(123189288,2181645),rt598,rt598,rt598,(123189288,2181645),rt598,(76020899,3615535),(101013981,2688513),(101411204,2676991),(129312532,2064746),(135588719,1970175)],
quote90 11937 104418120424 2822225019 188767648 1378638 0 0 0 0 0 0 [rt13,rt0,rt5,rt1,rt5,rt1,rt5,(141751931,1877306),rt1,rt1,rt3,rt2,rt3,rt0,rt3,rt5,rt0,rt5,rt2,rt8,(53065238,5237072),(182816778,1427956),(112917704,2389464),(130359936,2048964),(136305284,1959377)] [rt886,rt886,rt886,rt886,rt886,rt886,(94875321,2866573),(94875321,2866573),(226104952,1130329),rt0,(141012673,1888445),rt599,rt599,rt599,(141012673,1888445),rt599,rt599,rt599,(141012673,1888445),rt599,(87019825,3137820),(103520857,2615797),(105115028,2575621),(130359936,2048964),(136305284,1959377)],
quote90 11937 92627093716 6121621529 135210282 1975877 0 0 0 0 0 0 [rt0,rt3,rt1,rt2,rt3,(161545985,1632211),rt2,(102977041,2631571),rt6,rt2,rt2,rt2,rt0,rt2,rt0,rt2,rt0,rt2,rt3,(79917980,3430560),(43183228,6467460),rt2,(107055639,2529322),rt878,rt879] [rt887,rt887,rt887,rt887,rt887,rt887,(68615407,4020557),(68615407,4020557),rt3,rt0,(114752759,2345683),rt600,rt600,rt600,(114752759,2345683),rt600,rt600,rt600,(114752759,2345683),rt600,(70814663,3890900),(99507098,2732222),(99658035,2727844),rt878,rt879],
quote90 11937 94825552838 6025434509 141666845 1878588 0 0 0 0 0 0 [rt1,rt1,rt1,(265192589,940458),rt2,(176795033,1477862),(227399264,1123015),(112295904,2404299),rt1,rt5,rt2,rt5,rt2,rt5,rt1,rt1,rt0,rt0,rt0,(83470111,3282363),(44192528,6315380),(174295285,1498579),(107654361,2515037),(128974366,2070502),(135357368,1973661)] [rt888,rt888,rt888,rt888,rt888,rt888,(71297464,3864528),(71297464,3864528),rt0,(196221710,1316862),(117434816,2292201),rt601,rt601,rt601,(117434816,2292201),rt601,rt601,rt601,(117434816,2292201),rt601,(72469778,3800494),(100215385,2711677),(100215385,2711677),(128974366,2070502),(135357368,1973661)],
quote90 11937 95998461150 3780261954 147507647 1792625 0 0 0 0 0 0 [rt5,rt3,rt5,rt5,(249648393,997294),rt2,rt1,(116750357,2305351),rt5,rt2,(186579543,1396772),rt1,rt0,rt1,rt0,rt1,rt2,rt0,rt0,(85168044,3213070),(45105571,6186055),rt0,(108195983,2502115),(129116948,2067763),(135454913,1972191)] [rt889,rt889,rt889,rt889,rt889,rt889,(73723735,3731999),(73723735,3731999),(200275763,1283264),(200275763,1283264),(119861087,2245587),rt602,rt602,rt602,(119861087,2245587),rt602,rt602,rt602,(119861087,2245587),rt602,(73967045,3718709),(100719581,2697052),(100719581,2697052),(129116948,2067763),(135454913,1972191)],
quote90 11937 92609870859 2990955514 128893227 2072061 0 0 0 0 0 0 [rt5,rt5,rt1,(241281087,1044574),(218144549,1175310),rt2,(207672275,1234485),(102554181,2643837),rt5,rt0,rt0,rt0,rt1,rt13,rt1,rt5,rt2,rt1,rt1,(79756796,3438211),(42195737,6619358),(172377535,1514472),(106469853,2543297),(128662546,2076493),(135144041,1976875)] [rt890,rt890,rt890,rt890,rt890,rt890,(65991301,4183992),(65991301,4183992),(187355648,1390340),(187355648,1390340),(112128653,2408289),rt603,rt603,rt603,(112128653,2408289),rt603,rt603,rt603,(112128653,2408289),rt603,(69195311,3984439),(99112727,2743661),(99112727,2743661),(128662546,2076493),(135144041,1976875)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt0,rt5,rt2,rt0,rt0,rt1,(111285922,2428395),rt5,rt2,(182016458,1434589),rt1,rt2,rt2,rt0,rt5,rt0,rt0,rt0,(83085130,3298074),(43985509,6344702),(174096461,1500226),(107531556,2517967),rt1231,rt1232] [rt32,rt32,rt32,rt32,rt32,rt32,rt720,rt720,rt721,rt721,rt352,rt122,rt122,rt122,rt352,rt122,rt122,rt122,rt352,rt122,(72130295,3819037),(100101066,2714993),(100101066,2714993),rt1231,rt1232]]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13832160475253748,32303156186191076,27659152145994588,39887823171130512,22491824187656984,36212510326231240,34419506856295428,41897868309068280⟩,⟨13832159209557448,28904975006381204,23234513545661220,34843477155426700,19631041159827472,32108068851498684,28168531575331052,37181707079943968⟩,⟨10032351129742664,22060624623111832,19916035350573516,27244647389850112,17620761889623962,25260875630937312,23339021241845220,29699024573347456⟩,⟨10032349355686448,20815591031320912,19916033576517300,26486069983658248,17392902326376872,24470055066113576,23339019467789004,29040706664977852⟩,⟨7495128809924956,19327520773998760,19017514288167908,25086129866033352,15720878851383576,23136939163566760,22361785419919328,27598522107037288⟩,⟨7471360210642499,19327520139973224,16713036558493782,23934407413600896,14786133894465014,22704050076181224,20542629959266996,26391227899008932⟩,⟨5305573380788485,17121102133889804,16713033965267858,22590517419088224,13905717364496248,20914423795015916,20248043258289288,25094171275867724⟩,⟨5305573138640541,17121101891741860,15287101150059994,21906840266290476,13189038457039322,20598313414440796,19107906351970780,24349630737586392⟩,⟨121637832679416,15980791730112352,13861162856375198,21060909816202784,9872548379483712,19625158586232224,17321232926541120,23213111222231760⟩,⟨121637692170928,14193844671583252,13861162715866710,20249670581629216,9872548238975224,18526272788625312,17321232786032632,22549237470941232⟩,⟨121637523214402,14193844502626726,13861162546910184,20249670412672688,9872548070018698,18526272619668788,17321232617076106,22549237301984704⟩,⟨121634729009302,12451568463351530,13861159752705084,19458709501754136,9872545275813596,17454856309792724,17321229822871006,21901957737267112⟩,⟨121631928840858,12451565663183086,11571236115254010,18290849861851924,9150252805511500,17084239595073080,15745813414271586,20948184587778788⟩,⟨121631632709423,7403440323643420,6991394144557315,12285198144181912,5538804158711809,11262918606169184,10661110982604598,15009258320385788⟩,⟨1480266988,4349355384653102,3342766823093381,7692120727479494,4094224646316224,8492405448890625,7436989989142616,11835170791717016⟩]
private theorem credit : claim92 p_31_31_27_0_0 mn introIndices startCap (flat92 43093917941390960) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg 43093917941390960 ≤ 79327192104763184 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 vx1 79327192104763184 := approve _ lg mn tickets _ success 43093917941390960 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_27_0_0 79327192104763184 ≤ 82924476890028885 := by decide +kernel
end p_31_31_27_0_0_v
namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![851853050415,14189278357,13321415137,0],
vx0,
![0,127641329484,0,0],
![0,0,0,1477821904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,956874325,146191221],
![7342357999136,301687644248,122682139362,1866093004],
![0,2159830972,655942420,0],
![33804119729130,716912244274,50221726036,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1239853833701,96802632057,18680725993,459172868]
  | some i => match i.val with
    | 1 => ![339162332106,51041099754,8669966989,546762984]
    | 3 => ![693581342801,59423138920,14009949240,259446018]
    | 4 => ![554279421712,53828834459,11911107575,328445965]
    | 5 => ![1021234710200,91976459540,15386820511,563646008]
    | 7 => ![1082221329200,91976459540,15573434395,562667710]
    | 9 => ![1072789710200,92909538726,16316039661,539009778]
    | 10 => ![1063100678981,91976459540,15386820511,562667710]
    | 12 => ![1076077224257,92971467552,16366606161,537438518]
    | 13 => ![1152087192200,92055192713,16578822168,558854950]
    | 15 => ![1230578519548,96529150449,18555087235,463604948]
    | 16 => ![1515402234017,105688121174,22832379903,370952988]
    | 17 => ![1108724527200,92837422110,16105921361,537170812]
    | 18 => ![1169736187200,95023922946,17637047764,492679518]
    | 23 => ![1207661518200,95952681948,18209294060,474556818]
    | 24 => ![1055779997200,92589099496,15917586049,547138388]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt694,rt302,rt0,rt386,rt303,rt304,rt919,rt920,rt3,(249007780,1000914),(127070966,2107070),rt1,(210698870,1217382),rt2,(203733637,1256740),rt2,(162182690,1624936),rt0,(218157244,1175238),(58004129,4779067),(30554447,9195399),rt1195,rt1196,rt137,rt87] [rt23,rt23,rt23,rt23,rt23,rt23,rt12,rt12,rt921,rt921,rt353,rt100,rt100,rt100,rt353,rt100,rt100,rt100,rt353,rt100,rt100,rt471,rt471,rt137,rt87],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt698,rt0,rt387,rt406,rt407,rt1058,rt1059,rt0,rt6,(154596648,1711620),rt5,rt2,rt1,rt2,rt2,rt0,rt1,rt1,(70568793,3904330),(37310944,7505932),(170265130,1532580),(105165116,2574426),rt863,rt864] [rt31,rt31,rt31,rt31,rt31,rt31,rt408,rt408,(165666406,1585128),(165666406,1585128),rt849,rt228,rt228,rt228,rt849,rt228,rt228,rt228,rt849,rt228,(61184910,4524036),rt1233,rt1233,rt863,rt864],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt723,rt2,rt561,rt0,rt388,rt305,rt3,rt922,rt1,rt0,(143777876,1846778),rt5,rt3,rt5,rt2,rt3,rt0,rt3,rt0,(65630342,4206473),(34655351,8091655),(167714656,1561723),(103589803,2613797),rt865,rt866] [rt24,rt24,rt24,rt24,rt24,rt24,rt306,rt306,rt1055,rt1055,rt354,rt123,rt123,rt123,rt354,rt123,rt123,rt123,rt354,rt123,(56830097,4882705),rt1234,rt1234,rt865,rt866],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt8,rt3,rt3,rt8,rt2,rt2,rt2,rt307,rt2,rt1,rt1056,rt0,rt6,rt1,rt7,rt3,rt7,rt6,rt7,rt724,(38830035,7206490),(171724090,1519888),(106066249,2552927),rt867,rt868] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,(172411408,1514191),(172411408,1514191),rt3,rt46,rt46,rt46,rt403,rt46,rt46,rt46,rt403,rt46,(63676015,4343572),rt1235,rt1235,rt867,rt868],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt1,rt2,rt1,rt3,rt2,rt2,rt2,rt923,rt1,rt2,rt2,rt5,rt0,rt0,rt0,rt2,rt2,rt0,rt0,(73832850,3726039),(39992658,6993945),(172840691,1510634),(106755924,2536472),rt869,rt870] [rt4,rt4,rt4,rt4,rt4,rt4,rt308,rt308,(176286343,1482078),rt2,rt355,rt124,rt124,rt124,rt355,rt124,rt124,rt124,rt355,rt124,(65582559,4209449),(99052970,2745395),(99379030,2735937),rt869,rt870],
quote90 11937 92908749121 5770295223 130827992 2041911 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt2,rt709,rt1,(116050388,2318799),rt0,rt1,rt2,rt1,rt0,rt0,rt5,rt0,(211326189,1213838),rt0,rt5,(75580157,3636455),(39812858,7026253),(172668008,1512065),(106649265,2539017),rt1236,rt1237] [rt49,rt49,rt49,rt49,rt49,rt49,rt726,rt726,(176775294,1478025),rt3,rt356,rt101,rt101,rt101,rt356,rt101,rt101,rt101,rt356,rt101,rt101,rt1238,rt1238,rt1236,rt1237],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt0,rt1,rt3,rt2,rt7,rt2,rt307,rt1,rt2,rt3,rt3,rt0,rt1,rt1,rt5,(205212905,1248382),rt0,rt1,rt724,(39628151,7059443),rt2,(106539696,2541631),rt872,rt873] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,(175237951,1490766),rt6,rt46,rt46,rt46,rt6,rt46,rt46,rt46,rt8,rt46,(64984816,4251374),(98933728,2748853),(99177744,2741775),rt872,rt873],
quote90 11937 92970684109 5617978907 131228923 2035869 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,(165319191,1589096),rt0,(116362526,2312802),rt2,rt0,(165835802,1583193),rt0,rt5,rt0,rt2,rt5,rt1,(265885495,938022),rt0,(75699137,3630808),(39875532,7014991),(172728202,1511566),(106686444,2538130),(128719563,2075397),(135183048,1976288)] [rt99,rt99,rt99,rt99,rt99,rt99,rt727,rt727,rt0,rt0,rt357,rt102,rt102,rt102,rt357,rt102,rt102,rt102,rt357,rt102,rt102,(99314352,2737813),(99314352,2737813),(128719563,2075397),(135183048,1976288)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt7,rt8,rt7,rt6,rt85,rt14,(117672499,2287635),rt3,rt0,rt2,rt3,rt0,rt3,rt0,rt3,rt3,rt1,rt2,(76198468,3607107),(41324554,6764370),(174119865,1500032),(107546012,2517622),rt875,rt1230] [rt14,rt14,rt14,rt14,rt14,rt14,rt309,rt309,rt2,rt3,rt358,rt125,rt125,rt125,rt358,rt125,rt125,rt125,rt358,rt125,(67766688,4073417),(99343324,2736972),(100114523,2714603),rt875,rt1230],
quote90 11937 96528299163 5428881796 150070549 1763339 0 0 0 0 0 0 [rt14,rt6,rt6,rt6,rt2,rt2,rt0,rt14,rt2,rt2,rt2,rt5,rt6,rt0,rt0,rt0,rt6,rt2,rt7,(80848504,3389351),(42820883,6523197),(175556964,1488122),(108433643,2496445),(129179511,2066751),(135497715,1971546)] [rt891,rt891,rt891,rt891,rt891,rt891,(93093821,2927313),(93093821,2927313),rt2,rt0,rt2,rt604,rt604,rt604,rt2,rt604,rt604,rt604,(149967439,1764517),rt604,(70220466,3923357),(100940818,2690635),(100940818,2690635),(129179511,2066751),(135497715,1971546)],
quote90 11937 105687336091 2746522224 184805147 1411477 0 0 0 0 0 0 [rt5,rt5,rt5,rt1,rt1,rt2,rt5,rt2,rt0,rt0,rt0,rt5,rt2,rt5,rt1,rt0,rt0,rt0,rt0,(90912722,3002904),(48250647,5773076),(180771796,1444904),(111654611,2419599),(130027428,2053974),(136077804,1962805)] [rt892,rt892,rt892,rt892,rt892,rt892,(112019894,2410884),(112019894,2410884),rt1,rt0,(168983576,1547224),rt605,rt605,rt605,(168983576,1547224),rt605,rt605,rt605,(168983576,1547224),rt605,(79124546,3468220),(103691274,2610854),(103939215,2603674),(130027428,2053974),(136077804,1962805)],
quote90 11937 92836640582 6114714573 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt8,rt6,rt3,rt1,(114753361,2345668),rt7,rt2,rt6,rt0,rt1,rt0,rt0,rt8,rt3,rt2,rt2,(75085761,3659922),(40497904,6903158),(173325938,1506612),(107055639,2529322),rt878,rt879] [rt893,rt893,rt893,rt893,rt893,rt893,(82256804,3331878),(82256804,3331878),rt8,rt2,(141201118,1885605),rt606,rt606,rt606,(141201118,1885605),rt606,rt606,rt606,(141201118,1885605),rt606,(66411094,4157846),(99393217,2735525),(99658035,2727844),rt878,rt879],
quote90 11937 95023131381 6018874934 142650738 1863762 0 0 0 0 0 0 [rt2,rt1,rt0,rt5,rt3,rt0,rt5,(124204759,2162136),rt1,rt5,rt2,rt0,rt3,rt2,rt1,rt2,rt0,rt1,rt5,(78688411,3488922),(41661007,6708349),(174443001,1497354),(107745598,2512861),(128998384,2070041),(135373800,1973413)] [rt894,rt894,rt894,rt894,rt894,rt894,(89031700,3068095),(89031700,3068095),rt2,rt2,(145905318,1814721),rt607,rt607,rt607,(145905318,1814721),rt607,rt607,rt607,(145905318,1814721),rt607,(68318427,4039053),(100300318,2709213),(100300318,2709213),(128998384,2070041),(135373800,1973413)],
quote90 11937 95951896875 3782828433 147275768 1795274 0 0 0 0 0 0 [rt0,rt1,rt1,rt5,(249442340,998458),rt0,rt5,(127737144,2094272),rt0,rt0,rt0,rt1,rt1,rt1,rt1,rt0,rt3,rt0,rt0,(80034873,3425012),(42383999,6590400),(175137373,1491600),(108174481,2502628),(129111287,2067872),(135451041,1972249)] [rt895,rt895,rt895,rt895,rt895,rt895,(91563763,2980341),(91563763,2980341),rt2,rt2,(148437381,1782001),rt608,rt608,rt608,(148437381,1782001),rt608,rt608,rt608,(148437381,1782001),rt608,(69504035,3965211),(100699564,2697633),(100699564,2697633),(129111287,2067872),(135451041,1972249)],
quote90 11937 92588308313 2992360339 128753644 2074743 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,rt0,rt3,(230021425,1108198),(113590798,2373405),rt0,(320435640,746227),(163521266,1609640),rt5,rt0,rt1,rt1,rt1,rt6,rt1,rt2,(74642619,3681807),(39488593,7084520),(172356579,1514646),(106456910,2543606),(128659138,2076558),(135141710,1976910)] [rt896,rt896,rt896,rt896,rt896,rt896,(81423462,3365887),(81423462,3365887),rt0,rt2,(138297080,1929364),rt609,rt609,rt609,(138297080,1929364),rt609,rt609,rt609,(138297080,1929364),rt609,(64755960,4267496),(99100678,2744011),(99100678,2744011),(128659138,2076558),(135141710,1976910)],
quote90 11937 96801755586 4522627301 151201667 1750414 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt5,rt0,rt0,(130647216,2044635),rt0,rt0,rt2,rt1,rt2,rt13,rt2,rt0,rt1,rt0,rt0,(81144124,3377286),(42997701,6495999),(175726783,1486715),(108538533,2493943),(129207124,2066335),(135516605,1971261)] [rt897,rt897,rt897,rt897,rt897,rt897,(93649744,2908047),(93649744,2908047),(190916494,1360829),rt2,(150586691,1757441),rt610,rt610,rt610,(150586691,1757441),rt610,rt610,rt610,(150586691,1757441),rt610,(70510424,3907519),(101038460,2687803),(101038460,2687803),(129207124,2066335),(135516605,1971261)]]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15907930719700180,34378926430637508,29734922390441024,41963593415576944,24567594432103420,38288280570677680,36495277100741872,43973638553514704⟩,⟨15907929443273388,30980745240097140,25310283779377160,36919247389142640,21706811393543412,34183839085214624,30244301809046988,39257477313659920⟩,⟨15907929063081512,23697669298423704,21991805398207472,29320417437484108,19696531937257924,27336645678571276,25414791289479176,31774794620981424⟩,⟨12190587644730352,22891361049383572,21991803594579952,28561840001720940,19468672344439532,26545825084176232,25414789485851656,31116476683040512⟩,⟨9617118457037606,21403290937997556,21100781567710452,27162853674866500,17796649015382370,25212709327565556,24437555583918116,29674389581733468⟩,⟨9552382592196808,21403290307537164,18804048315115488,26010940497032316,16867156276019162,24779820243745160,22620132125587500,28467153763688680⟩,⟨7441375330392441,19197850259159560,18804046249637564,24669745491870320,15983220058564752,22991171920285672,22326585151611728,27170622426120968⟩,⟨7441375082256761,19197850011023880,17383712136596242,23985758339645796,15271399416414710,22675061533722816,21187834922657764,26426321487663376⟩,⟨2198325647462491,18057660613055692,15963369615771822,23140035106605296,11949236194266792,21702027469175564,19403073736102560,25290313420732104⟩,⟨2198325514982635,16270693160508994,15963369483291966,22331396608961108,11949236061786936,20603121277551060,19403073603622704,24626962337871456⟩,⟨2198325379087063,16270693024613422,15963369347396394,22331396473065536,11949235925891364,20603121141655488,19403073467727132,24626962201975884⟩,⟨2198325034079803,14528399542540994,15963369002389134,21542973722023048,11949235580884104,19531687388982192,19403073122719872,23980194680347344⟩,⟨2198323101178423,14528397609639614,13669193074769534,20373876092541324,11226943977849070,19161071541529612,17828055906321690,23026560141625072⟩,⟨2198322585055587,9480214414327956,9080844569210252,14369391152868770,7615495111057975,13339692696853722,12744904198969986,17090146378878282⟩,⟨8107323652,4597769509759350,4153265989156725,8751027391592423,5112150605539592,9762516931636602,9265408487372666,13915774813469676⟩]
private theorem credit : claim92 p_31_31_30_0_0 mn introIndices startCap (flat92 45169684661981048) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg 45169684661981048 ≤ 80808362317267646 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 vx1 80808362317267646 := approve _ lg mn tickets _ success 45169684661981048 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_30_0_0 80808362317267646 ≤ 84587458362388715 := by decide +kernel
end p_31_31_30_0_0_v

end
end Band78A1.Early80
